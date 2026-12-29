//! MeTTa on WAM-Core with MORK space storage.
mod lower;
mod mork_space;

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::path::{Path, PathBuf};

use wam_core::{LeafAnswer, Machine, MachineBuilder, Term};

use crate::atom::Numeric;
use crate::parser::{Expr, TopForm, parse_forms};
use lower::{
    DEC, Lowerer, MettaImportTarget, STR, canonical_decimal, conjunction, parse_metta_import_target,
};
use mork_space::MorkHooks;

const HOST_ERROR: &str = "$host_error";

/// Error from loading or evaluating MeTTa on the WAM.
#[derive(Debug)]
pub struct WamError(pub String);

impl fmt::Display for WamError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for WamError {}

impl From<String> for WamError {
    fn from(s: String) -> Self {
        Self(s)
    }
}

/// A MeTTa program running on an embedded WAM-Core machine.
pub struct Wam {
    machine: Machine,
    defs: HashMap<String, Vec<usize>>,
    /// Names that run-time `add-atom` defines; top-level queries see them, loaded bodies do not.
    dynamic: Vec<(String, usize)>,
    queries: usize,
    clp: bool,
    sigs: lower::Sigs,
    imported_prolog_funcs: HashSet<String>,
    dynamic_prolog_imports: bool,
    translator_rules: HashSet<String>,
    translator_eqs: Vec<Expr>,
    imported_paths: HashSet<PathBuf>,
}

impl Wam {
    /// Creates an empty WAM-backed MeTTa machine.
    #[must_use]
    pub fn new() -> Self {
        let mut machine = MachineBuilder::default().build();
        machine.set_space_hooks(MorkHooks::default());
        // `append/3` and friends are used by lowered `collapse`.
        for answer in machine.run_query("use_module(library(lists)).") {
            drop(answer);
        }
        for answer in machine.run_query("use_module(library(os)).") {
            drop(answer);
        }
        machine.consult_module_string("user", include_str!("prelude.pl"));
        Self {
            machine,
            defs: HashMap::new(),
            dynamic: Vec::new(),
            queries: 0,
            clp: false,
            sigs: HashMap::new(),
            imported_prolog_funcs: HashSet::new(),
            dynamic_prolog_imports: false,
            translator_rules: HashSet::new(),
            translator_eqs: Vec::new(),
            imported_paths: HashSet::new(),
        }
    }

    fn lowerer<'a>(&'a self, defs: &'a HashMap<String, Vec<usize>>) -> Lowerer<'a> {
        Lowerer::new(defs)
            .with_sigs(&self.sigs)
            .with_imported(&self.imported_prolog_funcs)
            .with_dynamic_imports(self.dynamic_prolog_imports)
            .with_translator_rules(&self.translator_rules, &self.translator_eqs)
    }

    /// Parses and compiles MeTTa `(= (f ..) body)` definitions onto the WAM.
    ///
    /// # Errors
    /// Returns a `WamError` if parsing, lowering, or Prolog compilation fails.
    pub fn load(&mut self, src: &str) -> Result<(), WamError> {
        self.load_from_dir(src, Path::new("."))
    }

    fn load_from_dir(&mut self, src: &str, current_dir: &Path) -> Result<(), WamError> {
        if src.contains("#+") && !self.clp {
            self.clp = true;
            for answer in self.machine.run_query("use_module(library(clpz)).") {
                drop(answer);
            }
        }
        let forms = parse_forms(src)?;
        let mut import_targets = Vec::new();
        for form in &forms {
            match form {
                TopForm::Runnable(e) => collect_metta_imports(e, &mut import_targets),
                TopForm::Definition(e) => {
                    if let Some(body) = definition_body(e) {
                        collect_metta_imports(body, &mut import_targets);
                    }
                }
            }
        }
        self.preload_imports(&import_targets, current_dir)?;
        for form in &forms {
            match form {
                TopForm::Runnable(e) => {
                    collect_literal_op_names(
                        e,
                        "import_prolog_function",
                        &mut self.imported_prolog_funcs,
                    );
                    self.dynamic_prolog_imports |= has_import_prolog_function(e, true);
                    collect_literal_op_names(e, "add-translator-rule!", &mut self.translator_rules);
                }
                TopForm::Definition(e) => {
                    if let Some(body) = definition_body(e) {
                        self.dynamic_prolog_imports |= has_import_prolog_function(body, false);
                        collect_literal_op_names(
                            body,
                            "add-translator-rule!",
                            &mut self.translator_rules,
                        );
                    }
                }
            }
        }
        for form in &forms {
            if let TopForm::Definition(Expr::List(p)) = form
                && let [Expr::Symbol(c), Expr::Symbol(name), Expr::List(t)] = &p[..]
                && c == ":"
                && let [Expr::Symbol(arrow), params @ .., _] = &t[..]
                && arrow == "->"
            {
                let q = params
                    .iter()
                    .map(|a| matches!(a, Expr::Symbol(s) if s == "Atom" || s == "Expression"))
                    .collect();
                self.sigs.entry(name.clone()).or_insert(q);
            }
        }
        let defs: Vec<Expr> = forms
            .iter()
            .filter_map(|form| match form {
                TopForm::Definition(e) if is_equation(e) => Some(e.clone()),
                _ => None,
            })
            .collect();
        self.translator_eqs.extend(defs.iter().cloned());

        // Names that `add-atom` or `remove-atom` touch on `&self` become dynamic rules.
        let mut dynamic: Vec<(String, usize)> = Vec::new();
        for form in &forms {
            let (TopForm::Runnable(e) | TopForm::Definition(e)) = form;
            collect_dynamic(e, &mut dynamic);
        }
        for k in &dynamic {
            if !self.dynamic.contains(k) {
                self.dynamic.push(k.clone());
            }
        }
        let is_dynamic = |e: &Expr| equation_key(e).is_some_and(|k| dynamic.contains(&k));
        let (dyn_defs, defs): (Vec<Expr>, Vec<Expr>) =
            defs.into_iter().partition(|e| is_dynamic(e));

        for def in &dyn_defs {
            if let Some((name, n)) = equation_key(def) {
                let e = self.defs.entry(name).or_default();
                if !e.contains(&n) {
                    e.push(n);
                }
            }
        }
        for def in &defs {
            if let Expr::List(parts) = def
                && let [Expr::Symbol(eq), Expr::List(head), _] = &parts[..]
                && eq == "="
                && let Some(Expr::Symbol(name)) = head.first()
            {
                let n = head.len() - 1;
                let e = self.defs.entry(name.clone()).or_default();
                if !e.contains(&n) {
                    e.push(n);
                }
            }
        }

        // Top-level atoms that are not equations are facts of `&self`.
        let mut asserts = Vec::new();
        for form in &forms {
            if let TopForm::Definition(e) = form
                && !is_equation(e)
            {
                let mut lowerer = self.lowerer(&self.defs);
                let term = lowerer.fact(e)?;
                asserts.append(&mut lowerer.take_deferred());
                asserts.push(Term::Compound(
                    "space_put_".into(),
                    vec![Term::Atom("&self".into()), term],
                ));
            }
        }

        // A call that passes a symbol for an `Atom`-typed argument specializes the function:
        // `(: f_Spec_[g] sig)` is added for each signature of `f`.
        let mut spec = Vec::new();
        for form in &forms {
            if let TopForm::Runnable(e) = form {
                collect_specializations(e, &self.sigs, &forms, &mut spec);
            }
        }
        for fact in &spec {
            let mut lowerer = self.lowerer(&self.defs);
            let term = lowerer.fact(fact)?;
            asserts.append(&mut lowerer.take_deferred());
            asserts.push(Term::Compound(
                "space_put_".into(),
                vec![Term::Atom("&self".into()), term],
            ));
        }

        // A `match &self (= ..)` query reads equations as data: expose them as facts.
        let mut wants_eqs = false;
        for form in &forms {
            let (TopForm::Runnable(e) | TopForm::Definition(e)) = form;
            wants_eqs |= matches_equations(e);
        }
        if wants_eqs {
            for def in &defs {
                let mut lowerer = self.lowerer(&self.defs);
                let term = lowerer.fact(def)?;
                asserts.append(&mut lowerer.take_deferred());
                asserts.push(Term::Compound(
                    "space_put_".into(),
                    vec![Term::Atom("&self".into()), term],
                ));
            }
        }

        for def in &dyn_defs {
            let mut lowerer = self.lowerer(&self.defs);
            let term = lowerer.fact(def)?;
            asserts.append(&mut lowerer.take_deferred());
            asserts.push(Term::Compound(
                "space_add_".into(),
                vec![Term::Atom("&self".into()), term, Term::Var("_".into())],
            ));
        }

        let mut rules = Vec::with_capacity(defs.len());
        let mut aux: Vec<Term> = Vec::new();
        for def in &defs {
            let mut lowerer = self.lowerer(&self.defs);
            rules.push(lowerer.rule(def)?);
            aux.append(&mut lowerer.take_aux());
            let mut num = self.lowerer(&self.defs);
            if let Some(r) = num.rule_num(def)? {
                rules.push(r);
                aux.append(&mut num.take_aux());
            }
        }
        // A user `match-types/4` adds to the standard library one: `Atom` matches any type.
        // Pushed into `rules` before the stable sort so it stays next to the user clauses.
        if self.defs.get("match-types").is_some_and(|a| a.contains(&4)) {
            let v = |n: &str| Term::Var(n.into());
            let args = vec![v("A"), v("B"), v("T"), v("E"), v("O")];
            rules.push((
                "match-types".to_string(),
                Term::Compound(
                    ":-".into(),
                    vec![
                        Term::Compound("match-types".into(), args.clone()),
                        Term::Compound("std_match_types_".into(), args),
                    ],
                ),
            ));
        }
        rules.sort_by(|a, b| a.0.cmp(&b.0));

        let mut clauses: Vec<Term> = rules.into_iter().map(|(_, c)| c).collect();
        clauses.append(&mut aux);
        for (name, n) in &dynamic {
            let vars: Vec<Term> = (0..*n).map(|i| Term::Var(format!("A{i}"))).collect();
            let mut head = vars.clone();
            head.push(Term::Var("Out".into()));
            clauses.push(Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound(name.clone(), head),
                    Term::Compound(
                        "dyn_apply_".into(),
                        vec![
                            Term::Atom(name.clone()),
                            Term::List(vars),
                            Term::Var("Out".into()),
                        ],
                    ),
                ],
            ));
        }
        if std::env::var_os("MORK_WAM_DUMP").is_some() {
            for c in &clauses {
                eprintln!("{c:?}");
            }
        }
        self.machine.add_clauses(clauses)?;
        if !asserts.is_empty() {
            self.queries += 1;
            let name = format!("$q{}", self.queries);
            self.machine.add_clauses(vec![Term::Compound(
                ":-".into(),
                vec![Term::Atom(name.clone()), conjunction(asserts)],
            )])?;
            for item in self.machine.run_query(format!("'{name}'.")) {
                run_query_item_to_result(item)?;
            }
        }
        Ok(())
    }

    /// Evaluates a MeTTa expression on the WAM and returns all solution expressions.
    ///
    /// # Errors
    /// Returns a `WamError` if lowering, compiling, or running the query fails.
    pub fn eval(&mut self, e: &Expr) -> Result<Vec<Expr>, WamError> {
        let mut import_targets = Vec::new();
        collect_metta_imports(e, &mut import_targets);
        self.preload_imports(&import_targets, Path::new("."))?;
        collect_literal_op_names(e, "import_prolog_function", &mut self.imported_prolog_funcs);
        self.dynamic_prolog_imports |= has_import_prolog_function(e, true);
        collect_literal_op_names(e, "add-translator-rule!", &mut self.translator_rules);
        self.queries += 1;
        let name = format!("$q{}", self.queries);
        let res = Term::Var("Res".into());
        let mut all = self.defs.clone();
        for (name, n) in &self.dynamic {
            let e = all.entry(name.clone()).or_default();
            if !e.contains(n) {
                e.push(*n);
            }
        }
        let mut lowerer = self.lowerer(&all);
        let mut goals = Vec::new();
        lowerer.body(e, &res, &mut goals)?;

        let clause = Term::Compound(
            ":-".into(),
            vec![Term::Compound(name.clone(), vec![res]), conjunction(goals)],
        );
        let mut cl = lowerer.take_aux();
        cl.push(clause);
        self.machine.add_clauses(cl)?;

        let query = format!("'{name}'(Res).");
        let mut results = Vec::new();
        for item in self.machine.run_query(&query) {
            match item {
                Ok(LeafAnswer::LeafAnswer { bindings, .. }) => {
                    let term = bindings
                        .get("Res")
                        .ok_or_else(|| WamError("Res unbound".into()))?;
                    results.push(back(term)?);
                }
                Ok(LeafAnswer::True) => return Err(WamError("Res unbound".into())),
                Ok(LeafAnswer::False) => {}
                Ok(LeafAnswer::Exception(Term::Compound(name, args)))
                    if name == "$space_error" || name == HOST_ERROR =>
                {
                    return Err(unwrap_host_error(&name, &args));
                }
                Ok(LeafAnswer::Exception(t)) => return Err(WamError(format!("{t:?}"))),
                Err(e) => return Err(WamError(format!("{e:?}"))),
            }
        }
        Ok(results)
    }
}

impl Default for Wam {
    fn default() -> Self {
        Self::new()
    }
}

fn unwrap_host_error(name: &str, args: &[Term]) -> WamError {
    if let [Term::Atom(message)] = args {
        WamError(message.clone())
    } else {
        WamError(format!("{name}({args:?})"))
    }
}

/// Converts a single `run_query` result into a `WamError` when appropriate.
/// Silent successes (`True`, `False`, `LeafAnswer`) return `Ok(())`.
/// `$space_error` and `$host_error` exceptions are unwrapped identically to `Wam::eval`.
/// Other exceptions and `Err` results are reported as `WamError`.
fn run_query_item_to_result<E: std::fmt::Debug>(
    item: Result<LeafAnswer, E>,
) -> Result<(), WamError> {
    match item {
        Ok(LeafAnswer::True) | Ok(LeafAnswer::False) | Ok(LeafAnswer::LeafAnswer { .. }) => Ok(()),
        Ok(LeafAnswer::Exception(Term::Compound(name, args)))
            if name == "$space_error" || name == HOST_ERROR =>
        {
            Err(unwrap_host_error(&name, &args))
        }
        Ok(LeafAnswer::Exception(t)) => Err(WamError(format!("{t:?}"))),
        Err(e) => Err(WamError(format!("{e:?}"))),
    }
}

fn back(t: &Term) -> Result<Expr, WamError> {
    match t {
        Term::Atom(s) if s == "[]" => Ok(Expr::List(Vec::new().into())),
        Term::Atom(s) => Ok(Expr::Symbol(s.clone())),
        Term::Float(f) => {
            let text = format!("{f:?}");
            text.parse::<dashu::Decimal>()
                .map(|d| Expr::Number(Numeric::Dec(d)))
                .map_err(|_| WamError(format!("bad float {text}")))
        }
        Term::Integer(i) => Ok(Expr::Number(Numeric::Int(i.clone()))),
        Term::Compound(h, args) if h == STR => match &args[..] {
            [Term::Atom(s)] => Ok(Expr::Str(s.clone())),
            _ => Err(WamError("malformed string term".into())),
        },
        Term::Compound(h, args) if h == DEC => match &args[..] {
            [Term::Atom(text)] if !text.contains('_') => text
                .parse::<dashu::Decimal>()
                .map(|d| Expr::Number(Numeric::Dec(d)))
                .map_err(|_| WamError(format!("malformed decimal term: {text}"))),
            _ => Err(WamError("malformed decimal term".into())),
        },
        Term::List(items) => {
            let items = items.iter().map(back).collect::<Result<Vec<_>, _>>()?;
            Ok(Expr::List(items.into()))
        }
        Term::Compound(h, args) => {
            let mut items = Vec::with_capacity(1 + args.len());
            items.push(Expr::Symbol(h.clone()));
            for arg in args {
                items.push(back(arg)?);
            }
            Ok(Expr::List(items.into()))
        }
        // A list of one-character atoms comes back as a Prolog string.
        Term::String(s) => Ok(Expr::List(
            s.chars()
                .map(|c| Expr::Symbol(c.to_string()))
                .collect::<Vec<_>>()
                .into(),
        )),
        Term::Var(_) => Ok(Expr::Symbol("$_".into())),
        other => Err(WamError(format!("unsupported answer term {other:?}"))),
    }
}

/// `(name, arity)` of an equation `(= (name args..) _)` with a symbol head.
fn equation_key(e: &Expr) -> Option<(String, usize)> {
    if let Expr::List(parts) = e
        && let [Expr::Symbol(eq), Expr::List(head), _] = &parts[..]
        && eq == "="
        && let Some(Expr::Symbol(name)) = head.first()
    {
        return Some((name.clone(), head.len() - 1));
    }
    None
}

/// True if `e` contains `(match &self (= ..) ..)`.
fn matches_equations(e: &Expr) -> bool {
    let Expr::List(items) = e else { return false };
    if let [Expr::Symbol(m), Expr::Symbol(sp), Expr::List(pat), ..] = &items[..]
        && m == "match"
        && sp == "&self"
        && matches!(pat.first(), Some(Expr::Symbol(eq)) if eq == "=")
    {
        return true;
    }
    items.iter().any(matches_equations)
}

/// Finds `(add-atom|remove-atom &self (= (f ..) _))` anywhere inside `e`.
fn collect_dynamic(e: &Expr, out: &mut Vec<(String, usize)>) {
    if let Expr::List(items) = e {
        if let [Expr::Symbol(op), Expr::Symbol(sp), eq] = &items[..]
            && (op == "add-atom" || op == "remove-atom")
            && sp == "&self"
            && let Some(k) = equation_key(eq)
            && !out.contains(&k)
        {
            out.push(k);
        }
        for i in items.iter() {
            collect_dynamic(i, out);
        }
    }
}

/// Recursively loads literal `(import! &self (library NAME))` and `.metta` file targets
/// before compiling the caller forms, deduping canonicalized paths to stop cycles and repeats.
impl Wam {
    fn resolve_import_candidate(target: &MettaImportTarget, current_dir: &Path) -> PathBuf {
        match target {
            MettaImportTarget::Library(name) => {
                let filename = if name.ends_with(".metta") {
                    name.clone()
                } else {
                    format!("{name}.metta")
                };
                let mut bases = vec![PathBuf::from("lib")];
                if current_dir != Path::new(".") {
                    bases.push(current_dir.join("lib"));
                    bases.push(current_dir.join("../lib"));
                }
                for base in &bases {
                    let candidate = base.join(&filename);
                    if candidate.is_file() {
                        return candidate;
                    }
                }
                PathBuf::from("lib").join(filename)
            }
            MettaImportTarget::File(path) => {
                let mut bases = vec![PathBuf::from(".")];
                if current_dir != Path::new(".") {
                    bases.push(current_dir.to_path_buf());
                }
                let with_ext = (!path.ends_with(".metta")).then(|| format!("{path}.metta"));
                for base in &bases {
                    let direct = base.join(path);
                    if direct.is_file() {
                        return direct;
                    }
                    if let Some(ref ext_path) = with_ext {
                        let candidate = base.join(ext_path);
                        if candidate.is_file() {
                            return candidate;
                        }
                    }
                }
                if let Some(ext_path) = with_ext {
                    PathBuf::from(ext_path)
                } else {
                    PathBuf::from(path)
                }
            }
        }
    }

    fn preload_imports(
        &mut self,
        targets: &[MettaImportTarget],
        current_dir: &Path,
    ) -> Result<(), WamError> {
        for target in targets {
            let candidate = Self::resolve_import_candidate(target, current_dir);
            let canonical = std::fs::canonicalize(&candidate).map_err(|e| {
                WamError(format!(
                    "import!: cannot find '{}': {e}",
                    candidate.display()
                ))
            })?;
            if !self.imported_paths.insert(canonical.clone()) {
                continue;
            }
            let result = (|| -> Result<(), WamError> {
                let imported_src = std::fs::read_to_string(&canonical).map_err(|e| {
                    WamError(format!(
                        "import!: cannot read '{}': {e}",
                        canonical.display()
                    ))
                })?;
                let nested_dir = canonical.parent().unwrap_or(Path::new("."));
                self.load_from_dir(&imported_src, nested_dir)
            })();
            if let Err(e) = result {
                self.imported_paths.remove(&canonical);
                return Err(e);
            }
        }
        Ok(())
    }
}

/// Returns the body of a compiled equation `(= (name args..) body)`.
fn definition_body(e: &Expr) -> Option<&Expr> {
    let Expr::List(parts) = e else { return None };
    let [Expr::Symbol(eq), Expr::List(_head), body] = &parts[..] else {
        return None;
    };
    (eq == "=").then_some(body)
}

/// Visits sub-expressions in evaluation position, skipping quoted/pattern/data payloads.
fn visit_eval_exprs<F: FnMut(&Expr)>(e: &Expr, f: &mut F) {
    let Expr::List(items) = e else {
        return;
    };
    f(e);
    if let Some((Expr::Symbol(op), rest)) = items.split_first() {
        match (op.as_str(), rest) {
            ("quote" | "Predicate", [_]) => return,
            ("add-atom" | "remove-atom", [space, _atom]) => {
                visit_eval_exprs(space, f);
                return;
            }
            ("bind!", [_name, val]) => {
                visit_eval_exprs(val, f);
                return;
            }
            ("match", [space, _pat, tmpl]) => {
                visit_eval_exprs(space, f);
                visit_eval_exprs(tmpl, f);
                return;
            }
            ("let", [_pat, val, body]) => {
                visit_eval_exprs(val, f);
                visit_eval_exprs(body, f);
                return;
            }
            ("let*", [Expr::List(bindings), body]) => {
                for binding in bindings.iter() {
                    if let Expr::List(pair) = binding
                        && let [_pat, val] = &pair[..]
                    {
                        visit_eval_exprs(val, f);
                    } else {
                        visit_eval_exprs(binding, f);
                    }
                }
                visit_eval_exprs(body, f);
                return;
            }
            ("case", [scrut, Expr::List(arms)]) => {
                visit_eval_exprs(scrut, f);
                for arm in arms.iter() {
                    if let Expr::List(pair) = arm
                        && let [_pat, res] = &pair[..]
                    {
                        visit_eval_exprs(res, f);
                    } else {
                        visit_eval_exprs(arm, f);
                    }
                }
                return;
            }
            ("|->", [_params, body]) => {
                visit_eval_exprs(body, f);
                return;
            }
            _ => {}
        }
    }
    for item in items.iter() {
        visit_eval_exprs(item, f);
    }
}

/// Finds literal `(import! &self Target)` MeTTa file/library targets in evaluation positions.
fn collect_metta_imports(e: &Expr, out: &mut Vec<MettaImportTarget>) {
    visit_eval_exprs(e, &mut |node| {
        if let Expr::List(items) = node
            && let [Expr::Symbol(op), Expr::Symbol(space), target] = &items[..]
            && op == "import!"
            && space == "&self"
            && let Some(parsed) = parse_metta_import_target(target)
        {
            out.push(parsed);
        }
    });
}

/// Finds literal `(op_name NAME)` requests in evaluation positions.
fn collect_literal_op_names(e: &Expr, op_name: &str, out: &mut HashSet<String>) {
    visit_eval_exprs(e, &mut |node| {
        if let Expr::List(items) = node
            && let [Expr::Symbol(op), arg] = &items[..]
            && op == op_name
        {
            match arg {
                Expr::Symbol(name) if !name.starts_with('$') => {
                    out.insert(name.clone());
                }
                Expr::Str(name) => {
                    out.insert(name.clone());
                }
                _ => {}
            }
        }
    });
}

/// True if `e` contains `(import_prolog_function arg)` in evaluation position
/// (restricted to nonliteral `$var`/expr args when `nonliteral_only` is true).
fn has_import_prolog_function(e: &Expr, nonliteral_only: bool) -> bool {
    let mut found = false;
    visit_eval_exprs(e, &mut |node| {
        if !found
            && let Expr::List(items) = node
            && let [Expr::Symbol(op), arg] = &items[..]
            && op == "import_prolog_function"
        {
            let is_literal = matches!(arg, Expr::Symbol(name) if !name.starts_with('$'))
                || matches!(arg, Expr::Str(_));
            if !nonliteral_only || !is_literal {
                found = true;
            }
        }
    });
    found
}

/// True for `(= ..)` forms. Other top-level forms (types, facts) are handled by later tickets.
fn is_equation(e: &Expr) -> bool {
    matches!(e, Expr::List(p) if matches!(p.first(), Some(Expr::Symbol(s)) if s == "="))
}

/// Prints an expression the way the VM backend does (`True` prints as `true`).
#[must_use]
pub fn show(e: &Expr) -> String {
    match e {
        Expr::Symbol(s) => s.as_str().into(),
        Expr::Number(n) => n.to_string(),
        Expr::Str(s) => format!("\"{s}\""),
        Expr::List(items) => {
            let inner: Vec<String> = items.iter().map(show).collect();
            format!("({})", inner.join(" "))
        }
    }
}

/// Loads all definitions of `src`, runs each `!` form, returns one printed line per runnable: `[r1, r2]`.
///
/// # Errors
/// Returns the first parse, lowering or evaluation error.
pub fn run_source(src: &str) -> Result<Vec<String>, WamError> {
    let forms = crate::parser::parse_forms(src)?;
    let mut wam = Wam::new();
    wam.load(src)?;
    let mut lines = Vec::new();
    for form in &forms {
        if let crate::parser::TopForm::Runnable(e) = form {
            let results = wam.eval(e)?;
            let items: Vec<String> = results.iter().map(show).collect();
            lines.push(format!("[{}]", items.join(", ")));
        }
    }
    Ok(lines)
}

/// Finds calls `(f .. sym ..)` where `sym` fills an `Atom`-typed slot of `f`, and builds the
/// `(: f_Spec_[sym] sig)` facts for every declared signature of `f`.
fn collect_specializations(e: &Expr, sigs: &lower::Sigs, forms: &[TopForm], out: &mut Vec<Expr>) {
    let Expr::List(items) = e else { return };
    if let Some((Expr::Symbol(f), args)) = items.split_first()
        && let Some(q) = sigs.get(f)
    {
        for (a, &quoted) in args.iter().zip(q) {
            if let (true, Expr::Symbol(sym)) = (quoted, a) {
                for form in forms {
                    if let TopForm::Definition(Expr::List(p)) = form
                        && let [Expr::Symbol(c), Expr::Symbol(n), sig] = &p[..]
                        && c == ":"
                        && n == f
                    {
                        let name = Expr::Symbol(format!("{f}_Spec_[{sym}]"));
                        let fact =
                            Expr::List(vec![Expr::Symbol(":".into()), name, sig.clone()].into());
                        if !out.contains(&fact) {
                            out.push(fact);
                        }
                    }
                }
            }
        }
    }
    for i in items.iter() {
        collect_specializations(i, sigs, forms, out);
    }
}
