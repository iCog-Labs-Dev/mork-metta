//! Lowers MeTTa expressions to Prolog clause terms.
//!
//! A MeTTa function `(= (f p1 .. pn) body)` becomes the clause `f(P1, .., Pn, Out) :- Goals`.

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};

use wam_core::Term;

use crate::atom::Numeric;
use crate::parser::Expr;

/// Functor encoding a MeTTa string literal: `'$str'(Atom)`.
pub(super) const STR: &str = "$str";

/// Functor encoding a quoted MeTTa decimal literal: `'$dec'(CanonicalTextAtom)`.
pub(super) const DEC: &str = "$dec";

/// Canonical decimal text matching `dashu::Decimal` numeric equality.
pub(super) fn canonical_decimal(d: &dashu::Decimal) -> String {
    if *d == dashu::Decimal::ZERO {
        return "0".to_string();
    }
    let s = d.to_string();
    if let Some((int_part, frac_part)) = s.split_once('.') {
        let trimmed = frac_part.trim_end_matches('0');
        if trimmed.is_empty() {
            int_part.to_string()
        } else {
            format!("{int_part}.{trimmed}")
        }
    } else {
        s
    }
}

/// Lowers expressions given the set of user-defined function names.
pub struct Lowerer<'d> {
    defs: &'d HashMap<String, Vec<usize>>,
    next: usize,
    /// Goals for calls found inside patterns; run after the pattern is unified.
    deferred: Vec<Term>,
    /// Goals binding numeric literals found inside patterns; run before pattern unification.
    deferred_nums: Vec<Term>,
    /// Auxiliary clauses made by `lift`.
    aux: Vec<Term>,
    /// True while lowering quoted data: patterns are not evaluated.
    quoting: bool,
    /// Per function, which argument positions are typed `Atom` or `Expression` (passed unevaluated).
    sigs: Option<&'d Sigs>,
    /// Parameters of the rule being lowered that hold unevaluated atoms.
    atom_vars: Vec<String>,
    /// Variable names known to hold numbers at this point (proved by a comparison).
    num_vars: Vec<String>,
    /// Arithmetic temp var name -> the `V_` vars whose number/1 check guards it.
    temp_src: Vec<(String, Vec<String>)>,
    /// The rule being lowered: (name, arity without Out). Self-calls whose args are all numbers go to `num_name(name)`.
    cur: Option<(String, usize)>,
}

/// Argument positions typed `Atom` or `Expression`, per function name.
pub type Sigs = HashMap<String, Vec<bool>>;

/// Lowers one builtin form. `Ok(true)`: handled. `Ok(false)`: shape does not match; use the generic call path.
type Builtin = fn(&mut Lowerer<'_>, &str, &[Expr], &Term, &mut Vec<Term>) -> Result<bool, String>;

/// One row per builtin head name.
const BUILTINS: &[(&str, Builtin)] = &[
    ("if", |l, h, r, o, g| l.b_if(h, r, o, g)),
    ("pow-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("sqrt-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("abs-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("log-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("trunc-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("ceil-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("floor-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("round-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("sin-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("asin-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("cos-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("acos-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("tan-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("atan-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("isnan-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("isinf-math", |l, h, r, o, g| l.b_math(h, r, o, g)),
    ("|->", |l, h, r, o, g| l.b_lambda(h, r, o, g)),
    ("chain", |l, h, r, o, g| l.b_chain(h, r, o, g)),
    ("eval", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("repr", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("parse", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("map-atom", |l, h, r, o, g| l.b_prelude2(h, r, o, g)),
    ("maplist", |l, h, r, o, g| l.b_prelude2(h, r, o, g)),
    ("min-atom", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("max-atom", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("min", |l, h, r, o, g| l.b_arith(h, r, o, g)),
    ("max", |l, h, r, o, g| l.b_arith(h, r, o, g)),
    ("/", |l, h, r, o, g| l.b_arith(h, r, o, g)),
    ("+", |l, h, r, o, g| l.b_arith(h, r, o, g)),
    ("-", |l, h, r, o, g| l.b_arith(h, r, o, g)),
    ("*", |l, h, r, o, g| l.b_arith(h, r, o, g)),
    ("%", |l, h, r, o, g| l.b_arith(h, r, o, g)),
    ("test", |l, h, r, o, g| l.b_test(h, r, o, g)),
    ("<", |l, h, r, o, g| l.b_cmp(h, r, o, g)),
    (">", |l, h, r, o, g| l.b_cmp(h, r, o, g)),
    ("<=", |l, h, r, o, g| l.b_cmp(h, r, o, g)),
    (">=", |l, h, r, o, g| l.b_cmp(h, r, o, g)),
    ("==", |l, h, r, o, g| l.b_cmp(h, r, o, g)),
    ("is-var", |l, h, r, o, g| l.b_is_var(h, r, o, g)),
    ("and", |l, h, r, o, g| l.b_and_or(h, r, o, g)),
    ("or", |l, h, r, o, g| l.b_and_or(h, r, o, g)),
    ("not", |l, h, r, o, g| l.b_not(h, r, o, g)),
    ("let", |l, h, r, o, g| l.b_let(h, r, o, g)),
    ("let*", |l, h, r, o, g| l.b_let_star(h, r, o, g)),
    ("case", |l, h, r, o, g| l.b_case(h, r, o, g)),
    ("superpose", |l, h, r, o, g| l.b_superpose(h, r, o, g)),
    ("collapse", |l, h, r, o, g| l.b_collapse(h, r, o, g)),
    ("hyperpose", |l, h, r, o, g| l.b_hyperpose(h, r, o, g)),
    ("once", |l, h, r, o, g| l.b_once(h, r, o, g)),
    ("=", |l, h, r, o, g| l.b_eq(h, r, o, g)),
    ("progn", |l, h, r, o, g| l.b_progn(h, r, o, g)),
    ("translatePredicate", |l, h, r, o, g| l.b_translate_predicate(h, r, o, g)),
    ("prog1", |l, h, r, o, g| l.b_progn(h, r, o, g)),
    ("#+", |l, h, r, o, g| l.b_clp(h, r, o, g)),
    ("foldall", |l, h, r, o, g| l.b_foldall(h, r, o, g)),
    ("forall", |l, h, r, o, g| l.b_foldall(h, r, o, g)),
    ("cons-atom", |l, h, r, o, g| l.b_prelude2(h, r, o, g)),
    ("car-atom", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("cdr-atom", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("index-atom", |l, h, r, o, g| l.b_prelude2(h, r, o, g)),
    ("id", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("=alpha", |l, h, r, o, g| l.b_prelude2(h, r, o, g)),
    ("xor", |l, h, r, o, g| l.b_prelude2(h, r, o, g)),
    ("first-from-pair", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("second-from-pair", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("cut", |l, h, r, o, g| l.b_cut(h, r, o, g)),
    ("quote", |l, h, r, o, g| l.b_quote(h, r, o, g)),
    ("call", |l, h, r, o, g| l.b_same(h, r, o, g)),
    ("reduce", |l, h, r, o, g| l.b_same(h, r, o, g)),
    ("append", |l, h, r, o, g| l.b_append(h, r, o, g)),
    ("msort", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("size-atom", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("length", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("member", |l, h, r, o, g| l.b_prelude2(h, r, o, g)),
    ("get-type", |l, h, r, o, g| l.b_prelude_q(h, r, o, g)),
    ("get-metatype", |l, h, r, o, g| l.b_prelude_q(h, r, o, g)),
    ("is-expr", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("is-member", |l, h, r, o, g| l.b_prelude2(h, r, o, g)),
    ("unique-atom", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("alpha-unique-atom", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("union-atom", |l, h, r, o, g| l.b_prelude2(h, r, o, g)),
    ("intersection-atom", |l, h, r, o, g| {
        l.b_prelude2(h, r, o, g)
    }),
    ("subtraction-atom", |l, h, r, o, g| l.b_prelude2(h, r, o, g)),
    ("unique", |l, h, r, o, g| l.b_stream(h, r, o, g)),
    ("union", |l, h, r, o, g| l.b_stream(h, r, o, g)),
    ("intersection", |l, h, r, o, g| l.b_stream(h, r, o, g)),
    ("subtraction", |l, h, r, o, g| l.b_stream(h, r, o, g)),
    ("match", |l, h, r, o, g| l.b_match(h, r, o, g)),
    ("add-atom", |l, h, r, o, g| l.b_space_pat(h, r, o, g)),
    ("remove-atom", |l, h, r, o, g| l.b_space_pat(h, r, o, g)),
    ("get-atoms", |l, h, r, o, g| l.b_space_atoms(h, r, o, g)),
    ("new-space", |l, h, r, o, g| l.b_new_space(h, r, o, g)),
    ("bind!", |l, h, r, o, g| l.b_bind(h, r, o, g)),
    ("get-state", |l, h, r, o, g| l.b_prelude(h, r, o, g)),
    ("change-state!", |l, h, r, o, g| l.b_prelude2(h, r, o, g)),
    ("empty", |l, h, r, o, g| l.b_empty(h, r, o, g)),
    ("Empty", |l, h, r, o, g| l.b_empty(h, r, o, g)),
];

impl<'d> Lowerer<'d> {
    /// Creates a lowerer that treats names in `defs` as function calls.
    #[must_use]
    pub fn new(defs: &'d HashMap<String, Vec<usize>>) -> Self {
        Self {
            defs,
            next: 0,
            deferred: Vec::new(),
            deferred_nums: Vec::new(),
            aux: Vec::new(),
            quoting: false,
            sigs: None,
            atom_vars: Vec::new(),
            num_vars: Vec::new(),
            temp_src: Vec::new(),
            cur: None,
        }
    }

    /// Makes calls respect `(: f (-> ..))` signatures.
    #[must_use]
    pub fn with_sigs(mut self, sigs: &'d Sigs) -> Self {
        self.sigs = Some(sigs);
        self
    }

    /// Moves `body` into an auxiliary predicate and returns the call to it.
    fn lift(&mut self, body: Term) -> Term {
        let mut vars = Vec::new();
        collect_vars(&body, &mut vars);
        let n = AUX_COUNTER.fetch_add(1, Ordering::Relaxed);
        let name = format!("$aux{n}");
        let args: Vec<Term> = vars.into_iter().map(Term::Var).collect();
        let head = if args.is_empty() {
            Term::Atom(name)
        } else {
            Term::Compound(name, args)
        };
        self.aux.push(Term::Compound(":-".into(), vec![head.clone(), body]));
        head
    }

    /// Auxiliary clauses made since the last call.
    pub fn take_aux(&mut self) -> Vec<Term> {
        std::mem::take(&mut self.aux)
    }

    fn fresh(&mut self) -> Term {
        self.next += 1;
        Term::Var(format!("T{}", self.next))
    }

    /// Lowers a pattern or data expression (no function calls).
    ///
    /// # Errors
    /// Returns a message for strings, decimals and non-symbol heads.
    pub fn pattern(&mut self, e: &Expr) -> Result<Term, String> {
        match e {
            Expr::Symbol(s) => match s.strip_prefix('$') {
                Some(name) => Ok(Term::Var(format!("V_{name}"))),
                None => Ok(Term::Atom(match s.as_str() {
                    "true" => "True".into(),
                    "false" => "False".into(),
                    _ => s.clone(),
                })),
            },
            Expr::Number(Numeric::Int(i)) if i64::try_from(i).is_ok() => {
                Ok(Term::Integer(i.clone()))
            }
            Expr::Number(Numeric::Dec(d)) if self.quoting => {
                Ok(Term::compound(DEC, [Term::atom(canonical_decimal(d))]))
            }
            Expr::Number(n) => {
                let v = self.fresh();
                let goal = number_goal(&v, n);
                self.deferred_nums.push(goal);
                Ok(v)
            }
            Expr::Str(s) => Ok(Term::Compound(STR.into(), vec![Term::Atom(s.clone())])),
            Expr::List(items) => {
                if !self.quoting
                    && let Some(Expr::Symbol(h)) = items.first()
                    && !h.starts_with('$')
                    && (self.defs.contains_key(h)
                        || (h != "quote"
                            && h != "empty"
                            && h != "Empty"
                            && BUILTINS.iter().any(|(n, _)| *n == h.as_str())))
                {
                    let v = self.fresh();
                    let mut local = Vec::new();
                    self.body(e, &v, &mut local)?;
                    self.deferred.append(&mut local);
                    return Ok(v);
                }
                if let [Expr::Symbol(c), h, t] = &items[..]
                    && c == "cons"
                {
                    return Ok(Term::Compound(
                        "[|]".into(),
                        vec![self.pattern(h)?, self.pattern(t)?],
                    ));
                }
                let args = items
                    .iter()
                    .map(|a| self.pattern(a))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Term::List(args))
            }
        }
    }

    /// Lowers `e` so that evaluating it binds `out`; appends goals to `goals`.
    ///
    /// # Errors
    /// Returns a message when a sub-expression cannot be lowered.
    pub fn body(&mut self, e: &Expr, out: &Term, goals: &mut Vec<Term>) -> Result<(), String> {
        if let Expr::List(items) = e
            && let Some((Expr::Symbol(h), rest)) = items.split_first()
            && !h.starts_with('$')
        {
            if let Some((_, f)) = BUILTINS.iter().find(|(n, _)| *n == h.as_str())
                && f(self, h, rest, out, goals)?
            {
                return Ok(());
            }
            let args_start = goals.len();
            let mut args = Vec::with_capacity(rest.len() + 1);
            let quoted_pos = self.sigs.and_then(|s| s.get(h.as_str())).cloned();
            let mut known_all = true;
            for (i, a) in rest.iter().enumerate() {
                if quoted_pos
                    .as_ref()
                    .is_some_and(|q| q.get(i).copied().unwrap_or(false))
                {
                    known_all = false;
                    let v = self.fresh();
                    let t = self.quoted(a)?;
                    self.drain_deferred(goals);
                    goals.push(unify(v.clone(), t));
                    args.push(v);
                } else {
                    let (v, k) = self.operand(a, goals)?;
                    known_all &= k;
                    args.push(v);
                }
            }
            if self
                .defs
                .get(h)
                .and_then(|a| a.iter().min())
                .is_some_and(|&n| args.len() < n)
            {
                // Under-saturated call: a partial application value.
                goals.push(unify(
                    out.clone(),
                    Term::List(vec![
                        Term::Atom("partial".into()),
                        Term::Atom(h.clone()),
                        Term::List(args),
                    ]),
                ));
            } else if let Some(&max) = self.defs.get(h).and_then(|a| a.iter().max())
                && args.len() > max
            {
                // Over-saturated call: call with `max` args, then apply the result to the rest.
                let extra = args.split_off(max);
                let v = self.fresh();
                args.push(v.clone());
                goals.push(Term::Compound(h.clone(), args));
                let mut call = vec![v];
                call.extend(extra);
                goals.push(Term::Compound(
                    "apply_p".into(),
                    vec![Term::List(call), out.clone()],
                ));
            } else if self.defs.contains_key(h) {
                let to_num = known_all
                    && self
                        .cur
                        .as_ref()
                        .is_some_and(|(n, a)| n == h && *a == args.len());
                let callee = if to_num { num_name(h) } else { h.clone() };
                args.push(out.clone());
                goals.push(Term::Compound(callee, args));
            } else if h == "cons" && args.len() == 2 {
                let t = args.pop().expect("two args");
                let hd = args.pop().expect("two args");
                goals.push(unify(
                    out.clone(),
                    Term::Compound("[|]".into(), vec![hd, t]),
                ));
            } else {
                let mut items = Vec::with_capacity(args.len() + 1);
                items.push(Term::Atom(h.clone()));
                items.append(&mut args);
                // Unify the constructor with the expected result BEFORE the argument
                // calls run, so a known result prunes recursion (inverted `plus`).
                goals.insert(args_start, unify(out.clone(), Term::List(items)));
            }
            return Ok(());
        }
        if let Expr::List(items) = e
            && !items.is_empty()
        {
            let mut args = Vec::with_capacity(items.len());
            for a in items.iter() {
                let (v, _) = self.operand(a, goals)?;
                args.push(v);
            }
            if matches!(items.first(), Some(Expr::Symbol(v)) if self.atom_vars.contains(v)) {
                goals.push(unify(out.clone(), Term::List(args)));
            } else if items.len() > 1
                && matches!(items.first(), Some(Expr::Symbol(_) | Expr::List(_)))
            {
                // A variable or lambda in head position is called at run time.
                goals.push(Term::Compound(
                    "apply_p".into(),
                    vec![Term::List(args), out.clone()],
                ));
            } else {
                goals.push(unify(out.clone(), Term::List(args)));
            }
            return Ok(());
        }
        if matches!(e, Expr::Symbol(s) if s == "Empty") {
            goals.push(atom("fail"));
            return Ok(());
        }
        if let Expr::Number(n) = e
            && !matches!(n, Numeric::Int(i) if i64::try_from(i).is_ok())
        {
            goals.push(number_goal(out, n));
            return Ok(());
        }
        let p = self.pattern(e)?;
        goals.push(unify(out.clone(), p));
        Ok(())
    }

    /// Lowers one `(= (f p..) body)` definition to a clause term.
    ///
    /// # Errors
    /// Returns a message when `def` is not a well-formed definition.
    pub fn rule(&mut self, def: &Expr) -> Result<(String, Term), String> {
        Ok(self.rule_impl(def, false)?.expect("non-num rule always lowers"))
    }

    /// Lowers the numeric fast copy `f$num` of a definition: plain `$param`s are assumed numbers.
    /// `None` for arity 0. Use a fresh `Lowerer`.
    ///
    /// # Errors
    /// Same as [`Self::rule`].
    pub fn rule_num(&mut self, def: &Expr) -> Result<Option<(String, Term)>, String> {
        self.rule_impl(def, true)
    }

    fn rule_impl(&mut self, def: &Expr, num: bool) -> Result<Option<(String, Term)>, String> {
        let Expr::List(parts) = def else {
            return Err("definition must be a list".into());
        };
        let [Expr::Symbol(eq), Expr::List(head), body] = &parts[..] else {
            return Err(format!(
                "definition must be (= (f ..) body): {}",
                super::show(def)
            ));
        };
        if eq != "=" {
            return Err(format!(
                "definition must start with =: {}",
                super::show(def)
            ));
        }
        let Some((Expr::Symbol(name), pats)) = head.split_first() else {
            return Err(format!(
                "definition head must start with a symbol: {}",
                super::show(def)
            ));
        };
        if num && pats.is_empty() {
            return Ok(None);
        }
        self.cur = (!pats.is_empty()).then(|| (name.clone(), pats.len()));
        if num {
            for p in pats {
                if let Expr::Symbol(s) = p
                    && let Some(v) = s.strip_prefix('$')
                {
                    self.num_vars.push(format!("V_{v}"));
                }
            }
        }
        self.atom_vars = self
            .sigs
            .and_then(|s| s.get(name.as_str()))
            .map(|q| {
                pats.iter()
                    .zip(q)
                    .filter_map(|(p, &quoted)| match p {
                        Expr::Symbol(v) if quoted && v.starts_with('$') => Some(v.clone()),
                        _ => None,
                    })
                    .collect()
            })
            .unwrap_or_default();
        let mut args = pats
            .iter()
            .map(|p| self.pattern(p))
            .collect::<Result<Vec<_>, _>>()?;
        let out = Term::Var("Out".into());
        args.push(out.clone());
        let mut goals = Vec::new();
        self.drain_deferred(&mut goals);
        self.body(body, &out, &mut goals)?;
        let head_name = if num { num_name(name) } else { name.clone() };
        let clause = Term::Compound(
            ":-".into(),
            vec![Term::Compound(head_name.clone(), args), conjunction(goals)],
        );
        Ok(Some((head_name, clause)))
    }

}

fn unify(a: Term, b: Term) -> Term {
    Term::Compound("=".into(), vec![a, b])
}

fn atom(s: &str) -> Term {
    Term::Atom(s.into())
}

/// `( X == 'True' ; X == true )` — MeTTa booleans may be written either way.
fn truthy(x: &Term) -> Term {
    Term::Compound(
        ";".into(),
        vec![
            Term::Compound("==".into(), vec![x.clone(), atom("True")]),
            Term::Compound("==".into(), vec![x.clone(), atom("true")]),
        ],
    )
}

/// Name of the numeric fast copy of function `name`.
pub(super) fn num_name(name: &str) -> String {
    format!("{name}$num")
}

/// `( Cond -> Then ; Else )`
fn if_then_else(cond: Term, then: Term, els: Term) -> Term {
    Term::Compound(
        ";".into(),
        vec![Term::Compound("->".into(), vec![cond, then]), els],
    )
}

static AUX_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn collect_vars(t: &Term, out: &mut Vec<String>) {
    match t {
        Term::Var(v) => {
            if !out.contains(v) {
                out.push(v.clone());
            }
        }
        Term::List(xs) | Term::Compound(_, xs) => xs.iter().for_each(|x| collect_vars(x, out)),
        _ => {}
    }
}

pub(super) fn conjunction(mut goals: Vec<Term>) -> Term {
    let mut acc = goals.pop().unwrap_or_else(|| Term::Atom("true".into()));
    while let Some(g) = goals.pop() {
        acc = Term::Compound(",".into(), vec![g, acc]);
    }
    acc
}

/// Goal that binds `v` to the number `n` by parsing its text (floats and big integers
/// cannot cross the fork's term bridge directly).
fn number_goal(v: &Term, n: &Numeric) -> Term {
    let mut text = n.to_string();
    if matches!(n, Numeric::Dec(_)) && !text.contains('.') {
        // Prolog reads `3` as an integer; a decimal must stay a float.
        match text.find(['e', 'E']) {
            Some(at) => text.insert_str(at, ".0"),
            None => text.push_str(".0"),
        }
    }
    let codes = text
        .chars()
        .map(|c| Term::Integer(u32::from(c).into()))
        .collect();
    Term::Compound("number_codes".into(), vec![v.clone(), Term::List(codes)])
}

/// Unifies a runtime value with a lowered pattern, normalizing `'$dec'(Text)` against floats.
fn pattern_unify(pat: &Expr, val: Term, compiled: Term) -> Term {
    if matches!(pat, Expr::Symbol(_))
        || (matches!(pat, Expr::List(_)) && matches!(compiled, Term::Var(_)))
    {
        unify(val, compiled)
    } else {
        Term::Compound("metta_unify_".into(), vec![val, compiled])
    }
}
