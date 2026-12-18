use std::collections::HashMap;

use wam_core::{SpaceHookError, SpaceHooks, Term};

use crate::atom::{Atom, Numeric};
use crate::parser::{Expr, expr_to_atom};
use crate::space::{MorkSpace, Pattern, Space};

use super::{DEC, STR, back, canonical_decimal};

#[derive(Default)]
pub(super) struct MorkHooks {
    spaces: HashMap<String, MorkSpace>,
}

impl SpaceHooks for MorkHooks {
    fn add(&mut self, space: &str, term: &Term) -> Result<(), SpaceHookError> {
        let atom = expr_to_atom(&space_expr(term)?);
        self.spaces
            .entry(space.to_owned())
            .or_insert_with(MorkSpace::new)
            .add_atom(&atom)
            .map_err(SpaceHookError::new)
    }

    fn remove(&mut self, space: &str, term: &Term) -> Result<(), SpaceHookError> {
        if let Some(space) = self.spaces.get(space) {
            let atom = expr_to_atom(&space_expr(term)?);
            space.remove_atom(&atom).map_err(SpaceHookError::new)?;
        }
        Ok(())
    }

    fn matches(&mut self, space: &str, term: &Term) -> Result<Vec<Term>, SpaceHookError> {
        let Some(space) = self.spaces.get(space) else {
            return Ok(Vec::new());
        };
        let pattern = if matches!(term, Term::Var(_)) {
            Pattern::Any
        } else {
            Pattern::from_expr(&space_expr(term)?)
        };
        space
            .match_atoms(&pattern)
            .into_iter()
            .enumerate()
            .map(|(index, found)| space_term(&found.atom, index))
            .collect()
    }
}

fn space_expr(term: &Term) -> Result<Expr, SpaceHookError> {
    match term {
        Term::Var(name) => Ok(Expr::Symbol(format!("${name}"))),
        Term::List(items) => {
            let items = items.iter().map(space_expr).collect::<Result<Vec<_>, _>>()?;
            Ok(Expr::List(items.into()))
        }
        // DEC and STR keep their special host-term representation via back().
        Term::Compound(h, _) if h == STR || h == DEC => {
            back(term).map_err(|err| SpaceHookError::new(err.0))
        }
        // Generic compounds round-trip as Expr::List with the head first and each
        // argument recursively converted, so distinct variable names survive.
        Term::Compound(h, args) => {
            let mut items = Vec::with_capacity(1 + args.len());
            items.push(Expr::Symbol(h.clone()));
            for arg in args {
                items.push(space_expr(arg)?);
            }
            Ok(Expr::List(items.into()))
        }
        _ => back(term).map_err(|err| SpaceHookError::new(err.0)),
    }
}

fn decimal_term(value: &dashu::Decimal) -> Term {
    Term::compound(DEC, [Term::atom(canonical_decimal(value))])
}

fn parse_decimal_sym(s: &str) -> Option<dashu::Decimal> {
    if s.contains('_') {
        return None;
    }
    let unsigned = s.strip_prefix('-').unwrap_or(s);
    let first = *unsigned.as_bytes().first()?;
    if !(first.is_ascii_digit() || first == b'.') {
        return None;
    }
    if !(s.contains('.') || s.contains('e') || s.contains('E')) {
        return None;
    }
    s.parse::<dashu::Decimal>().ok()
}

fn space_term(atom: &Atom, index: usize) -> Result<Term, SpaceHookError> {
    match atom {
        // A snapshot is written as one Prolog list. Each stored atom has its own variables.
        Atom::Sym(name) if name.starts_with('$') => Ok(Term::Var(format!("A{index}_{name}"))),
        Atom::Sym(name) => match parse_decimal_sym(name.as_str()) {
            Some(ref value) => Ok(decimal_term(value)),
            None => Ok(Term::atom(name.as_str())),
        },
        Atom::Str(text) => Ok(Term::compound(STR, [Term::atom(text.as_ref())])),
        Atom::Num(Numeric::Int(value)) => Ok(Term::integer(value.clone())),
        Atom::Num(Numeric::Dec(value)) => Ok(decimal_term(value)),
        Atom::Expr(items) => {
            let items = items
                .iter()
                .map(|item| space_term(item, index))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Term::list(items))
        }
        Atom::Closure(_) | Atom::Gnd(_) => Err(SpaceHookError::new("unsupported WAM space atom")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dashu::Decimal;

    #[test]
    fn space_expr_compound_preserves_distinct_variables() {
        let term = Term::Compound(
            "pair".into(),
            vec![Term::Var("X".into()), Term::Var("Y".into())],
        );
        let expr = space_expr(&term).unwrap();
        assert_eq!(
            expr,
            Expr::List(
                vec![
                    Expr::Symbol("pair".into()),
                    Expr::Symbol("$X".into()),
                    Expr::Symbol("$Y".into()),
                ]
                .into()
            )
        );
    }

    #[test]
    fn space_expr_compound_preserves_repeated_variable() {
        let term = Term::Compound(
            "dup".into(),
            vec![Term::Var("X".into()), Term::Var("X".into())],
        );
        let expr = space_expr(&term).unwrap();
        assert_eq!(
            expr,
            Expr::List(
                vec![
                    Expr::Symbol("dup".into()),
                    Expr::Symbol("$X".into()),
                    Expr::Symbol("$X".into()),
                ]
                .into()
            )
        );
    }

    #[test]
    fn space_expr_string_via_back() {
        let term = Term::Compound(STR.to_string(), vec![Term::atom("hello")]);
        let expr = space_expr(&term).unwrap();
        assert_eq!(expr, Expr::Str("hello".into()));
    }

    #[test]
    fn space_expr_decimal_via_back() {
        let value: Decimal = "1.234567890123456789".parse().unwrap();
        let term = Term::Compound(DEC.to_string(), vec![Term::atom(canonical_decimal(&value))]);
        let expr = space_expr(&term).unwrap();
        assert_eq!(expr, Expr::Number(Numeric::Dec(value)));
    }
}
