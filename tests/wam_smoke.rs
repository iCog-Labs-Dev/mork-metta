//! P0 smoke test: mork-metta can embed WAM-Core.
#![cfg(feature = "wam")]

use wam_core::{LeafAnswer, MachineBuilder, Term};

#[test]
fn wam_runs_arithmetic_query() {
    let mut m = MachineBuilder::default().build();
    let answers: Vec<_> = m.run_query("X is 1+2.").collect();
    assert_eq!(
        answers,
        vec![Ok(LeafAnswer::from_bindings([("X", Term::integer(3))]))]
    );
}

#[test]
fn wam_consults_clauses_and_backtracks() {
    let mut m = MachineBuilder::default().build();
    m.consult_module_string("user", "f(a). f(b).");
    let xs: Vec<_> = m
        .run_query("f(X).")
        .map(|a| match a.unwrap() {
            LeafAnswer::LeafAnswer { bindings, .. } => bindings["X"].clone(),
            other => panic!("unexpected {other:?}"),
        })
        .collect();
    assert_eq!(xs, vec![Term::atom("a"), Term::atom("b")]);
}
