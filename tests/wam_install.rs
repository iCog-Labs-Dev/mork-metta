//! Ticket 09: hand-built WAM code installed through the fork runs.
#![cfg(feature = "wam")]

use wam_core::{LeafAnswer, MachineBuilder};

#[test]
fn installed_unit_fact_succeeds_for_its_value() {
    let mut m = MachineBuilder::default().build();
    m.install_unit_fact("f", 1);
    let answers: Vec<_> = m.run_query("f(1).").collect();
    assert_eq!(answers, vec![Ok(LeafAnswer::True)]);
}

#[test]
fn installed_unit_fact_fails_for_other_value() {
    let mut m = MachineBuilder::default().build();
    m.install_unit_fact("f", 1);
    let answers: Vec<_> = m.run_query("f(2).").collect();
    assert_eq!(answers, vec![Ok(LeafAnswer::False)]);
}
