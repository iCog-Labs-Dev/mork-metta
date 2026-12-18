#![cfg(feature = "wam")]

use mork_metta::atom::Numeric;
use mork_metta::parser::{Expr, TopForm, parse_forms};
use mork_metta::wam::Wam;

const DEFS: &str = "\
(= (id $x) $x)
(= (second (cons $a (cons $b $L))) $b)
(= (wrap $x) (box (id $x)))
(= (pick a) 1)
(= (pick b) 2)
";

fn show(e: &Expr) -> String {
    match e {
        Expr::Symbol(s) => s.clone(),
        Expr::Number(Numeric::Int(i)) => i.to_string(),
        Expr::List(items) => {
            let parts: Vec<String> = items.iter().map(show).collect();
            format!("({})", parts.join(" "))
        }
        other => panic!("unexpected expr in test: {other:?}"),
    }
}

fn run(src_defs: &str, query: &str) -> Vec<String> {
    let mut wam = Wam::new();
    wam.load(src_defs).unwrap();
    let forms = parse_forms(&format!("!{query}")).unwrap();
    let TopForm::Runnable(e) = &forms[0] else {
        panic!("expected runnable form, got {:?}", forms[0]);
    };
    wam.eval(e).unwrap().iter().map(show).collect()
}

#[test]
fn id_returns_argument() {
    assert_eq!(run(DEFS, "(id 5)"), vec!["5"]);
}

#[test]
fn second_extracts_second_element() {
    assert_eq!(run(DEFS, "(second (cons 1 (cons 2 ())))"), vec!["2"]);
}

#[test]
fn second_no_match_is_empty() {
    assert_eq!(run(DEFS, "(second (cons 1 ()))"), Vec::<String>::new());
}

#[test]
fn wrap_calls_nested_definition() {
    assert_eq!(run(DEFS, "(wrap 7)"), vec!["(box 7)"]);
}

#[test]
fn cons_builds_list_cell() {
    assert_eq!(run(DEFS, "(cons 1 ())"), vec!["(1)"]);
}

#[test]
fn pick_b_returns_two() {
    assert_eq!(run(DEFS, "(pick b)"), vec!["2"]);
}

#[test]
fn pick_a_returns_one() {
    assert_eq!(run(DEFS, "(pick a)"), vec!["1"]);
}

#[test]
fn fib_10() {
    let src = "(= (fib $n) (if (< $n 2) $n (+ (fib (- $n 1)) (fib (- $n 2)))))";
    assert_eq!(run(src, "(fib 10)"), vec!["55"]);
}

#[test]
fn factorial_5() {
    let src = "(= (fact $n) (if (== $n 0) 1 (* $n (fact (- $n 1)))))";
    assert_eq!(run(src, "(fact 5)"), vec!["120"]);
}

#[test]
fn if_false_branch() {
    let src = "(= (p $x) (if (> $x 5) big small))";
    assert_eq!(run(src, "(p 1)"), vec!["small"]);
    assert_eq!(run(src, "(p 9)"), vec!["big"]);
}

#[test]
fn tuple_data_returned() {
    let src = "(= (t) (1 2 3))";
    assert_eq!(run(src, "(t)"), vec!["(1 2 3)"]);
}

#[test]
fn tuple_with_call() {
    let src = "(= (t $x) ($x (+ $x 1)))";
    assert_eq!(run(src, "(t 5)"), vec!["(5 6)"]);
}

#[test]
fn string_roundtrip() {
    let src = "(= (s) \"hi\")";
    let mut wam = Wam::new();
    wam.load(src).unwrap();
    let forms = parse_forms("!(s)").unwrap();
    let TopForm::Runnable(e) = &forms[0] else {
        panic!("expected runnable form, got {:?}", forms[0]);
    };
    assert_eq!(wam.eval(e).unwrap(), vec![Expr::Str("hi".to_string())]);
}

#[test]
fn non_equation_forms_skipped() {
    let src = "(: f (-> Number Number))\n(foo 1)\n(= (f $x) $x)";
    assert_eq!(run(src, "(f 4)"), vec!["4"]);
}

#[test]
fn and_or() {
    let src = "!(if (or (and true false) true) 1 2)";
    assert_eq!(mork_metta::wam::run_source(src).unwrap(), vec!["[1]"]);
}

#[test]
fn not_true() {
    let src = "!(not True)";
    assert_eq!(mork_metta::wam::run_source(src).unwrap(), vec!["[False]"]);
}

#[test]
fn let_basic() {
    let src = "!(let $x 5 (+ $x 1))";
    assert_eq!(mork_metta::wam::run_source(src).unwrap(), vec!["[6]"]);
}

#[test]
fn let_star() {
    let src = "!(let* (($x 2) ($y 3)) (* $x $y))";
    assert_eq!(mork_metta::wam::run_source(src).unwrap(), vec!["[6]"]);
}

#[test]
fn case_default() {
    let src = "(= (ct $x) (case $x ((4 42) ($o 44))))\n!(ct 5)";
    assert_eq!(mork_metta::wam::run_source(src).unwrap(), vec!["[44]"]);
}

#[test]
fn superpose_two() {
    let src = "!(superpose (1 2))";
    assert_eq!(mork_metta::wam::run_source(src).unwrap(), vec!["[1, 2]"]);
}

#[test]
fn collapse_basic() {
    let src = "!(collapse (superpose (1 2)))";
    assert_eq!(mork_metta::wam::run_source(src).unwrap(), vec!["[(1 2)]"]);
}

#[test]
fn once_first() {
    let src = "!(once (superpose (1 2)))";
    assert_eq!(mork_metta::wam::run_source(src).unwrap(), vec!["[1]"]);
}

#[test]
fn quote_data() {
    let src = "!(quote (foo 1))";
    assert_eq!(mork_metta::wam::run_source(src).unwrap(), vec!["[(foo 1)]"]);
}

#[test]
fn empty_fails() {
    let src = "!(Empty)";
    assert_eq!(mork_metta::wam::run_source(src).unwrap(), vec!["[]"]);
}

#[test]
fn modulo_operator_evaluates() {
    assert_eq!(run("", "(% 10 3)"), vec!["1"]);
    assert_eq!(
        run(
            "(= (fd $n $d) (if (> (* $d $d) $n) $n (if (== 0 (% $n $d)) $d (fd $n (+ $d 1)))))",
            "(fd 15 2)"
        ),
        vec!["3"]
    );
}

#[test]
fn mork_match_keeps_vm_binding_order() {
    let facts = "(fact 2 pear)\n(fact 1 plum)";
    let query = "(collapse (match &self (fact $n $fruit) ($n $fruit)))";
    let mut vm = mork_metta::Runtime::with_space(Box::new(mork_metta::space::MorkSpace::new()));
    vm.eval_str(facts).unwrap();
    let vm_result = vm.eval_str(&format!("!{query}")).unwrap().unwrap();
    let wam_result = run(facts, query);
    assert_eq!(wam_result, vec![vm_result.to_sexpr_string()]);
    assert!(wam_result[0].contains("(1 plum)"));
    assert!(wam_result[0].contains("(2 pear)"));
}

#[test]
fn mork_space_query_behavior_matches_vm() {
    let initializer = "(fact 2)\n(fact 1)\n(link 1)\n(link 2)\n(enabled 1)\n(enabled 2)\n\
        (= (first-cut) (let* (($n (match &self (fact $x) $x)) ($_ (cut))) $n))";
    let cases = [
        ("(once (match &self (fact $x) $x))", "(1)"),
        ("(first-cut)", "(1)"),
        (
            "(match &self (fact $n) (let $_ (remove-atom &self (fact 2)) $n))",
            "(1 2)",
        ),
        ("(match &self (fact $n) $n)", "(1)"),
        (
            "(match &self (, (link $n) (enabled $n)) (let $_ (remove-atom &self (enabled 2)) $n))",
            "(1 2)",
        ),
        ("(match &self (, (link $n) (enabled $n)) $n)", "(1)"),
        ("(match &missing (fact $n) $n)", "()"),
        ("(match bogus (fact $n) $n)", "()"),
        (
            "(let $_ (add-atom &self (= (pick $x) (box $x))) (pick 7))",
            "((box 7))",
        ),
        (
            "(let $_ (remove-atom &self (= (pick $x) (box $x))) (pick 7))",
            "((pick 7))",
        ),
    ];
    let program = std::iter::once(initializer.to_owned())
        .chain(cases.iter().map(|(query, _)| format!("!(collapse {query})")))
        .collect::<Vec<_>>()
        .join("\n");
    let mut vm = mork_metta::Runtime::with_space(Box::new(mork_metta::space::MorkSpace::new()));
    vm.eval_str(initializer).unwrap();
    let actual = mork_metta::wam::run_source(&program).unwrap();
    assert_eq!(actual.len(), cases.len());
    for ((query, expected), actual) in cases.into_iter().zip(actual) {
        let vm_result = vm
            .eval_str(&format!("!(collapse {query})"))
            .unwrap()
            .unwrap();
        assert_eq!(vm_result.to_sexpr_string(), expected, "{query}");
        assert_eq!(actual, format!("[{expected}]"), "{query}");
    }

    let invalid_add = "!(add-atom bogus (fact 1))";
    let vm_error = vm.eval_str(invalid_add).unwrap_err();
    let wam_error = mork_metta::wam::run_source(invalid_add).unwrap_err();
    assert_eq!(vm_error, "expected space reference, got bogus");
    assert_eq!(wam_error.to_string(), vm_error);
}

#[test]
fn mork_decimal_space_parity_matches_vm() {
    let initializer = "\
        (hp 1.00000000000000000001)\n\
        (hp 1.00000000000000000002)\n\
        (canon 1.50)\n\
        (item (nested 1.00000000000000000001 \"hello\"))\n\
        (item (nested 1.00000000000000000002 \"1.5\"))\n\
        (price apple 1.5)\n\
        (price banana 2.25)";

    let queries = [
        "!(collapse (match &self (hp $x) $x))",
        "!(collapse (match &self (hp 1.00000000000000000001) hit))",
        "!(collapse (match &self (hp 1.00000000000000000002) hit))",
        "!(collapse (match &self (hp 1.00000000000000000003) hit))",
        "!(collapse (match &self (canon 1.5) hit))",
        "!(collapse (match &self (canon 15e-1) hit))",
        "!(collapse (match &self (item (nested 1.00000000000000000001 \"hello\")) hit))",
        "!(collapse (match &self (item (nested 1.00000000000000000001 \"world\")) hit))",
        "!(collapse (match &self (item (nested 1.00000000000000000002 \"1.5\")) hit))",
        "!(collapse (match &self (item $x) $x))",
        "!(collapse (match &self (price $k $p) ($k (+ $p 1))))",
        "!(collapse (match &self (price $k $p) ($k (* $p 2))))",
        "!(collapse (match &self (price $k $p) (if (> $p 2) ($k (+ $p 1)) ($k $p))))",
        "!(collapse (match &self (price $k $p) ($k (eval (+ $p 0.5)))))",
        "!(let $_1 (add-atom &self (dyn 1.00000000000000000001)) (let $_2 (add-atom &self (dyn 1.00000000000000000002)) (let $_3 (remove-atom &self (dyn 1.00000000000000000003)) (let $_4 (remove-atom &self (dyn 1.00000000000000000001)) (collapse (match &self (dyn $x) $x))))))",
    ];

    let program = std::iter::once(initializer.to_owned())
        .chain(queries.iter().copied().map(str::to_owned))
        .collect::<Vec<_>>()
        .join("\n");

    let mut vm = mork_metta::Runtime::with_space(Box::new(mork_metta::space::MorkSpace::new()));
    vm.eval_str(initializer).unwrap();
    let wam_results = mork_metta::wam::run_source(&program).unwrap();
    assert_eq!(wam_results.len(), queries.len());

    for (query, wam_out) in queries.iter().zip(wam_results) {
        let vm_out = vm.eval_str(query).unwrap().unwrap().to_sexpr_string();
        assert_eq!(wam_out, format!("[{vm_out}]"), "{query}");
    }
}

#[test]
fn mork_decimal_preserves_exact_dashu_expr_and_repr() {
    let mut wam = Wam::new();
    wam.load("(hp 1.00000000000000000001)\n(hp 1.00000000000000000002)")
        .unwrap();

    let forms = parse_forms(
        "!(match &self (hp $x) $x)\n!(match &self (hp $x) (repr $x))",
    )
    .unwrap();
    let TopForm::Runnable(match_expr) = &forms[0] else {
        panic!("expected runnable");
    };
    let TopForm::Runnable(repr_expr) = &forms[1] else {
        panic!("expected runnable");
    };

    let matched = wam.eval(match_expr).unwrap();
    assert_eq!(matched.len(), 2);
    assert!(matched.contains(&Expr::Number(Numeric::Dec(
        "1.00000000000000000001".parse().unwrap(),
    ))));
    assert!(matched.contains(&Expr::Number(Numeric::Dec(
        "1.00000000000000000002".parse().unwrap(),
    ))));

    let reprs = wam.eval(repr_expr).unwrap();
    assert_eq!(reprs.len(), 2);
    assert!(reprs.contains(&Expr::Str("1.00000000000000000001".to_string())));
    assert!(reprs.contains(&Expr::Str("1.00000000000000000002".to_string())));
}

#[test]
fn mork_recursive_num_copy_handles_matched_decimal_and_int() {
    let initializer = "\
        (= (countdown $n $x) (if (> $x 0) (if (<= $n 0) (+ $x 1) (countdown (- $n 1) $x)) 0))\n\
        (val 2.5)\n\
        (ival 5)";

    let queries = [
        "!(match &self (val $x) (countdown 1 $x))",
        "!(match &self (ival $x) (countdown 2 $x))",
        "!(countdown 3 10)",
    ];

    let program = std::iter::once(initializer.to_owned())
        .chain(queries.iter().copied().map(str::to_owned))
        .collect::<Vec<_>>()
        .join("\n");

    let mut vm = mork_metta::Runtime::with_space(Box::new(mork_metta::space::MorkSpace::new()));
    vm.eval_str(initializer).unwrap();
    let wam_results = mork_metta::wam::run_source(&program).unwrap();
    assert_eq!(wam_results.len(), queries.len());

    for (query, wam_out) in queries.iter().zip(wam_results) {
        let vm_out = vm.eval_str(query).unwrap().unwrap().to_sexpr_string();
        assert_eq!(wam_out, format!("[{vm_out}]"), "{query}");
    }
}

#[test]
fn mork_decimal_float_unification_and_equality_parity_matches_vm() {
    let initializer = "\
        (canon 1.50)\n\
        (hp 1.00000000000000000001)\n\
        (hp 1.00000000000000000002)\n\
        (pair 1.5 1.5)\n\
        (pair 1.5 2.5)\n\
        (nested (item 1.5 \"a\"))\n\
        (mixed \"1.5\")";

    let queries = [
        // Confirmed repros
        "!(collapse (let $x (+ 1 0.5) (match &self (canon $x) hit)))",
        "!(let $x (quote 1.5) (if (== $x 1.5) hit miss))",
        "!(let $x (quote 1.5) (if (== 1.5 $x) hit miss))",
        "!(let $x (quote 1.50) (if (== $x 1.5) hit miss))",
        "!(if (== (quote 1.5) (+ 1 0.5)) hit miss)",
        "!(let $eq == (if ($eq (quote 1.5) 1.5) hit miss))",
        // Nested matching, snapshot order, and variable binding
        "!(collapse (match &self (pair $x $x) $x))",
        "!(collapse (let $x (+ 1 0.5) (match &self (pair $x $x) hit)))",
        "!(collapse (let $x (+ 1 0.5) (match &self (pair $x $y) $y)))",
        "!(collapse (let $x (+ 1 0.5) (match &self (nested (item $x \"a\")) hit)))",
        "!(collapse (let $x (+ 1 0.5) (match &self (nested (item $x \"b\")) hit)))",
        "!(let ($x $x) (pair (+ 1 0.5) (quote 1.5)) (if (== $x 1.5) hit miss))",
        "!(let (pair $x $x) (pair (+ 1 0.5) (quote 1.5)) (if (== $x 1.5) hit miss))",
        "!(let $p (pair (+ 1 0.5) (quote 1.5)) (if (= $p (quote (pair 1.5 1.5))) hit miss))",
        // test and case parity (including repeated variables and if condition ==)
        "!(test (quote 1.5) 1.5)",
        "!(test (+ 1 0.5) (quote 1.5))",
        "!(test (quote (a 1.5)) (a (+ 1 0.5)))",
        "!(case (+ 1 0.5) ((1.5 hit) ($_ miss)))",
        "!(case (quote 1.5) ((1.5 hit) ($_ miss)))",
        "!(case (let $x (quote 1.5) $x) ((2.5 wrong) (1.5 hit) ($_ miss)))",
        "!(case (pair (+ 1 0.5) (quote 1.5)) (((pair $x $x) hit) ($_ miss)))",
        "!(case (quote 1.00000000000000000001) ((1.0 wrong) (1.00000000000000000001 exact) ($_ miss)))",
        "!(case (+ 0.5 0.5) ((1.00000000000000000001 wrong) (1.0 ok) ($_ miss)))",
        "!(let $x (quote 1.00000000000000000001) (if (== $x 1.0) wrong ok))",
        // Distinct high-precision decimals must not collapse via f64 approximation
        "!(collapse (let $x (+ 0.5 0.5) (match &self (hp $x) hit)))",
        "!(if (== (quote 1.00000000000000000001) (quote 1.00000000000000000002)) wrong ok)",
        "!(if (== (quote 1.00000000000000000001) 1.0) wrong ok)",
        // Integer vs decimal and string vs decimal isolation
        "!(if (== (quote 1.0) 1) wrong ok)",
        "!(if (== 1.0 1) wrong ok)",
        "!(case (quote 1.0) ((1 wrong) (1.0 ok) ($_ miss)))",
        "!(case 1 ((1.0 wrong) (1 ok) ($_ miss)))",
        "!(collapse (let $x (+ 1 0.5) (match &self (mixed $x) hit)))",
        "!(collapse (let $x \"1.5\" (match &self (mixed $x) hit)))",
    ];

    let program = std::iter::once(initializer.to_owned())
        .chain(queries.iter().copied().map(str::to_owned))
        .collect::<Vec<_>>()
        .join("\n");

    let mut vm = mork_metta::Runtime::with_space(Box::new(mork_metta::space::MorkSpace::new()));
    vm.eval_str(initializer).unwrap();
    let wam_results = mork_metta::wam::run_source(&program).unwrap();
    assert_eq!(wam_results.len(), queries.len());

    for (query, wam_out) in queries.iter().zip(wam_results) {
        let expected = match vm.eval_str(query).unwrap() {
            Some(atom) => format!("[{}]", atom.to_sexpr_string()),
            None => "[]".to_string(),
        };
        assert_eq!(wam_out, expected, "{query}");
    }

    assert_eq!(run("", "(let $x (quote 1.5) (== $x 1.5))"), vec!["True"]);
    assert_eq!(
        vm.eval_str("!(let $x (quote 1.5) (== $x 1.5))")
            .unwrap()
            .unwrap()
            .to_sexpr_string(),
        "true"
    );
    assert_eq!(
        run("", "(== (quote 1.00000000000000000001) 1.0)"),
        vec!["False"]
    );
    assert_eq!(
        vm.eval_str("!(== (quote 1.00000000000000000001) 1.0)")
            .unwrap()
            .unwrap()
            .to_sexpr_string(),
        "false"
    );
    // Negative `test` checks: VM's Opcode::Test logs `❌` and returns `true`, while WAM returns `false`.
    assert_eq!(run("", "(test (quote 1.00000000000000000001) 1.0)"), vec!["false"]);
    assert_eq!(
        run(
            "",
            "(test (quote 1.00000000000000000001) (quote 1.00000000000000000002))"
        ),
        vec!["false"]
    );
    assert_eq!(run("", "(test (quote 1.0) 1)"), vec!["false"]);
    // WAM keeps matched space decimals numeric across `case` arms.
    assert_eq!(
        run(
            initializer,
            "(case (match &self (canon $x) $x) ((2.5 wrong) (1.5 hit) ($_ miss)))"
        ),
        vec!["hit"]
    );
}
