# Hyperon 0.2.10 Evaluation Order

Source: `/home/hi-z-k/.claude/jobs/b0efe1ef/tmp/hyperon-src` (`v0.2.10`).

## 1. `case` and `let` Scrutinee/Value Evaluation
- **`case`** (`lib/src/metta/runner/stdlib/stdlib.metta:1225-1233`): evaluates scrutinee `$atom` **all alternatives first** into `$c` via `(collapse-bind (metta $atom %Undefined% $space))` (`1228`), because `collapse_bind_ret` (`lib/src/metta/interpreter.rs:780-791`) returns `None` until `Rc::into_inner(stack)` succeeds (all branches finished). Then `superpose-bind` (`interpreter.rs:893-918`) pushes all collected `(atom, bindings)` pairs onto `plan`, which runs LIFO (`plan.pop()` at `interpreter.rs:224,270`).
- **`let`** (`stdlib.metta:542-544`): `(: let (-> Atom %Undefined% Atom %Undefined%))` expands to `(unify $atom $pattern $template Empty)`. `interpret_args` (`interpreter.rs:1387`) evaluates arg 2 (`$atom`) via `(metta args_head %Undefined% space)`. Inside `metta_impl` (`interpreter.rs:1016-1020`), **every** `Expression` reduction wraps `interpret_expression` in `collapse-bind`, collecting that step's alternatives into a `Vec` before `check_alternatives` (`interpreter.rs:1079-1108`) pushes them onto `plan` and runs `unify`/`$template` per alternative (LIFO, without synchronizing across sibling `let` bodies).

## 2. Dropping `(empty)` / `Empty`
- `(= (empty) Empty)` (`stdlib.metta:622`), where `EMPTY_SYMBOL` is `Empty` (`lib/src/metta/mod.rs:33`).
- `collapse_bind_ret` (`interpreter.rs:769-778`) checks `if nested != EMPTY_SYMBOL`: `Empty` is skipped rather than pushed into the collapsed tuple.
- When `collapse-bind` in `metta_impl` (`1016`) returns `()` (all branches were `Empty`), `check_alternatives` (`1087-1108`) yields an empty iterator, so `call_native_symbol` (`935-937`) returns `vec![]` and drops the branch from `plan`.
- Mid-expression guards also short-circuit `Empty`: `return_on_error` (`interpreter.rs:1406-1407`), `metta_call_return` (`1458-1459`), and zero-result grounded ops (`eval_impl` `527-536`).
- In `case` (`stdlib.metta:1229-1231`), if `$c == ()`, it switches explicitly on `(switch-minimal Empty $cases)`.

## 3. `add-atom` / `remove-atom` Visibility
- `AddAtomOp` (`lib/src/metta/runner/stdlib/space.rs:173`) and `RemoveAtomOp` (`space.rs:200`) mutate `&space.borrow_mut()` **immediately** during grounded execution (`eval_impl`, `interpreter.rs:512`).
- `MatchOp` (`core.rs:163`) and `query` (`interpreter.rs:614`) snapshot `space.borrow().query(...)` into an eagerly collected binding set **when that `match` / call executes**.
- Later `InterpretedAtom` items popped LIFO from `plan` see prior mutations immediately, **except** inside `case` / `metta_impl` `collapse-bind` barriers, whose scrutinee/call snapshot already ran to completion before arm/caller continuations start.

## 4. `examples/matespace_small.metta`: Golden `15` vs WAM `56`
- `tests/golden/matespace_small.expected` has `[true]` only because `scripts/gen-golden.py:139-143` emits `[true]` from the `test` literal `15` (`matespace_small.metta:28`); `tests/golden/DISAGREE.md:99` records that Hyperon `0.2.10` actually outputs `[(test (length ()) 15)]` (`once` is absent from `stdlib.metta`, so `mate` fails to unify `(once $t)` with `$t`, yielding `0` results with `31` `num` atoms).
- Even with `once` defined in Hyperon `0.2.10`, Hyperon yields `690` (`15` branches × `46` `num` atoms), not `15`: `metta_impl`'s `collapse-bind` (`1016`) completes all `expand` arms (`2` -> `7` atoms -> `expandK 1` runs twice -> `15` then `31` atoms -> `mate` adds `15` `C` atoms) before `match` reads `&self`.
- Our depth-first WAM lacks `collapse-bind` barriers around `case`/`let`/`expandK` bodies: `K=2`'s `MZ` branch adds `MMZ, WMZ` (`5` atoms) and immediately enters `K=1` (`7 -> 11` atoms) and `mate` (`8, 9, 10`, then `13`, `16` atoms on backtracking), then `K=2`'s `WZ` branch hits `(empty)` because `MWZ, WWZ` already exist. Result count = `8 + 9 + 10 + 13 + 16 = 56` (`16` atoms).

## 5. Pseudocode of Hyperon's Order
```text
interpret(space, expr):
  plan = [eval(expr)]                  // LIFO stack: pop()/push()
  while plan not empty:
    top = plan.pop()
    for next in step(top, space):      // grounded ops mutate space immediately
      if metta_call: wrap interpret_expression in collapse_bind
        // collapse_bind runs all sub-branches in plan, drops Empty,
        // returns Vec<(atom, bindings)> to check_alternatives -> plan.push
      if top is (collapse-bind ...): accumulate != Empty until Rc == 1
      if finished & top-level: push to finished
```

STATUS: DONE | FILES CHANGED: docs/hyperon-eval-order.md | COMMANDS RUN: grep/read over hyperon-src, .venv-hyperon trace, target/release/mork-metta --wam /tmp/ms3.metta | TESTS: none (research only) | BLOCKERS: none | NEXT ACTION: Decide evaluation-order semantics in issue #37 based on actual Hyperon collapse-bind/LIFO behavior vs golden expectation.
