use super::op::{CaseBranch, Opcode, QuoteVarMatch, QuoteVarSource};
use crate::atom::{Atom, expr_data};
use crate::eval::forms::query::lookup_user_clauses;
use crate::func::FnTable;
use crate::parser::{Expr, expr_to_atom};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::sync::Arc;
thread_local! {
    pub static CURRENT_FN_TABLE: RefCell<Option<*const FnTable>> = const { RefCell::new(None) };
    pub static IN_USER_ARG: Cell<bool> = const { Cell::new(false) };
}

pub fn set_current_funcs(funcs: &FnTable) {
    CURRENT_FN_TABLE.with(|cell| {
        *cell.borrow_mut() = Some(funcs as *const FnTable);
    });
}

pub fn current_funcs() -> Option<&'static FnTable> {
    CURRENT_FN_TABLE.with(|cell| cell.borrow().map(|ptr| unsafe { &*ptr }))
}

pub struct VMCompiler {
    pub locals: Vec<String>,
    pub free_vars: Vec<String>,
    pub fn_name: Option<String>,
    pub arity: usize,
}

impl VMCompiler {
    pub fn new(patterns: &[Expr], fn_name: Option<String>) -> Self {
        let mut locals = Vec::new();
        for pat in patterns {
            collect_pattern_vars(pat, &mut locals);
        }
        let arity = locals.len();
        VMCompiler {
            locals,
            free_vars: Vec::new(),
            fn_name,
            arity,
        }
    }

    pub fn compile(
        &mut self,
        expr: &Expr,
        code: &mut Vec<Opcode>,
        is_tail: bool,
    ) -> Result<(), String> {
        match expr {
            Expr::Symbol(s) => {
                if s.starts_with('$') {
                    if let Some(pos) = self.locals.iter().rposition(|x| x == s) {
                        code.push(Opcode::Load(pos as u8));
                    } else {
                        let pos = if let Some(p) = self.free_vars.iter().position(|x| x == s) {
                            p
                        } else {
                            self.free_vars.push(s.clone());
                            self.free_vars.len() - 1
                        };
                        code.push(Opcode::LoadFree(pos as u8));
                    }
                } else {
                    code.push(Opcode::Const(Atom::sym(s)));
                }
            }
            Expr::Str(s) => {
                code.push(Opcode::Const(Atom::str_val(s)));
            }
            Expr::Number(n) => {
                code.push(Opcode::Const(Atom::Num(n.clone())));
            }
            Expr::List(items) => {
                if items.is_empty() {
                    code.push(Opcode::Const(Atom::Expr(expr_data([]))));
                    return Ok(());
                }

                if let Expr::Symbol(head) = &items[0] {
                    match head.as_str() {
                        "quote" if items.len() == 2 => {
                            let in_user_arg = IN_USER_ARG.get();
                            if in_user_arg {
                                let mut vars = Vec::new();
                                let mut path = vec![1];
                                collect_quote_vars(
                                    &items[1],
                                    &mut path,
                                    &self.locals,
                                    &mut self.free_vars,
                                    &mut vars,
                                );
                                if vars.is_empty() {
                                    let atom = expr_to_atom(expr);
                                    code.push(Opcode::Const(atom));
                                } else {
                                    let template = expr_to_atom(expr);
                                    code.push(Opcode::ConstQuote { template, vars });
                                }
                            } else {
                                // strip the outer quote wrapper during compilation in normal contexts so it evaluates to the inner expression as a constant/ConstQuote
                                let mut vars = Vec::new();
                                let mut path = Vec::new();
                                collect_quote_vars(
                                    &items[1],
                                    &mut path,
                                    &self.locals,
                                    &mut self.free_vars,
                                    &mut vars,
                                );
                                if vars.is_empty() {
                                    let atom = expr_to_atom(&items[1]);
                                    code.push(Opcode::Const(atom));
                                } else {
                                    let template = expr_to_atom(&items[1]);
                                    code.push(Opcode::ConstQuote { template, vars });
                                }
                            }
                            return Ok(());
                        }
                        "empty" => {
                            code.push(Opcode::ConstEmpty);
                            return Ok(());
                        }
                        "cut" if items.len() == 1 => {
                            code.push(Opcode::Cut);
                            return Ok(());
                        }
                        "println!" if items.len() == 2 => {
                            self.compile(&items[1], code, false)?;
                            code.push(Opcode::Println);
                            return Ok(());
                        }
                        "readln!" if items.len() == 1 => {
                            code.push(Opcode::Readln);
                            return Ok(());
                        }
                        "eval" if items.len() == 2 => {
                            self.compile(&items[1], code, false)?;
                            code.push(Opcode::Eval);
                            return Ok(());
                        }
                        "call" | "reduce" if items.len() == 2 => {
                            // call and reduce are compiled by directly compiling their argument as they have the same evaluation result.
                            self.compile(&items[1], code, is_tail)?;
                            return Ok(());
                        }
                        "if" if items.len() == 3 || items.len() == 4 => {
                            self.compile(&items[1], code, false)?; // Compile condition

                            let mut then_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            let mut then_code = Vec::new();
                            then_comp.compile(&items[2], &mut then_code, is_tail)?;

                            let mut else_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            let mut else_code = Vec::new();
                            if items.len() == 4 {
                                else_comp.compile(&items[3], &mut else_code, is_tail)?;
                            }

                            // Combine free vars
                            let mut union_free_vars = self.free_vars.clone();
                            for v in &then_comp.free_vars {
                                if !union_free_vars.contains(v) {
                                    union_free_vars.push(v.clone());
                                }
                            }
                            for v in &else_comp.free_vars {
                                if !union_free_vars.contains(v) {
                                    union_free_vars.push(v.clone());
                                }
                            }
                            self.free_vars = union_free_vars.clone();

                            code.push(Opcode::If {
                                then_code: std::sync::Arc::from(then_code),
                                else_code: std::sync::Arc::from(else_code),
                                free_vars_map: std::sync::Arc::from(union_free_vars),
                            });
                            return Ok(());
                        }
                        // desugar and/or to if only when both arguments are expressions (lists) to allow logic variable unification on simple symbols
                        "and"
                            if items.len() == 3
                                && matches!(&items[1], Expr::List(_))
                                && matches!(&items[2], Expr::List(_)) =>
                        {
                            let desugared = Expr::List(std::sync::Arc::from([
                                Expr::Symbol("if".to_string()),
                                items[1].clone(),
                                items[2].clone(),
                                Expr::Symbol("False".to_string()),
                            ]));
                            self.compile(&desugared, code, is_tail)?;
                            return Ok(());
                        }
                        "or" if items.len() == 3
                            && matches!(&items[1], Expr::List(_))
                            && matches!(&items[2], Expr::List(_)) =>
                        {
                            let desugared = Expr::List(std::sync::Arc::from([
                                Expr::Symbol("if".to_string()),
                                items[1].clone(),
                                Expr::Symbol("True".to_string()),
                                items[2].clone(),
                            ]));
                            self.compile(&desugared, code, is_tail)?;
                            return Ok(());
                        }
                        "case" if items.len() == 3 => {
                            let Expr::List(clauses) = &items[2] else {
                                return Err("case clauses must be a list".into());
                            };
                            self.compile(&items[1], code, false)?;

                            let mut compiled_branches = Vec::new();
                            let mut union_free_vars = self.free_vars.clone();
                            for clause in clauses.iter() {
                                let (pattern, body) = match clause {
                                    Expr::List(clause_items) if clause_items.len() == 2 => {
                                        (&clause_items[0], &clause_items[1])
                                    }
                                    _ => return Err("case clause must be a list of 2 items".into()),
                                };

                                let mut body_comp = VMCompiler {
                                    locals: self.locals.clone(),
                                    free_vars: union_free_vars.clone(),
                                    fn_name: self.fn_name.clone(),
                                    arity: self.arity,
                                };

                                let mut pattern_vars = Vec::new();
                                collect_pattern_vars(pattern, &mut pattern_vars);
                                body_comp.locals.extend(pattern_vars.clone());

                                let mut branch_code = Vec::new();
                                body_comp.compile(body, &mut branch_code, is_tail)?;

                                for v in &body_comp.free_vars {
                                    if !union_free_vars.contains(v) {
                                        union_free_vars.push(v.clone());
                                    }
                                }

                                compiled_branches.push(CaseBranch {
                                    pattern: pattern.clone(),
                                    body_code: std::sync::Arc::from(branch_code),
                                    pattern_vars,
                                    free_vars_map: std::sync::Arc::from(body_comp.free_vars),
                                });
                            }
                            self.free_vars = union_free_vars;

                            code.push(Opcode::Case {
                                branches: compiled_branches,
                            });
                            return Ok(());
                        }
                        "match" if items.len() == 4 => {
                            self.compile(&items[1], code, false)?;

                            let mut body_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            let mut pattern_vars = Vec::new();
                            collect_pattern_vars(&items[2], &mut pattern_vars);
                            body_comp.locals.extend(pattern_vars.clone());

                            let mut body_code = Vec::new();
                            body_comp.compile(&items[3], &mut body_code, is_tail)?;

                            code.push(Opcode::Match {
                                pattern: items[2].clone(),
                                body_code: std::sync::Arc::from(body_code),
                                local_names: self.locals.clone(),
                                pattern_vars,
                                free_vars_map: std::sync::Arc::from(body_comp.free_vars),
                            });
                            return Ok(());
                        }
                        "collapse" if items.len() == 2 => {
                            self.compile(&items[1], code, false)?;
                            code.push(Opcode::Collapse);
                            return Ok(());
                        }
                        "superpose" if items.len() == 2 => {
                            if let Expr::List(elems) = &items[1] {
                                for elem in elems.iter() {
                                    self.compile(elem, code, false)?;
                                }
                                code.push(Opcode::Superpose(elems.len() as u8));
                            } else {
                                self.compile(&items[1], code, false)?;
                                code.push(Opcode::SuperposeUnpack);
                            }
                            return Ok(());
                        }
                        "let" if items.len() == 4 => {
                            // Let matches value and binds pattern variables to locals before executing body
                            self.compile(&items[2], code, false)?;
                            let mut body_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            let mut pattern_vars = Vec::new();
                            collect_pattern_vars(&items[1], &mut pattern_vars);
                            let seed_vars: Vec<String> = pattern_vars
                                .iter()
                                .filter(|v| self.locals.contains(v))
                                .cloned()
                                .collect();
                            body_comp.locals.extend(pattern_vars.clone());

                            let mut body_code = Vec::new();
                            body_comp.compile(&items[3], &mut body_code, is_tail)?;

                            for v in &body_comp.free_vars {
                                if !self.free_vars.contains(v) {
                                    self.free_vars.push(v.clone());
                                }
                            }
                            code.push(Opcode::Let {
                                pattern: items[1].clone(),
                                body_code: Arc::from(body_code),
                                pattern_vars,
                                seed_vars,
                                free_vars_map: Arc::from(body_comp.free_vars),
                            });
                            return Ok(());
                        }
                        "let*" if items.len() == 3 => {
                            // let* desugared into nested let instructions recursively
                            let bindings = match &items[1] {
                                Expr::List(b) => b,
                                _ => return Err("let*: bindings must be a list".into()),
                            };
                            self.compile_let_star(bindings, 0, &items[2], code, is_tail)?;
                            return Ok(());
                        }
                        "foldall" if items.len() == 4 => {
                            // foldall aggregates values from generator over initial value
                            self.compile(&items[2], code, false)?;
                            self.compile(&items[3], code, false)?;
                            self.compile(&items[1], code, false)?;
                            code.push(Opcode::Foldall);
                            return Ok(());
                        }
                        "forall" if items.len() == 3 => {
                            // forall checks if all values of generator satisfy condition
                            self.compile(&items[1], code, false)?;
                            self.compile(&items[2], code, false)?;
                            code.push(Opcode::Forall);
                            return Ok(());
                        }
                        "foldl-atom" if items.len() == 4 => {
                            // foldl-atom Form 1 (with accumulator function)
                            self.compile(&items[1], code, false)?;
                            self.compile(&items[2], code, false)?;
                            self.compile(&items[3], code, false)?;
                            code.push(Opcode::Foldl);
                            return Ok(());
                        }
                        "foldl-atom" if items.len() >= 5 => {
                            // foldl-atom Form 2 (with variable names and body expression)
                            self.compile(&items[1], code, false)?;
                            self.compile(&items[2], code, false)?;
                            let mut var_names = Vec::new();
                            for item in &items[3..items.len() - 1] {
                                match item {
                                    Expr::Symbol(s) => var_names.push(s.clone()),
                                    _ => return Err("foldl-atom: expected variable symbol".into()),
                                }
                            }
                            let mut body_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            body_comp.locals.extend(var_names.clone());
                            let mut body_code = Vec::new();
                            body_comp.compile(&items[items.len() - 1], &mut body_code, false)?;

                            for v in &body_comp.free_vars {
                                if !self.free_vars.contains(v) {
                                    self.free_vars.push(v.clone());
                                }
                            }
                            code.push(Opcode::FoldlLambda {
                                var_names,
                                body_code: std::sync::Arc::from(body_code),
                                free_vars_map: std::sync::Arc::from(body_comp.free_vars),
                            });
                            return Ok(());
                        }
                        "map-atom" if items.len() == 4 => {
                            // map-atom Form 2 (with variable pattern and body expression).
                            let mut pattern_vars = Vec::new();
                            collect_pattern_vars(&items[2], &mut pattern_vars);

                            self.compile(&items[1], code, false)?;
                            let mut body_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            body_comp.locals.extend(pattern_vars.clone());
                            let mut body_code = Vec::new();
                            body_comp.compile(&items[3], &mut body_code, false)?;

                            for v in &body_comp.free_vars {
                                if !self.free_vars.contains(v) {
                                    self.free_vars.push(v.clone());
                                }
                            }

                            if let Expr::Symbol(var_name) = &items[2] {
                                code.push(Opcode::MapAtomLambda {
                                    var_name: var_name.clone(),
                                    body_code: std::sync::Arc::from(body_code),
                                    free_vars_map: std::sync::Arc::from(body_comp.free_vars),
                                });
                            } else {
                                code.push(Opcode::MapAtomPatternLambda {
                                    pattern: items[2].clone(),
                                    body_code: std::sync::Arc::from(body_code),
                                    pattern_vars,
                                    free_vars_map: std::sync::Arc::from(body_comp.free_vars),
                                });
                            }
                            return Ok(());
                        }
                        "filter-atom" if items.len() == 4 => {
                            // filter-atom Form 2 (with variable pattern and condition expression).
                            let mut pattern_vars = Vec::new();
                            collect_pattern_vars(&items[2], &mut pattern_vars);

                            self.compile(&items[1], code, false)?;
                            let mut body_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            body_comp.locals.extend(pattern_vars.clone());
                            let mut body_code = Vec::new();
                            body_comp.compile(&items[3], &mut body_code, false)?;

                            for v in &body_comp.free_vars {
                                if !self.free_vars.contains(v) {
                                    self.free_vars.push(v.clone());
                                }
                            }

                            if let Expr::Symbol(var_name) = &items[2] {
                                code.push(Opcode::FilterAtomLambda {
                                    var_name: var_name.clone(),
                                    body_code: std::sync::Arc::from(body_code),
                                    free_vars_map: std::sync::Arc::from(body_comp.free_vars),
                                });
                            } else {
                                code.push(Opcode::FilterAtomPatternLambda {
                                    pattern: items[2].clone(),
                                    body_code: std::sync::Arc::from(body_code),
                                    pattern_vars,
                                    free_vars_map: std::sync::Arc::from(body_comp.free_vars),
                                });
                            }
                            return Ok(());
                        }
                        // For any other special keyword/construct (e.g. once, etc.), fallback to EvalCEK
                        "once" if items.len() == 2 => {
                            // run body, keep first result only
                            let mut body_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            let mut body_code = Vec::new();
                            body_comp.compile(&items[1], &mut body_code, false)?;
                            for v in &body_comp.free_vars {
                                if !self.free_vars.contains(v) {
                                    self.free_vars.push(v.clone());
                                }
                            }
                            code.push(Opcode::Once {
                                body_code: std::sync::Arc::from(body_code),
                                free_vars_map: std::sync::Arc::from(body_comp.free_vars),
                            });
                            return Ok(());
                        }
                        "progn" if items.len() >= 2 => {
                            // eval all, return last; compile each body separately
                            let mut bodies = Vec::new();
                            let mut fvs = self.free_vars.clone();
                            let len = items.len() - 1;
                            for (idx, item) in items[1..].iter().enumerate() {
                                let last_item = idx + 1 == len;
                                let mut bc = VMCompiler {
                                    locals: self.locals.clone(),
                                    free_vars: fvs.clone(),
                                    fn_name: self.fn_name.clone(),
                                    arity: self.arity,
                                };
                                let mut bcode = Vec::new();
                                bc.compile(
                                    item,
                                    &mut bcode,
                                    if last_item { is_tail } else { false },
                                )?;
                                for v in &bc.free_vars {
                                    if !fvs.contains(v) {
                                        fvs.push(v.clone());
                                    }
                                }
                                bodies.push(bcode);
                            }
                            self.free_vars = fvs.clone();
                            code.push(Opcode::Progn {
                                bodies: bodies.into_iter().map(std::sync::Arc::from).collect(),
                                free_vars_map: std::sync::Arc::from(fvs),
                            });
                            return Ok(());
                        }
                        "prog1" if items.len() >= 2 => {
                            // eval all, return first
                            let mut bodies = Vec::new();
                            let mut fvs = self.free_vars.clone();
                            for item in &items[1..] {
                                let mut bc = VMCompiler {
                                    locals: self.locals.clone(),
                                    free_vars: fvs.clone(),
                                    fn_name: self.fn_name.clone(),
                                    arity: self.arity,
                                };
                                let mut bcode = Vec::new();
                                bc.compile(item, &mut bcode, false)?;
                                for v in &bc.free_vars {
                                    if !fvs.contains(v) {
                                        fvs.push(v.clone());
                                    }
                                }
                                bodies.push(bcode);
                            }
                            self.free_vars = fvs.clone();
                            code.push(Opcode::Prog1 {
                                bodies: bodies.into_iter().map(std::sync::Arc::from).collect(),
                                free_vars_map: std::sync::Arc::from(fvs),
                            });
                            return Ok(());
                        }
                        "chain" if items.len() >= 4 && items.len() % 2 == 0 => {
                            // (chain e0 $v0 e1 $v1 ... body) — compile each step
                            let mut fvs = self.free_vars.clone();
                            let mut steps = Vec::new();
                            let pairs = (items.len() - 2) / 2;
                            for i in 0..pairs {
                                let expr_item = &items[1 + i * 2];
                                let var_item = &items[2 + i * 2];
                                let var_name = match var_item {
                                    Expr::Symbol(s) if s.starts_with('$') => s.clone(),
                                    _ => {
                                        return Err(format!(
                                            "chain: arg {} must be a $variable",
                                            2 + i * 2
                                        ));
                                    }
                                };
                                let mut bc = VMCompiler {
                                    locals: self.locals.clone(),
                                    free_vars: fvs.clone(),
                                    fn_name: self.fn_name.clone(),
                                    arity: self.arity,
                                };
                                let mut bcode = Vec::new();
                                bc.compile(expr_item, &mut bcode, false)?;
                                for v in &bc.free_vars {
                                    if !fvs.contains(v) {
                                        fvs.push(v.clone());
                                    }
                                }
                                steps.push((bcode, var_name));
                            }
                            let mut fc = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: fvs.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            let mut final_code = Vec::new();
                            fc.compile(items.last().unwrap(), &mut final_code, is_tail)?;
                            for v in &fc.free_vars {
                                if !fvs.contains(v) {
                                    fvs.push(v.clone());
                                }
                            }
                            self.free_vars = fvs.clone();
                            code.push(Opcode::Chain {
                                steps: steps
                                    .into_iter()
                                    .map(|(bc, v)| (std::sync::Arc::from(bc), v))
                                    .collect(),
                                final_code: std::sync::Arc::from(final_code),
                                free_vars_map: std::sync::Arc::from(fvs),
                            });
                            return Ok(());
                        }
                        "within" if items.len() == 2 => {
                            // evaluate arg, wrap all results into (within ...)
                            let mut body_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            let mut body_code = Vec::new();
                            body_comp.compile(&items[1], &mut body_code, false)?;
                            for v in &body_comp.free_vars {
                                if !self.free_vars.contains(v) {
                                    self.free_vars.push(v.clone());
                                }
                            }
                            code.push(Opcode::Within {
                                body_code: std::sync::Arc::from(body_code),
                                free_vars_map: std::sync::Arc::from(body_comp.free_vars),
                            });
                            return Ok(());
                        }
                        "with_mutex" if items.len() == 3 => {
                            // compile mutex-name arg, then run body under the named lock
                            self.compile(&items[1], code, false)?;
                            let mut body_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            let mut body_code = Vec::new();
                            body_comp.compile(&items[2], &mut body_code, is_tail)?;
                            for v in &body_comp.free_vars {
                                if !self.free_vars.contains(v) {
                                    self.free_vars.push(v.clone());
                                }
                            }
                            code.push(Opcode::WithMutex {
                                body_code: std::sync::Arc::from(body_code),
                                free_vars_map: std::sync::Arc::from(body_comp.free_vars),
                            });
                            return Ok(());
                        }
                        "transaction" if items.len() == 2 => {
                            // snapshot state, run body, rollback on empty/error
                            let mut body_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            let mut body_code = Vec::new();
                            body_comp.compile(&items[1], &mut body_code, is_tail)?;
                            for v in &body_comp.free_vars {
                                if !self.free_vars.contains(v) {
                                    self.free_vars.push(v.clone());
                                }
                            }
                            code.push(Opcode::Transaction {
                                body_code: std::sync::Arc::from(body_code),
                                free_vars_map: std::sync::Arc::from(body_comp.free_vars),
                            });
                            return Ok(());
                        }
                        "import!" if items.len() == 3 => {
                            // path is always a compile-time literal; compile space-ref arg only
                            // Performance: avoids a full CEK round-trip just to eval &self
                            if let Some(opcode) = resolve_import_opcode(&items[2], current_funcs())
                            {
                                self.compile(&items[1], code, false)?; // evaluate space-ref
                                code.push(opcode);
                                return Ok(());
                            }
                            // Dynamic path — compile both args and run dynamically
                            self.compile(&items[1], code, false)?; // evaluate space-ref
                            self.compile(&items[2], code, false)?; // evaluate path
                            code.push(Opcode::ImportDynamic);
                            return Ok(());
                        }
                        "add-atom" if items.len() == 3 => {
                            self.compile(&items[1], code, false)?;
                            code.push(Opcode::AddAtom {
                                expr: items[2].clone(),
                                local_names: self.locals.clone(),
                            });
                            return Ok(());
                        }
                        "remove-atom" if items.len() == 3 => {
                            self.compile(&items[1], code, false)?;
                            code.push(Opcode::RemAtom {
                                expr: items[2].clone(),
                                local_names: self.locals.clone(),
                            });
                            return Ok(());
                        }
                        "|->" if items.len() == 3 => {
                            let params: Vec<Expr> = match &items[1] {
                                Expr::List(lst) => lst.to_vec(),
                                other => vec![other.clone()],
                            };
                            let body = items[2].clone();
                            code.push(Opcode::Lambda {
                                params,
                                body,
                                local_names: self.locals.clone(),
                            });
                            return Ok(());
                        }
                        "unify" if items.len() == 5 => {
                            // (unify pattern value then else)
                            self.compile(&items[1], code, false)?;
                            self.compile(&items[2], code, false)?;

                            let mut pattern_vars = Vec::new();
                            collect_pattern_vars(&items[1], &mut pattern_vars);
                            collect_pattern_vars(&items[2], &mut pattern_vars);

                            let mut then_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            then_comp.locals.extend(pattern_vars.clone());
                            let mut then_code = Vec::new();
                            then_comp.compile(&items[3], &mut then_code, is_tail)?;

                            let mut else_comp = VMCompiler {
                                locals: self.locals.clone(),
                                free_vars: self.free_vars.clone(),
                                fn_name: self.fn_name.clone(),
                                arity: self.arity,
                            };
                            let mut else_code = Vec::new();
                            else_comp.compile(&items[4], &mut else_code, is_tail)?;

                            let mut union_free_vars = self.free_vars.clone();
                            for v in &then_comp.free_vars {
                                if !union_free_vars.contains(v) {
                                    union_free_vars.push(v.clone());
                                }
                            }
                            for v in &else_comp.free_vars {
                                if !union_free_vars.contains(v) {
                                    union_free_vars.push(v.clone());
                                }
                            }
                            self.free_vars = union_free_vars.clone();

                            code.push(Opcode::Unify {
                                pattern_a: items[1].clone(),
                                pattern_b: items[2].clone(),
                                then_code: std::sync::Arc::from(then_code),
                                else_code: std::sync::Arc::from(else_code),
                                pattern_vars,
                                local_names: self.locals.clone(),
                                free_vars_map: std::sync::Arc::from(union_free_vars),
                            });
                            return Ok(());
                        }
                        "py-call" if items.len() == 2 => {
                            // Compile py-call expression directly — avoids CEK round-trip.
                            // The Python expression tree is not evaluated as MeTTa args;
                            // `expr_to_py` resolves $var references at runtime from the env.
                            code.push(Opcode::PyCall {
                                expr: items[1].clone(),
                            });
                            return Ok(());
                        }
                        "py-eval" if items.len() == 2 => {
                            code.push(Opcode::PyEval {
                                expr: items[1].clone(),
                            });
                            return Ok(());
                        }
                        "test" if items.len() == 3 => {
                            // compile expression and expected value, then use Test opcode
                            // which collects ALL non-deterministic results (like PeTTa's findall).
                            self.compile(&items[1], code, false)?;
                            self.compile(&items[2], code, false)?;
                            code.push(Opcode::Test);
                            return Ok(());
                        }
                        "translatePredicate" if items.len() == 2 => {
                            let mut goal_vars = Vec::new();
                            collect_pattern_vars(&items[1], &mut goal_vars);
                            for v in &goal_vars {
                                if !self.locals.contains(v) && !self.free_vars.contains(v) {
                                    self.free_vars.push(v.clone());
                                }
                            }
                            let (head, nargs) = match &items[1] {
                                Expr::List(g) if !g.is_empty() => {
                                    for arg in &g[1..] {
                                        self.compile(arg, code, false)?;
                                    }
                                    (g[0].clone(), (g.len() - 1) as u8)
                                }
                                other => (other.clone(), 0),
                            };
                            code.push(Opcode::TranslatePredicate {
                                head,
                                nargs,
                                free_vars_map: Arc::from(self.free_vars.clone()),
                            });
                            return Ok(());
                        }
                        _ => {}
                    }
                }
                if let (Expr::Symbol(head), Some(funcs)) = (&items[0], current_funcs()) {
                    if let Some(expanded) = try_expand_translator_rule(head, &items[1..], funcs) {
                        return self.compile(&expanded, code, is_tail);
                    }
                }
                // General application
                let arity = items.len() - 1;
                let fname_opt = if let Expr::Symbol(ref fname) = items[0] {
                    Some(fname.clone())
                } else {
                    None
                };

                let is_user_fn = if let Some(ref fname) = fname_opt {
                    if let Some(funcs) = current_funcs() {
                        lookup_user_clauses(fname, arity as u8, funcs).is_some()
                    } else {
                        false
                    }
                } else {
                    false
                };

                let lazy_mask = if let Some(ref fname) = fname_opt {
                    if let Some(funcs) = current_funcs() {
                        funcs.get_lazy_mask(fname, arity as u8)
                    } else {
                        Vec::new()
                    }
                } else {
                    Vec::new()
                };

                if is_tail {
                    if let Some(ref fname) = self.fn_name {
                        if let Some(ref hname) = fname_opt {
                            if hname == fname && arity == self.arity {
                                for i in 1..items.len() {
                                    let is_lazy = lazy_mask.get(i - 1).copied().unwrap_or(false);
                                    if is_lazy {
                                        // compile lazy argument as a zero-argument closure
                                        code.push(Opcode::Lambda {
                                            params: Vec::new(),
                                            body: items[i].clone(),
                                            local_names: self.locals.clone(),
                                        });
                                    } else {
                                        let prev_user_arg = IN_USER_ARG.get();
                                        IN_USER_ARG.set(is_user_fn);
                                        self.compile(&items[i], code, false)?;
                                        IN_USER_ARG.set(prev_user_arg);
                                    }
                                }
                                for i in (1..items.len()).rev() {
                                    code.push(Opcode::Store((i - 1) as u8));
                                }
                                code.push(Opcode::TailCallSelf);
                                return Ok(());
                            }
                        }
                    }
                }
                for i in 1..items.len() {
                    let is_lazy = lazy_mask.get(i - 1).copied().unwrap_or(false);
                    if is_lazy {
                        // compile lazy argument as a zero-argument closure
                        code.push(Opcode::Lambda {
                            params: Vec::new(),
                            body: items[i].clone(),
                            local_names: self.locals.clone(),
                        });
                    } else {
                        let prev_user_arg = IN_USER_ARG.get();
                        IN_USER_ARG.set(is_user_fn);
                        self.compile(&items[i], code, false)?;
                        IN_USER_ARG.set(prev_user_arg);
                    }
                }
                self.compile(&items[0], code, false)?;
                code.push(Opcode::Call(arity as u8));
            }
        }
        Ok(())
    }

    fn compile_let_star(
        &mut self,
        bindings: &[Expr],
        bind_idx: usize,
        body: &Expr,
        code: &mut Vec<Opcode>,
        is_tail: bool,
    ) -> Result<(), String> {
        if bind_idx >= bindings.len() {
            self.compile(body, code, is_tail)?;
            return Ok(());
        }
        let (pattern, value_expr) = match &bindings[bind_idx] {
            Expr::List(pair) if pair.len() == 2 => (&pair[0], &pair[1]),
            _ => return Err("let*: each binding must be a list of 2 items".into()),
        };
        self.compile(value_expr, code, false)?;
        let mut body_comp = VMCompiler {
            locals: self.locals.clone(),
            free_vars: self.free_vars.clone(),
            fn_name: self.fn_name.clone(),
            arity: self.arity,
        };
        let mut pattern_vars = Vec::new();
        collect_pattern_vars(pattern, &mut pattern_vars);
        let seed_vars: Vec<String> = pattern_vars
            .iter()
            .filter(|v| self.locals.contains(v))
            .cloned()
            .collect();
        body_comp.locals.extend(pattern_vars.clone());

        let mut body_code = Vec::new();
        body_comp.compile_let_star(bindings, bind_idx + 1, body, &mut body_code, is_tail)?;

        for v in &body_comp.free_vars {
            if !self.free_vars.contains(v) {
                self.free_vars.push(v.clone());
            }
        }
        code.push(Opcode::Let {
            pattern: pattern.clone(),
            body_code: Arc::from(body_code),
            pattern_vars,
            seed_vars,
            free_vars_map: Arc::from(body_comp.free_vars),
        });
        Ok(())
    }
}

fn collect_pattern_vars(expr: &Expr, set: &mut Vec<String>) {
    match expr {
        Expr::Symbol(s) if s.starts_with('$') => {
            if !set.contains(s) {
                set.push(s.clone());
            }
        }
        Expr::List(items) => {
            for item in items.iter() {
                collect_pattern_vars(item, set);
            }
        }
        _ => {}
    }
}

fn collect_quote_vars(
    expr: &Expr,
    path: &mut Vec<usize>,
    locals: &[String],
    free_vars: &mut Vec<String>,
    vars: &mut Vec<QuoteVarMatch>,
) {
    match expr {
        Expr::Symbol(s) if s.starts_with('$') => {
            let source = if let Some(pos) = locals.iter().rposition(|x| x == s) {
                QuoteVarSource::Local(pos as u8)
            } else {
                let pos = if let Some(p) = free_vars.iter().position(|x| x == s) {
                    p
                } else {
                    free_vars.push(s.clone());
                    free_vars.len() - 1
                };
                QuoteVarSource::Free(pos as u8)
            };
            vars.push(QuoteVarMatch {
                path: path.clone(),
                source,
            });
        }
        Expr::List(items) => {
            for (i, item) in items.iter().enumerate() {
                path.push(i);
                collect_quote_vars(item, path, locals, free_vars, vars);
                path.pop();
            }
        }
        _ => {}
    }
}
fn match_expr_pattern(pattern: &Expr, arg: &Expr, subst: &mut HashMap<String, Expr>) -> bool {
    match (pattern, arg) {
        (Expr::Symbol(s), _) if s.starts_with('$') => {
            if let Some(existing) = subst.get(s) {
                existing == arg
            } else {
                subst.insert(s.clone(), arg.clone());
                true
            }
        }
        (Expr::Symbol(s1), Expr::Symbol(s2)) => s1 == s2,
        (Expr::Str(s1), Expr::Str(s2)) => s1 == s2,
        (Expr::Number(n1), Expr::Number(n2)) => n1 == n2,
        (Expr::List(p_items), Expr::List(a_items)) => {
            p_items.len() == a_items.len()
                && p_items
                    .iter()
                    .zip(a_items.iter())
                    .all(|(p, a)| match_expr_pattern(p, a, subst))
        }
        _ => false,
    }
}
fn subst_expr_template(template: &Expr, subst: &HashMap<String, Expr>) -> Expr {
    match template {
        Expr::Symbol(s) if s.starts_with('$') => {
            subst.get(s).cloned().unwrap_or_else(|| template.clone())
        }
        Expr::List(items) => Expr::List(
            items
                .iter()
                .map(|item| subst_expr_template(item, subst))
                .collect(),
        ),
        _ => template.clone(),
    }
}

fn unquote_template(body: &Expr) -> &Expr {
    match body {
        Expr::List(q) if q.len() == 2 && matches!(&q[0], Expr::Symbol(s) if s == "quote") => &q[1],
        _ => body,
    }
}

fn try_expand_translator_rule(head: &str, args: &[Expr], funcs: &FnTable) -> Option<Expr> {
    if !funcs.translator_rules.read().ok()?.contains(head) {
        return None;
    }
    let arity = u8::try_from(args.len()).ok()?;
    let clauses = lookup_user_clauses(head, arity, funcs)?;

    clauses.iter().find_map(|(patterns, body)| {
        let mut subst = HashMap::new();
        let matched = patterns
            .iter()
            .zip(args)
            .all(|(p, a)| match_expr_pattern(p, a, &mut subst));
        if matched {
            Some(subst_expr_template(unquote_template(body), &subst))
        } else {
            None
        }
    })
}

fn resolve_path_opcode(path: &str, is_library: bool, funcs: Option<&FnTable>) -> Opcode {
    if path.ends_with(".py") {
        Opcode::PythonImport {
            path: path.to_string(),
        }
    } else if path.ends_with(".pl") {
        Opcode::PrologImport {
            path: path.to_string(),
        }
    } else if is_library {
        let import_dir = funcs
            .map(|f| f.import_dir.lock().unwrap().clone())
            .unwrap_or_default();
        super::run::probe_library_import(path, &import_dir)
    } else {
        Opcode::ImportFile {
            path: path.to_string(),
        }
    }
}

fn resolve_import_opcode(spec: &Expr, funcs: Option<&FnTable>) -> Option<Opcode> {
    match spec {
        Expr::List(lib) if lib.len() == 2 => match (&lib[0], &lib[1]) {
            (Expr::Symbol(head), Expr::Symbol(p) | Expr::Str(p)) if head == "library" => {
                Some(resolve_path_opcode(p, true, funcs))
            }
            _ => None,
        },
        Expr::Symbol(p) | Expr::Str(p) => Some(resolve_path_opcode(p, false, funcs)),
        _ => None,
    }
}
