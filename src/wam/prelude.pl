:- use_module(library(charsio)).
:- use_module(library(between)).
:- use_module(library(iso_ext)).
% MeTTa prelude: Prolog helpers loaded once by Wam::new.

num_val_(X, N) :- number(X), !, N = X.
num_val_(X, N) :-
    nonvar(X), X = '$dec'(A), atom(A),
    atom_chars(A, Cs),
    dec_float_chars_(Cs, Cs1),
    catch(number_chars(N, Cs1), _, fail).

dec_float_chars_(Cs, Cs) :- member('.', Cs), !.
dec_float_chars_(Cs, Cs1) :-
    (   append(Mantissa, [E|Exp], Cs), ( E == e ; E == 'E' )
    ->  append(Mantissa, ".0", M1), append(M1, [E|Exp], Cs1)
    ;   append(Cs, ".0", Cs1)
    ).

metta_eq_(X, Y) :- var(X), !, X == Y.
metta_eq_(_, Y) :- var(Y), !, fail.
metta_eq_(X, Y) :- X == Y, !.
metta_eq_('$dec'(A), Y) :- atom(A), float(Y), !, dec_float_match_(A, Y).
metta_eq_(X, '$dec'(B)) :- float(X), atom(B), !, dec_float_match_(B, X).
metta_eq_('$dec'(A), '$dec'(B)) :- atom(A), atom(B), !, dec_atoms_match_(A, B).
metta_eq_([X|Xs], [Y|Ys]) :- !, metta_eq_(X, Y), metta_eq_(Xs, Ys).
metta_eq_(X, Y) :-
    compound(X), compound(Y),
    functor(X, F, N), functor(Y, F, N),
    X =.. [_|Xs], Y =.. [_|Ys],
    metta_eq_list_(Xs, Ys).

metta_eq_list_([], []).
metta_eq_list_([X|Xs], [Y|Ys]) :- metta_eq_(X, Y), metta_eq_list_(Xs, Ys).

metta_unify_(X, Y) :- ( var(X) ; var(Y) ), !, X = Y.
metta_unify_(X, Y) :- X == Y, !.
metta_unify_('$dec'(A), Y) :- atom(A), float(Y), !, dec_float_match_(A, Y).
metta_unify_(X, '$dec'(B)) :- float(X), atom(B), !, dec_float_match_(B, X).
metta_unify_('$dec'(A), '$dec'(B)) :- atom(A), atom(B), !, dec_atoms_match_(A, B).
metta_unify_([X|Xs], [Y|Ys]) :- !, metta_unify_(X, Y), metta_unify_(Xs, Ys).
metta_unify_(X, Y) :-
    compound(X), compound(Y),
    functor(X, F, N), functor(Y, F, N),
    X =.. [_|Xs], Y =.. [_|Ys],
    metta_unify_list_(Xs, Ys).

metta_unify_list_([], []).
metta_unify_list_([X|Xs], [Y|Ys]) :- metta_unify_(X, Y), metta_unify_list_(Xs, Ys).

dec_float_match_(Dec, F) :-
    atom_chars(Dec, DCs),
    number_chars(F, FCs),
    dec_key_(DCs, Key),
    dec_key_(FCs, Key).

dec_atoms_match_(A, A) :- !.
dec_atoms_match_(A, B) :-
    atom_chars(A, ACs),
    atom_chars(B, BCs),
    dec_key_(ACs, Key),
    dec_key_(BCs, Key).

dec_key_(Cs, Key) :-
    dec_sign_(Cs, Sign, Cs1),
    dec_split_exp_(Cs1, MantCs, Exp),
    dec_split_dot_(MantCs, IntCs, FracCs),
    dec_all_digits_(IntCs),
    dec_all_digits_(FracCs),
    ( IntCs \== [] ; FracCs \== [] ), !,
    append(IntCs, FracCs, AllDigits),
    dec_strip_leading_zero_(AllDigits, NoLead),
    (   NoLead == []
    ->  Key = zero
    ;   length(FracCs, FracLen),
        dec_strip_trailing_zero_(NoLead, SigDigits, TZ),
        Scale is Exp - FracLen + TZ,
        Key = dec(Sign, SigDigits, Scale)
    ).

dec_sign_(['-'|Cs], '-', Cs) :- !.
dec_sign_(['+'|Cs], '+', Cs) :- !.
dec_sign_(Cs, '+', Cs).

dec_split_exp_(Cs, MantCs, Exp) :-
    append(MantCs, [E|ExpCs0], Cs),
    ( E == e ; E == 'E' ), !,
    ( ExpCs0 = ['+'|ExpCs] -> true ; ExpCs = ExpCs0 ),
    dec_exp_digits_(ExpCs),
    catch(number_chars(Exp, ExpCs), _, fail),
    integer(Exp).
dec_split_exp_(Cs, Cs, 0).

dec_exp_digits_(['-'|Ds]) :- !, Ds \== [], dec_all_digits_(Ds).
dec_exp_digits_(Ds) :- Ds \== [], dec_all_digits_(Ds).

dec_split_dot_(Cs, IntCs, FracCs) :-
    append(IntCs, ['.'|FracCs], Cs), !.
dec_split_dot_(Cs, Cs, []).

dec_all_digits_([]).
dec_all_digits_([D|Ds]) :- '0' @=< D, D @=< '9', dec_all_digits_(Ds).

dec_strip_leading_zero_(['0'|Ds], R) :- !, dec_strip_leading_zero_(Ds, R).
dec_strip_leading_zero_(Ds, Ds).

dec_strip_trailing_zero_(Ds, Sig, TZ) :-
    dec_rev_(Ds, [], RDs),
    dec_count_leading_zero_(RDs, ROut, 0, TZ),
    dec_rev_(ROut, [], Sig).

dec_count_leading_zero_(['0'|Ds], R, N0, N) :- !,
    N1 is N0 + 1,
    dec_count_leading_zero_(Ds, R, N1, N).
dec_count_leading_zero_(Ds, Ds, N, N).

dec_rev_([], Acc, Acc).
dec_rev_([X|Xs], Acc, R) :- dec_rev_(Xs, [X|Acc], R).

min_atom_p([X|Xs], M) :- foldl(min_atom_step_, Xs, X, M).
max_atom_p([X|Xs], M) :- foldl(max_atom_step_, Xs, X, M).
min_atom_step_(X, A, M) :-
    (   num_val_(X, XN), num_val_(A, AN)
    ->  ( XN < AN -> M = X ; M = A )
    ;   ( X < A -> M = X ; M = A )
    ).
max_atom_step_(X, A, M) :-
    (   num_val_(X, XN), num_val_(A, AN)
    ->  ( XN > AN -> M = X ; M = A )
    ;   ( X > A -> M = X ; M = A )
    ).

% ---- Runtime evaluator: expressions built at run time (higher-order calls, lambdas). ----
% eval_p(+Expr, -Out): evaluate a MeTTa expression held as data.
eval_p(E, O) :- var(E), !, O = E.
eval_p([F|As], O) :- var(F), !, eval_args_(As, Vs), apply_p([F|Vs], O).
eval_p([F|As], O) :- atom(F), rt_special_(F), !, rt_(F, As, O).
eval_p([F|As], O) :- !, eval_args_([F|As], Vs), apply_p(Vs, O).
eval_p(E, E).

eval_args_(As, Vs) :- maplist(eval_p, As, Vs).

% apply_p(+[Head|EvaluatedArgs], -Out): call Head on already evaluated arguments.
apply_p([F|As], O) :- var(F), !, O = [F|As].
apply_p([['|->',Ps,B]|As], O) :- !,
    copy_term(['|->',Ps,B], ['|->',Ps1,B1]),
    (   Ps1 = As -> eval_p(B1, O)
    ;   length(Ps1, NP), length(As, NA), NA < NP -> O = [partial,['|->',Ps,B],As]
    ;   O = [['|->',Ps,B]|As] ).
apply_p([[partial,F,Bs]|As], O) :- !, append(Bs, As, All), apply_p([F|All], O).
apply_p([[H|Bs]|As], O) :- atom(H), H \== partial, H \== '|->', ( rt_value_(H) ; current_predicate(H/_) ), !, append(Bs, As, All), apply_p([H|All], O).
apply_p([F|As], O) :- atom(F), rt_value_(F), !, rt_(F, As, O).
apply_p([F|As], O) :-
    atom(F),
    length(As, N), N1 is N + 1,
    current_predicate(F/N1), !,
    append(As, [O], Args), G =.. [F|Args], call(G).
apply_p([F|As], [partial,F,As]) :-
    atom(F), length(As, N), N1 is N + 1,
    current_predicate(F/M), M > N1, !.
apply_p(L, L).

rt_special_(quote). rt_special_(if). rt_special_(let). rt_special_(chain).
rt_special_(superpose). rt_special_(collapse). rt_special_(empty). rt_special_('|->').

rt_value_('+'). rt_value_('-'). rt_value_('*'). rt_value_('/'). rt_value_('%').
rt_value_('<'). rt_value_('>'). rt_value_('<='). rt_value_('>='). rt_value_('==').
rt_value_(and). rt_value_(or). rt_value_(not). rt_value_(min). rt_value_(max).

rt_(quote, [X], X).
rt_(empty, _, _) :- fail.
rt_('|->', [Ps,B], ['|->',Ps,B]).
rt_(if, [C,T,E], O) :- eval_p(C, V), ( V == 'True' -> eval_p(T, O) ; eval_p(E, O) ).
rt_(if, [C,T], O) :- eval_p(C, V), V == 'True', eval_p(T, O).
rt_(let, [P,V,B], O) :- eval_p(V, X), metta_unify_(P, X), eval_p(B, O).
rt_(chain, [V,P,B], O) :- eval_p(V, X), metta_unify_(P, X), eval_p(B, O).
rt_(superpose, [L], O) :- eval_p(L, Vs), member(X, Vs), eval_p(X, O).
rt_(collapse, [E], O) :- findall(X, eval_p(E, X), O).
rt_('+', [A,B], O) :- num_val_(A, A1), num_val_(B, B1), O is A1 + B1.
rt_('-', [A,B], O) :- num_val_(A, A1), num_val_(B, B1), O is A1 - B1.
rt_('*', [A,B], O) :- num_val_(A, A1), num_val_(B, B1), O is A1 * B1.
rt_('/', [A,B], O) :- num_val_(A, A1), num_val_(B, B1), O is A1 / B1.
rt_('%', [A,B], O) :- num_val_(A, A1), num_val_(B, B1), O is A1 mod B1.
rt_(min, [A,B], O) :- num_val_(A, A1), num_val_(B, B1), O is min(A1, B1).
rt_(max, [A,B], O) :- num_val_(A, A1), num_val_(B, B1), O is max(A1, B1).
rt_('<', [A,B], O) :- num_val_(A, A1), num_val_(B, B1), rt_bool_(A1 < B1, O).
rt_('>', [A,B], O) :- num_val_(A, A1), num_val_(B, B1), rt_bool_(A1 > B1, O).
rt_('<=', [A,B], O) :- num_val_(A, A1), num_val_(B, B1), rt_bool_(A1 =< B1, O).
rt_('>=', [A,B], O) :- num_val_(A, A1), num_val_(B, B1), rt_bool_(A1 >= B1, O).
rt_('==', [A,B], O) :- ( metta_eq_(A, B) -> O = 'True' ; O = 'False' ).
rt_(and, [A,B], O) :- ( A == 'True', B == 'True' -> O = 'True' ; O = 'False' ).
rt_(or, [A,B], O) :- ( ( A == 'True' ; B == 'True' ) -> O = 'True' ; O = 'False' ).
rt_(not, [A], O) :- ( A == 'True' -> O = 'False' ; O = 'True' ).
rt_bool_(G, O) :- ( call(G) -> O = 'True' ; O = 'False' ).

% repr_p(+Value, -Str): MeTTa text of a value as a string term.
repr_p(V, '$str'(A)) :- repr_cs_(V, Cs), atom_chars(A, Cs).
repr_cs_(V, "$_") :- var(V), !.
repr_cs_(V, Cs) :- number(V), !, number_chars(V, Cs).
repr_cs_('$dec'(A), Cs) :- !, atom_chars(A, Cs).
repr_cs_('$str'(A), Cs) :- !, atom_chars(A, Inner), append(["\"", Inner, "\""], Cs).
repr_cs_([], "()") :- !.
repr_cs_(A, Cs) :- atom(A), !, atom_chars(A, Cs).
repr_cs_(L, Cs) :- L = [_|_], !, repr_items_(L, Parts), append(Parts, Body), append(["(", Body, ")"], Cs).
repr_cs_(_, "?").
repr_items_([], []).
repr_items_([X], [Cs]) :- !, repr_cs_(X, Cs).
repr_items_([X|Xs], [Cs, " "|Rest]) :- repr_cs_(X, Cs), repr_items_(Xs, Rest).

% map_atom_p(+List, +F, -Out) / maplist_p(+F, +List, -Out)
map_atom_p(L, F, O) :- maplist(call_f_(F), L, O).
maplist_p(F, L, O) :- maplist(call_f_(F), L, O).
call_f_(F, X, O) :- F = [H|_], atom(H), H \== partial, H \== '|->', !,
    append(F, [X], L), apply_p(L, O).
call_f_(F, X, O) :- apply_p([F, X], O).



