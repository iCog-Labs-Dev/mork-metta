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

