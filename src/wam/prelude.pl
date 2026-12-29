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
rt_special_('Predicate').
rt_special_(translatePredicate).

rt_value_('+'). rt_value_('-'). rt_value_('*'). rt_value_('/'). rt_value_('%').
rt_value_('<'). rt_value_('>'). rt_value_('<='). rt_value_('>='). rt_value_('==').
rt_value_(and). rt_value_(or). rt_value_(not). rt_value_(min). rt_value_(max).
rt_value_(callPredicate). rt_value_(succeedsPredicate).
rt_value_(assertzPredicate). rt_value_(retractPredicate).
rt_value_(import_prolog_function).
rt_value_('add-translator-rule!').

rt_('Predicate', [X], ['Predicate', X]).
rt_(callPredicate, [P], O) :- call_predicate_p(P, O).
rt_(succeedsPredicate, [P], O) :- succeeds_predicate_p(P, O).
rt_(assertzPredicate, [P], O) :- assertz_predicate_p(P, O).
rt_(retractPredicate, [P], O) :- retract_predicate_p(P, O).
rt_(translatePredicate, [P], O) :- translate_predicate_p(P, O).
rt_(import_prolog_function, [P], O) :- import_prolog_function_p(P, O).
rt_('add-translator-rule!', [P], O) :- add_translator_rule_p(P, O).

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



% Spaces use the host store. '$bind'(Name, Value) holds bind! tokens.
:- dynamic('$bind'/2).
:- dynamic('$nspaces'/1).
:- dynamic('$imported_prolog'/1).

space_resolve_(X, V) :- ( atom(X), '$bind'(X, V0) -> V = V0 ; V = X ).
space_reference_(S) :- atom(S), sub_atom(S, 0, 1, _, '&').
space_require_reference_(S) :- space_reference_(S), !.
space_require_reference_(S) :-
    repr_cs_(S, Value), append("expected space reference, got ", Value, Chars),
    atom_chars(Message, Chars), throw('$space_error'(Message)).
space_put_(S, A) :- space_require_reference_(S), '$sp_hadd'(S, A).
space_add_(S0, A, []) :- space_resolve_(S0, S), space_put_(S, A), rule_add_(S, A).
space_remove_(S0, A, []) :-
    space_resolve_(S0, S), space_require_reference_(S),
    '$sp_hadd'(S, '$host_remove'(A)), rule_remove_(S, A).
space_match_(S0, P) :-
    space_resolve_(S0, S), space_reference_(S), '$sp_hmatch'(S, P, Atoms), member(A, Atoms), metta_unify_(P, A).
% Compute all conjunction results before the template can change any space.
space_match_all_(S, Patterns) :-
    findall(Patterns, space_match_each_(S, Patterns), Matches), member(Patterns, Matches).
space_match_each_(_, []).
space_match_each_(S, [P|Ps]) :- space_match_(S, P), space_match_each_(S, Ps).
space_atoms_(S0, A) :-
    space_resolve_(S0, S), space_require_reference_(S),
    '$sp_hmatch'(S, _, Atoms), member(A, Atoms).
new_space_(S) :-
    ( retract('$nspaces'(N0)) -> true ; N0 = 0 ),
    N is N0 + 1, assertz('$nspaces'(N)),
    number_chars(N, Cs), atom_chars(A, Cs), atom_concat('&space', A, S).
bind_(N, V0, []) :-
    ( V0 = ['new-state', X] -> V = ['State', X] ; V = V0 ),
    retractall('$bind'(N, _)), assertz('$bind'(N, V)).
get_state_p(S0, V) :- space_resolve_(S0, ['State', V]).
change_state_p(S0, New, O) :-
    O = ['State', New],
    ( atom(S0), '$bind'(S0, _) -> retractall('$bind'(S0, _)), assertz('$bind'(S0, O)) ; true ).

msort_p(L, O) :- msort_ins_(L, [], O).
msort_ins_([], Acc, Acc).
msort_ins_([X|Xs], Acc, O) :- msort_put_(Acc, X, Acc1), msort_ins_(Xs, Acc1, O).
msort_put_([], X, [X]).
msort_put_([Y|Ys], X, O) :-
    msort_cmp_(Ord, X, Y),
    ( Ord == (<) -> O = [X,Y|Ys] ; O = [Y|Zs], msort_put_(Ys, X, Zs) ).
% Expressions sort before atoms, shorter before longer, then item by item.
msort_cmp_(O, A, B) :- msort_list_(A), msort_list_(B), !,
    length(A, LA), length(B, LB),
    ( LA < LB -> O = (<) ; LA > LB -> O = (>) ; msort_items_(A, B, O) ).
msort_cmp_(<, A, _) :- msort_list_(A), !.
msort_cmp_(>, _, B) :- msort_list_(B), !.
msort_cmp_(O, A, B) :- compare(O, A, B).
msort_list_(L) :- nonvar(L), ( L = [] ; L = [_|_] ).
msort_items_([], [], =).
msort_items_([X|Xs], [Y|Ys], O) :-
    msort_cmp_(O0, X, Y),
    ( O0 == (=) -> msort_items_(Xs, Ys, O) ; O = O0 ).
foldall_(_, [], A, A).
foldall_(F, [X|Xs], A, O) :- apply_p([F,A,X], A1), foldall_(F, Xs, A1, O).
forall_(_, [], 'True').
forall_(P, [X|Xs], O) :- apply_p([P,X], R), ( R == 'True' -> forall_(P, Xs, O) ; O = 'False' ).
cons_atom_p(H, T, [H|T]).
car_atom_p([H|_], H).
cdr_atom_p([_|T], T).
index_atom_p(L, I, X) :- nth0(I, L, X).
id_p(X, X).
'=alpha_p'(A, B, O) :- ( variant_(A, B) -> O = 'True' ; O = 'False' ).
variant_(A, B) :- \+ \+ ( copy_term(A, A1), copy_term(B, B1), term_variables(A1, VA), term_variables(B1, VB), numvars_(VA, 0), numvars_(VB, 0), metta_eq_(A1, B1) ).
numvars_([], _).
numvars_(['$VAR'(N)|Vs], N) :- N1 is N+1, numvars_(Vs, N1).
xor_p(A, B, O) :- ( metta_eq_(A, B) -> O = 'False' ; O = 'True' ).
first_from_pair_p([X|_], X).
second_from_pair_p([_,X|_], X).
bool_enum_(X) :- ( var(X) -> member(X, ['True','False']) ; true ).

% Multiset operations on lists.
unique_atom_p(L,U) :- uniq_(L,[],U).
uniq_([],_,[]).
uniq_([X|Xs],Seen,U) :- ( memberchk_eq_(X,Seen) -> U=U1 ; U=[X|U1] ), uniq_(Xs,[X|Seen],U1).
memberchk_eq_(X,[Y|Ys]) :- ( metta_eq_(X,Y) -> true ; memberchk_eq_(X,Ys) ).
union_atom_p(A,B,O) :- append(A,B,O).
intersection_atom_p([],_,[]).
intersection_atom_p([X|Xs],B,O) :- ( del_eq_(X,B,B1) -> O=[X|O1], intersection_atom_p(Xs,B1,O1) ; intersection_atom_p(Xs,B,O) ).
subtraction_atom_p([],_,[]).
subtraction_atom_p([X|Xs],B,O) :- ( del_eq_(X,B,B1) -> O=O1, subtraction_atom_p(Xs,B1,O1) ; O=[X|O1], subtraction_atom_p(Xs,B,O1) ).
del_eq_(X,[Y|Ys],R) :- ( metta_eq_(X,Y) -> R=Ys ; R=[Y|R1], del_eq_(X,Ys,R1) ).
alpha_unique_atom_p(L,U) :- auniq_(L,[],U).
auniq_([],_,[]).
auniq_([X|Xs],Seen,U) :- ( avariant_in_(X,Seen) -> U=U1 ; U=[X|U1] ), auniq_(Xs,[X|Seen],U1).
avariant_in_(X,[Y|Ys]) :- ( variant_(X,Y) -> true ; avariant_in_(X,Ys) ).

size_atom_p(L,N) :- length(L,N).
member_p(X,L,'True') :- member(X,L).
member_p(X,L,'False') :- \+ member(X,L).
is_member_p(X,L,R) :- member_p(X,L,R).

% Rules added or removed at run time: '$rule'(Name, ArgPatterns, Body).
:- dynamic('$rule'/3).
rule_add_('&self', ['=',[N|Ps],B]) :- atom(N), !, assertz('$rule'(N,Ps,B)).
rule_add_(_, _).
rule_remove_('&self', ['=',[N|Ps],B]) :- atom(N), !, ( retract('$rule'(N,Ps,B)) -> true ; true ).
rule_remove_(_, _).
% dyn_apply_(+Name, +Args, -Out): try every stored rule; no match returns the expression itself.
dyn_apply_(N, As, O) :-
    findall(P-B, '$rule'(N,P,B), Rs),
    ( member(P-_, Rs), \+ \+ metta_unify_(P, As) -> member(P1-B1, Rs), metta_unify_(P1, As), eval_p(B1, O)
    ; O = [N|As] ).

% parse_p(+Str, -Expr): read MeTTa text into a value.
parse_p('$str'(A), O) :- atom_chars(A, Cs), ptoks_(Cs, Ts), pexpr_(Ts, O, []).
ptoks_([], []).
ptoks_([C|Cs], Ts) :- ( C = ' ' ; C = '\n' ; C = '\t' ), !, ptoks_(Cs, Ts).
ptoks_(['('|Cs], ['('|Ts]) :- !, ptoks_(Cs, Ts).
ptoks_([')'|Cs], [')'|Ts]) :- !, ptoks_(Cs, Ts).
ptoks_(['"'|Cs], [str(A)|Ts]) :- !, pstr_(Cs, Inner, Rest), atom_chars(A, Inner), ptoks_(Rest, Ts).
ptoks_(Cs, [sym(V)|Ts]) :- psym_(Cs, Sym, Rest), Sym \== [], patom_(Sym, V), ptoks_(Rest, Ts).
pstr_([], [], []).
pstr_(['\\', C|Cs], [C|Is], R) :- !, pstr_(Cs, Is, R).
pstr_(['"'|Cs], [], Cs) :- !.
pstr_([C|Cs], [C|Is], R) :- pstr_(Cs, Is, R).
psym_([C|Cs], [], [C|Cs]) :- ( C = ' ' ; C = '\n' ; C = '\t' ; C = '(' ; C = ')' ), !.
psym_([C|Cs], [C|S], R) :- !, psym_(Cs, S, R).
psym_([], [], []).
patom_(Cs, N) :- catch(number_chars(N, Cs), _, fail), !.
patom_(Cs, A) :- atom_chars(A, Cs).
pexpr_([sym(V)|Ts], V, Ts) :- !.
pexpr_([str(A)|Ts], '$str'(A), Ts) :- !.
pexpr_(['('|Ts], L, R) :- pitems_(Ts, L, R).
pitems_([')'|R], [], R) :- !.
pitems_(Ts, [X|Xs], R) :- pexpr_(Ts, X, T1), pitems_(T1, Xs, R).

std_match_types_(A,B,T,_,O) :- ( (A == B ; A == 'Atom' ; B == 'Atom' ; A == '%Undefined%' ; B == '%Undefined%') -> eval_p(T,O) ; fail ).

% Types: `(: name type)` facts live in &self; builtin function types are listed here.
builtin_type_(not, ['->','Bool','Bool']).
builtin_type_(and, ['->','Bool','Bool','Bool']).
builtin_type_(or, ['->','Bool','Bool','Bool']).
builtin_type_(+, ['->','Number','Number','Number']).
builtin_type_(-, ['->','Number','Number','Number']).
builtin_type_(*, ['->','Number','Number','Number']).
builtin_type_(<, ['->','Number','Number','Bool']).
builtin_type_(>, ['->','Number','Number','Bool']).

get_type_p(X, T) :- gt_(X, T).

gt_(X, '%Undefined%') :- var(X), !.
gt_(X, 'Number') :- number(X), !.
gt_('$dec'(A), 'Number') :- atom(A), !.
gt_('$str'(_), 'String') :- !.
gt_(X, 'Bool') :- atom(X), memberchk(X, ['True','False',true,false]), !.
gt_(X, T) :- atom(X), X \== [], !,
    findall(Ty, ( space_match_('&self', [':', X, Ty]) ; builtin_type_(X, Ty) ), Tys),
    ( Tys == [] -> T = '%Undefined%' ; member(T, Tys) ).
gt_([H|As], T) :- !,
    findall(HT, gt_(H, HT), HTs),
    member(HT, HTs),
    (   HT = ['->'|Sig], atom(H), append(Ps, [R], Sig)
    ->  length(Ps, N), length(As, N), gt_args_(Ps, As), T = R
    ;   gt_tuple_(As, ATs), T = [HT|ATs]
    ).
gt_([], '()').

gt_args_([], []).
gt_args_([P|Ps], [A|As]) :- gt_(A, AT), gt_arg_ok_(P, AT), gt_args_(Ps, As).
gt_arg_ok_(P, _) :- nonvar(P), memberchk(P, ['Atom','Expression','%Undefined%']), !.
gt_arg_ok_(_, AT) :- AT == '%Undefined%', !.
gt_arg_ok_(P, AT) :- P = AT.

gt_tuple_([], []).
gt_tuple_([A|As], [T|Ts]) :- gt_(A, T), gt_tuple_(As, Ts).

get_metatype_p(X, 'Variable') :- var(X), !.
get_metatype_p(X, 'Grounded') :- number(X), !.
get_metatype_p('$dec'(A), 'Grounded') :- atom(A), !.
get_metatype_p('$str'(_), 'Grounded') :- !.
get_metatype_p(X, 'Grounded') :- atom(X), memberchk(X, ['True','False',true,false,+,-,*,/,<,>,<=,>=,==,and,or,not]), !.
get_metatype_p(X, 'Expression') :- ( X == [] ; X = [_|_] ), !.
get_metatype_p(_, 'Symbol').

is_expr_p(X, 'True') :- nonvar(X), ( X == [] ; X = [_|_] ), !.
is_expr_p(_, 'False').
length_p(L,N) :- size_atom_p(L,N).

% hyperpose: rotate over branches with growing inference budgets.
hyperpose_(Ps, O) :- hp_(Ps, 100000, O).
hp_(Ps, B, O) :-
    hp_try_(Ps, B, Done, Left),
    (   member(Rs, Done), member(O, Rs)
    ;   Left \== [], B2 is B * 4, hp_(Left, B2, O)
    ).
hp_try_([], _, [], []).
hp_try_([p(T,G)|Ps], B, Done, Left) :-
    (   call_with_inference_limit(findall(T, G, Rs), B, R), R \== inference_limit_exceeded
    ->  Done = [Rs|D1], Left = L1
    ;   Done = D1, Left = [p(T,G)|L1]
    ),
    hp_try_(Ps, B, D1, L1).

% ---- Prolog predicate bridge for callPredicate, succeedsPredicate, assertzPredicate, retractPredicate. ----
call_predicate_p(P, 'True') :-
    prolog_goal_term_(P, callPredicate/1, Goal),
    call(Goal).

succeeds_predicate_p(P, O) :-
    prolog_goal_term_(P, succeedsPredicate/1, Goal),
    ( once(call(Goal)) -> O = 'True' ; O = 'False' ).

assertz_predicate_p(P, 'True') :-
    prolog_goal_term_(P, assertzPredicate/1, Clause),
    assertz(Clause).

retract_predicate_p(P, O) :-
    prolog_goal_term_(P, retractPredicate/1, Clause),
    ( once(retract(Clause)) -> O = 'True' ; O = 'False' ).

translate_predicate_p(P, []) :-
    prolog_goal_term_(P, translatePredicate/1, Goal),
    call(Goal).

normalize_name_arg_(Name, Norm) :-
    (   atom(Name), Name \== [] -> Norm = Name
    ;   nonvar(Name), Name = '$str'(S), atom(S) -> Norm = S
    ).

validate_name_arg_(Name, _, 'True') :-
    normalize_name_arg_(Name, _), !.
validate_name_arg_(Other, What, _) :-
    atom_chars(What, WhatCs),
    repr_cs_(Other, Value),
    append([WhatCs, " expects symbol or string, got ", Value], Chars),
    atom_chars(Message, Chars),
    throw('$host_error'(Message)).

import_prolog_function_p(Name, 'True') :-
    normalize_name_arg_(Name, Norm), !,
    ( '$imported_prolog'(Norm) -> true ; assertz('$imported_prolog'(Norm)) ).
import_prolog_function_p(Other, Out) :-
    validate_name_arg_(Other, import_prolog_function, Out).

add_translator_rule_p(Name, Out) :-
    validate_name_arg_(Name, 'add-translator-rule!', Out).

prolog_call_or_data_(H, As, O) :-
    '$imported_prolog'(H), !,
    prolog_invoke_imported_(H, As, O).
prolog_call_or_data_(H, As, [H|As]).

prolog_unify_if_data_(H, As, O, Status) :-
    ( '$imported_prolog'(H) -> Status = imported ; O = [H|As], Status = data ).

prolog_call_if_imported_(H, As, O, Status) :-
    ( Status == imported -> prolog_invoke_imported_(H, As, O) ; true ).

prolog_invoke_imported_(H, As, O) :-
    append(As, [O], Args),
    G =.. [H|Args],
    call(G).

prolog_strip_quote_(X, Y) :-
    nonvar(X), X = ['quote', Inner], !,
    prolog_strip_quote_(Inner, Y).
prolog_strip_quote_(X, X).

prolog_goal_term_(In, _, In) :- var(In), !.
prolog_goal_term_(['Predicate', Inner], Ctx, Out) :- !,
    prolog_strip_quote_(Inner, Raw),
    prolog_goal_term_(Raw, Ctx, Out).
prolog_goal_term_(['quote', Inner], Ctx, Out) :- !,
    prolog_strip_quote_(Inner, Raw),
    prolog_goal_term_(Raw, Ctx, Out).
prolog_goal_term_(In, _, In) :-
    atom(In), In \== [], !.
prolog_goal_term_([Head|Args], Ctx, Out) :-
    atom(Head), Head \== [], !,
    prolog_compound_goal_(Head, Args, Ctx, Out).
prolog_goal_term_(In, Ctx, _) :-
    throw(error(type_error(callable, In), Ctx)).

prolog_compound_goal_(':-', [H, B], Ctx, ':-'(PH, PB)) :- !,
    prolog_goal_term_(H, Ctx, PH),
    prolog_goal_term_(B, Ctx, PB).
prolog_compound_goal_(':-', [B], Ctx, ':-'(PB)) :- !,
    prolog_goal_term_(B, Ctx, PB).
prolog_compound_goal_(not, [G], Ctx, '\\+'(PG)) :- !,
    prolog_goal_term_(G, Ctx, PG).
prolog_compound_goal_('\\+', [G], Ctx, '\\+'(PG)) :- !,
    prolog_goal_term_(G, Ctx, PG).
prolog_compound_goal_(once, [G], Ctx, once(PG)) :- !,
    prolog_goal_term_(G, Ctx, PG).
prolog_compound_goal_(ignore, [G], Ctx, ';'(('->'(PG, true)), true)) :- !,
    prolog_goal_term_(G, Ctx, PG).
prolog_compound_goal_(',', [G1, G2|Gs], Ctx, Out) :- !,
    prolog_fold_goal_(',', [G1, G2|Gs], Ctx, Out).
prolog_compound_goal_(';', [G1, G2|Gs], Ctx, Out) :- !,
    prolog_fold_goal_(';', [G1, G2|Gs], Ctx, Out).
prolog_compound_goal_('->', [C, T], Ctx, '->'(PC, PT)) :- !,
    prolog_goal_term_(C, Ctx, PC),
    prolog_goal_term_(T, Ctx, PT).
prolog_compound_goal_('*->', [C, T], Ctx, Out) :- !,
    prolog_goal_term_(C, Ctx, PC),
    prolog_goal_term_(T, Ctx, PT),
    Out =.. ['*->', PC, PT].
prolog_compound_goal_(forall, [C, A], Ctx, '\\+'(','(PC, '\\+'(PA)))) :- !,
    prolog_goal_term_(C, Ctx, PC),
    prolog_goal_term_(A, Ctx, PA).
% Scryer's consult lives in loader and takes an atom; MeTTa strings arrive as '$str'(Atom).
prolog_compound_goal_(consult, [Path], _, loader:consult(Atom)) :-
    normalize_name_arg_(Path, Atom), !.
prolog_compound_goal_(use_module, [Path], _, loader:use_module(Atom)) :-
    normalize_name_arg_(Path, Atom), !.
prolog_compound_goal_(Head, [Tmpl, Goal, Bag], Ctx, Out) :-
    ( Head == findall ; Head == bagof ; Head == setof ), !,
    prolog_data_term_(Tmpl, Ctx, PTmpl),
    prolog_goal_term_(Goal, Ctx, PGoal),
    prolog_data_term_(Bag, Ctx, PBag),
    Out =.. [Head, PTmpl, PGoal, PBag].
prolog_compound_goal_(catch, [Goal, Ball, Rec], Ctx, catch(PGoal, PBall, PRec)) :- !,
    prolog_goal_term_(Goal, Ctx, PGoal),
    prolog_data_term_(Ball, Ctx, PBall),
    prolog_goal_term_(Rec, Ctx, PRec).
prolog_compound_goal_(':', [Mod, Goal], Ctx, ':'(Mod, PGoal)) :-
    atom(Mod), !,
    prolog_goal_term_(Goal, Ctx, PGoal).
prolog_compound_goal_(call, [G], Ctx, call(PG)) :- !,
    prolog_goal_term_(G, Ctx, PG).
prolog_compound_goal_(Head, Args, Ctx, Out) :-
    prolog_data_args_(Args, Ctx, PArgs),
    Out =.. [Head|PArgs].

prolog_fold_goal_(_, [G], Ctx, PG) :- !,
    prolog_goal_term_(G, Ctx, PG).
prolog_fold_goal_(Op, [G|Gs], Ctx, Out) :-
    prolog_goal_term_(G, Ctx, PG),
    prolog_fold_goal_(Op, Gs, Ctx, PRest),
    Out =.. [Op, PG, PRest].

prolog_data_args_([], _, []).
prolog_data_args_([A|As], Ctx, [P|Ps]) :-
    prolog_data_term_(A, Ctx, P),
    prolog_data_args_(As, Ctx, Ps).

prolog_data_term_(In, _, In) :- var(In), !.
prolog_data_term_('$dec'(A), _, Out) :- atom(A), !,
    ( num_val_('$dec'(A), N) -> Out = N ; Out = '$dec'(A) ).
prolog_data_term_('$str'(A), _, '$str'(A)) :- atom(A), !.
prolog_data_term_(['Predicate', Inner], Ctx, Out) :- !,
    prolog_strip_quote_(Inner, Raw),
    prolog_goal_term_(Raw, Ctx, Out).
prolog_data_term_(['quote', Inner], Ctx, Out) :- !,
    prolog_strip_quote_(Inner, Raw),
    prolog_data_term_(Raw, Ctx, Out).
prolog_data_term_(['library', Arg], Ctx, library(PArg)) :- !,
    ( normalize_name_arg_(Arg, Atom) -> PArg = Atom ; prolog_data_term_(Arg, Ctx, PArg) ).
prolog_data_term_([Head|Args], Ctx, Out) :-
    atom(Head), prolog_op_functor_(Head), prolog_op_arity_ok_(Head, Args), !,
    prolog_op_term_(Head, Args, Ctx, Out).
prolog_data_term_([], _, []) :- !.
prolog_data_term_([H|T], Ctx, [H1|T1]) :- !,
    prolog_data_term_(H, Ctx, H1),
    prolog_data_term_(T, Ctx, T1).
prolog_data_term_(In, _, In).

prolog_op_term_(Head, Args, Ctx, Out) :-
    prolog_control_functor_(Head), !,
    prolog_compound_goal_(Head, Args, Ctx, Out).
prolog_op_term_(Head, Args, Ctx, Out) :-
    prolog_data_args_(Args, Ctx, PArgs),
    Out =.. [Head|PArgs].

prolog_control_functor_(',').
prolog_control_functor_(';').
prolog_control_functor_('->').
prolog_control_functor_('*->').
prolog_control_functor_('\\+').
prolog_control_functor_(not).

prolog_op_functor_(Op) :- prolog_control_functor_(Op), !.
prolog_op_functor_(':-').
prolog_op_functor_('?-').
prolog_op_functor_('+').
prolog_op_functor_('-').
prolog_op_functor_('*').
prolog_op_functor_('/').
prolog_op_functor_('//').
prolog_op_functor_(mod).
prolog_op_functor_(rem).
prolog_op_functor_(abs).
prolog_op_functor_(min).
prolog_op_functor_(max).
prolog_op_functor_(sqrt).
prolog_op_functor_('**').
prolog_op_functor_('^').
prolog_op_functor_(div).
prolog_op_functor_(rdiv).
prolog_op_functor_('=').
prolog_op_functor_('\\=').
prolog_op_functor_('<').
prolog_op_functor_('>').
prolog_op_functor_('=<').
prolog_op_functor_('>=').
prolog_op_functor_('=:=').
prolog_op_functor_('=\\=').

prolog_op_arity_ok_(',', [_, _|_]).
prolog_op_arity_ok_(';', [_, _|_]).
prolog_op_arity_ok_('->', [_, _]).
prolog_op_arity_ok_('*->', [_, _]).
prolog_op_arity_ok_('\\+', [_]).
prolog_op_arity_ok_(not, [_]).
prolog_op_arity_ok_(':-', [_]).
prolog_op_arity_ok_(':-', [_, _]).
prolog_op_arity_ok_('?-', [_]).
prolog_op_arity_ok_('+', [_]).
prolog_op_arity_ok_('+', [_, _]).
prolog_op_arity_ok_('-', [_]).
prolog_op_arity_ok_('-', [_, _]).
prolog_op_arity_ok_(abs, [_]).
prolog_op_arity_ok_(sqrt, [_]).
prolog_op_arity_ok_(Op, [_, _]) :-
    prolog_binary_op_functor_(Op).

prolog_binary_op_functor_('*').
prolog_binary_op_functor_('/').
prolog_binary_op_functor_('//').
prolog_binary_op_functor_(mod).
prolog_binary_op_functor_(rem).
prolog_binary_op_functor_(min).
prolog_binary_op_functor_(max).
prolog_binary_op_functor_('**').
prolog_binary_op_functor_('^').
prolog_binary_op_functor_(div).
prolog_binary_op_functor_(rdiv).
prolog_binary_op_functor_('=').
prolog_binary_op_functor_('\\=').
prolog_binary_op_functor_('<').
prolog_binary_op_functor_('>').
prolog_binary_op_functor_('=<').
prolog_binary_op_functor_('>=').
prolog_binary_op_functor_('=:=').
prolog_binary_op_functor_('=\\=').
