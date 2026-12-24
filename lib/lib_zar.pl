% Command-line argument helpers for MeTTa scripts.

get_cmdline_args(Args) :-
    (   catch(current_prolog_flag(argv, RawArgs),
              error(domain_error(prolog_flag, argv), _),
              fail)
    ->  ( RawArgs = [_File|Rest] -> Args = Rest ; Args = [] )
    ;   os:argv(Args)
    ).

get_cmdline_arg(Index, Arg) :-
    get_cmdline_args(Args),
    ( nth0(Index, Args, A)
    -> Arg = A
    ;  Arg = 'Empty'
    ).

cmdline_arg_count(Count) :-
    get_cmdline_args(Args),
    length(Args, Count).

has_cmdline_args(true) :-
    get_cmdline_args(Args),
    Args \= [], !.
has_cmdline_args(false).
