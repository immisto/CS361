/* ======================================================================
   CS361 - Prolog: test suite for all lecture/slide code (swish.pl)
   ----------------------------------------------------------------------
   Run:   swipl -g run_all -t halt prolog_tests.pl
          (or ./run_tests.sh for both languages)

   Testing approach
     - The lecture code is loaded unchanged from swish.pl.
     - Tests use SWI-Prolog's built-in unit-test framework, plunit.
     - For every predicate we test:
         * the queries written on the slides (?- ...)
         * ALL solutions, in order, using findall/3 - this checks what
           happens when you press ";" in the interpreter, not just the
           first answer
         * queries that must fail
         * different argument modes (e.g. talkswith(Who,allen))
         * errors (calling arithmetic with unbound variables)
         * property tests over ranges (e.g. factorial vs. a reference)
     - run_all/0 first prints each slide query with its answers (a
       readable transcript), then runs the plunit tests in verbose
       mode, so every test name is printed with its result.
   ====================================================================== */

:- use_module(library(plunit)).
:- use_module(library(lists)).
:- use_module(library(apply)).

:- ensure_loaded(swish).

/* ---------------- slide-query transcript --------------------------- */

% show(+QueryText): print a query and ALL of its answers, like pressing ;
show(Text) :-
    term_string(Goal, Text, [variable_names(Bs)]),
    format("?- ~w.~n", [Text]),
    catch(findall(Bs, Goal, Sols), E,
          (format("   ERROR: ~q~n", [E]), Sols = error)),
    (   Sols == error -> true
    ;   Sols == []    -> format("   false.~n")
    ;   Bs == []      -> forall(member(_, Sols), format("   true.~n"))
    ;   forall(member(S, Sols),
               ( findall(A, (member(N=V, S), format(atom(A), "~w = ~q", [N, V])), As),
                 atomic_list_concat(As, ", ", Line),
                 format("   ~w~n", [Line]) ))
    ).

transcript :-
    format("~n==== Slide queries (all solutions) ====~n"),
    maplist(show,
            [ "likes(mary,X)",
              "c",
              "gp(victoria, george5)",
              "gp(victoria, X)",
              "f(0,Y)", "f(3,Y)", "f(-2,Y)", "f(X,Y)",
              "g(4,Y)",
              "h(2,3,Z)",
              "talkswith(X,Y)",
              "talkswith(bob,allen)",
              "talkswith(Who,allen)",
              "factorial(4,X)",
              "fib(10,R)"
            ]).

run_all :-
    transcript,
    format("~n==== plunit tests ====~n"),
    set_test_options([format(log)]),
    (   run_tests([likes, propositional, family, explicit, talks,
                   factorial, fib])
    ->  format("~n========================================~n"),
        format("PROLOG RESULTS: all tests passed~n"),
        format("========================================~n")
    ;   format("~nPROLOG RESULTS: SOME TESTS FAILED~n"),
        halt(1)
    ).

/* ---------------- reference implementations for property tests ----- */

ref_fact(0, 1) :- !.
ref_fact(N, F) :- numlist(1, N, L), foldl([X,A0,A]>>(A is A0*X), L, 1, F).
ref_fib(N, F)  :- ref_fib(N, 1, 1, F).
ref_fib(0, A, _, A) :- !.
ref_fib(N, A, B, F) :- N1 is N-1, C is A+B, ref_fib(N1, B, C, F).

/* =================================================================== */
:- begin_tests(likes).

test(mary_likes_all, all(X == [sue, tom])) :- likes(mary, X).
test(john_likes_mary)                   :- likes(john, mary).
test(who_likes_mary, all(X == [john]))  :- likes(X, mary).
test(mary_not_like_john, fail)          :- likes(mary, john).
test(nobody_likes_john, fail)           :- likes(_, john).
test(all_pairs, all(X-Y == [john-mary, mary-sue, mary-tom])) :- likes(X, Y).
test(not_symmetric, fail)               :- likes(sue, mary).

:- end_tests(likes).

/* =================================================================== */
:- begin_tests(propositional).

test(c_true)                 :- c.
test(a_true)                 :- a.
test(facts_true)             :- e, f, b.
test(c_true_exactly_once, all(x == [x])) :- c.

:- end_tests(propositional).

/* =================================================================== */
:- begin_tests(family).

test(gp_victoria_george5)                 :- gp(victoria, george5).
test(gp_victoria_X, all(X == [george5]))  :- gp(victoria, X).
test(gp_of_elizabeth2, all(X == [george5])) :- gp(X, elizabeth2).
test(gp_edward7_george6)                  :- gp(edward7, george6).
test(gp_alexandra_george6)                :- gp(alexandra, george6).
test(parent_is_not_gp, fail)              :- gp(victoria, edward7).
test(gp_unknown_person, fail)             :- gp(nobody, _).
test(all_gp_pairs,
     set(X-Y == [alexandra-george6, edward7-george6,
                 george5-elizabeth2, victoria-george5])) :- gp(X, Y).
test(children_of_george5, all(X == [george6])) :- p(george5, X).
test(parents_of_george5, all(X == [edward7, alexandra])) :- p(X, george5).

:- end_tests(family).

/* =================================================================== */
:- begin_tests(explicit).

% f(x) = if x = 0 then 1 else 5
test(f_0, all(Y == [1]))       :- f(0, Y).
test(f_0_is_not_5, fail)       :- f(0, 5).
% For X > 0 BOTH of the last two clauses apply, so 5 comes back twice.
test(f_3_two_answers, all(Y == [5, 5])) :- f(3, Y).
% For X < 0 only the X =\= 0 clause applies.
test(f_neg, all(Y == [5]))     :- f(-2, Y).
test(f_3_is_5, nondet)         :- f(3, 5).
test(f_3_not_1, fail)          :- f(3, 1).
% unbound X: first answer is X=0,Y=1, then X>0 raises an error
test(f_unbound_first, [true(X-Y == 0-1), nondet]) :- f(X, Y).
test(f_unbound_error, error(instantiation_error)) :- findall(X-Y, f(X, Y), _).

% g(x) = 2*x
test(g_4, true(Y == 8))        :- g(4, Y).
test(g_0, true(Y == 0))        :- g(0, Y).
test(g_neg, true(Y == -14))    :- g(-7, Y).
test(g_float, true(Y =:= 5.0)) :- g(2.5, Y).
test(g_check_true)             :- g(3, 6).
test(g_check_false, fail)      :- g(3, 7).
test(g_backwards_error, error(instantiation_error)) :- g(_, 8).
test(g_range) :-
    forall(between(-50, 50, X), (g(X, Y), Y =:= 2*X)).

% h(x,y) = 3xy + 1
test(h_2_3, true(Z == 19))     :- h(2, 3, Z).
test(h_0_9, true(Z == 1))      :- h(0, 9, Z).
test(h_neg, true(Z == -11))    :- h(-2, 2, Z).
test(h_range) :-
    forall((between(-10, 10, X), between(-10, 10, Y)),
           (h(X, Y, Z), Z =:= 3*X*Y + 1)).

:- end_tests(explicit).

/* =================================================================== */
:- begin_tests(talks).

test(all_pairs, all(X-Y == [allen-mary, bob-mary, mary-allen, mary-bob])) :-
    talkswith(X, Y).
test(bob_allen, fail)                     :- talkswith(bob, allen).
test(who_allen, all(W == [mary]))         :- talkswith(W, allen).
test(mary_bob)                            :- talkswith(mary, bob).
test(not_with_self, fail)                 :- talkswith(mary, mary).
test(symmetric) :-
    forall(talkswith(X, Y), talkswith(Y, X)).
test(mary_speaks, all(L == [russian, english])) :- speaks(mary, L).

:- end_tests(talks).

/* =================================================================== */
:- begin_tests(factorial).

test(fact_0, all(X == [1]))     :- factorial(0, X).
test(fact_1, all(X == [1]))     :- factorial(1, X).
test(fact_4, all(X == [24]))    :- factorial(4, X).
test(fact_10, all(X == [3628800])) :- factorial(10, X).
test(fact_25_bigint, [true(X == 15511210043330985984000000), nondet]) :- factorial(25, X).
test(fact_check_true, nondet)   :- factorial(5, 120).
test(fact_check_false, fail)    :- factorial(5, 100).
test(fact_negative_fails, fail) :- factorial(-3, _).
test(fact_matches_reference) :-
    forall(between(0, 30, N), (factorial(N, F), ref_fact(N, F))).

:- end_tests(factorial).

/* =================================================================== */
:- begin_tests(fib).

test(fib_0, all(R == [1]))     :- fib(0, R).
test(fib_1, all(R == [1]))     :- fib(1, R).
test(fib_2, all(R == [2]))     :- fib(2, R).
test(fib_10, all(R == [89]))   :- fib(10, R).
test(fib_20, [true(R == 10946), nondet]) :- fib(20, R).
test(fib_check_false, fail)    :- fib(10, 88).
test(fib_negative_fails, fail) :- fib(-1, _).
test(fib_recurrence) :-
    forall(between(2, 20, N),
           ( fib(N, R), N1 is N-1, N2 is N-2, fib(N1, R1), fib(N2, R2),
             R =:= R1 + R2 )).
test(fib_matches_reference) :-
    forall(between(0, 20, N), (fib(N, F), ref_fib(N, F))).

:- end_tests(fib).
