% likes.p
likes(john,mary).
likes(mary,sue).
likes(mary,tom).

% Logic program Propositional case
% e <-   f <-   b <-   c <- a,b   a <- e,f
e.
f.
b.
c :- a, b.
a :- e, f.

% Logic program with variables
p(edward7, george5).
p(victoria, edward7).
p(alexandra, george5).
p(george6, elizabeth2).
p(george5, george6).
gp(X,Y) :- p(X,Z), p(Z,Y).

% Explicit definition 1: f(x) = if x=0 then 1 else 5 
f(0,1).
f(X,5) :- X>0.
f(X,5) :- X=\=0.

% Explicit definition 2: g(x) = 2*x
g(X,Y) :- Y is 2*X.


% Example
speaks(allen,russian).
speaks(bob,english).
speaks(mary,russian).
speaks(mary,english).
talkswith(Person1,Person2) :- speaks(Person1,L),
    speaks(Person2,L), Person1 \= Person2.

% Recursive definition 1: factorial
factorial(0,1).
factorial(N,Result) :- N>0, M is N-1,
    factorial(M,SubResult), Result is N*SubResult.


% Recursive definition 2: fibonacci
fib(0,1).
fib(1,1).
fib(N,R) :- N>1, N1 is N-1, N2 is N-2, fib(N1,R1),
    fib(N2,R2), R is R1+R2.
