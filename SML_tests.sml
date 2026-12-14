(* ======================================================================
   CS361 - SML: all lecture/slide code + test suite
   ----------------------------------------------------------------------
   Run: sml SML_tests.sml
   ====================================================================== *)

(* ===== test harness ===== *)
val passed = ref 0;
val failed = ref 0;

fun report name ok got expected =
    if ok then (passed := !passed + 1;
                print ("PASS  " ^ name ^ "   got: " ^ got ^ "\n"))
    else (failed := !failed + 1;
          print ("FAIL  " ^ name ^ "   got: " ^ got
                 ^ "   expected: " ^ expected ^ "\n"));

fun section s = print ("\n==== " ^ s ^ " ====\n");

(* generic equality check, given a printer for the type *)
fun checkEq show name expected actual =
    report name (expected = actual) (show actual) (show expected);

fun checkReal name (expected : real) actual =
    report name (Real.abs (expected - actual) < 1E~9)
           (Real.toString actual) (Real.toString expected);

(* property: holds for every element of a list of test inputs *)
fun checkAll name pred inputs =
    let val bad = List.filter (fn x => not (pred x)) inputs
    in report name (null bad)
              (Int.toString (length inputs - length bad) ^ "/"
               ^ Int.toString (length inputs) ^ " cases ok")
              "all cases ok"
    end;

(* expression should raise the given exception *)
fun checkRaises name f =
    report name ((f (); false) handle _ => true) "exception raised"
           "exception raised";

(* printers *)
val showI = Int.toString;
val showB = Bool.toString;
fun showS s = "\"" ^ s ^ "\"";
fun showL show L = "[" ^ String.concatWith "," (map show L) ^ "]";
val showIL = showL showI;

val checkInt  = checkEq showI;
val checkBool = checkEq showB;
val checkIL   = checkEq showIL;
val checkSL   = checkEq (showL showS);

(* test data: all int lists of length 0..5 drawn from a few values *)
val sampleLists =
    let fun build 0 = [[]]
          | build n = [] :: List.concat
                (map (fn L => map (fn x => x :: L) [~3, 0, 1, 2, 7])
                     (build (n-1)))
    in build 4 end;


section "Basic expressions and values";
fun f(x,y) = x*x+y+1.5;
val _ = checkReal "f(2.0,3.0)"  8.5 (f(2.0,3.0));
val _ = checkReal "f(0.0,0.0)"  1.5 (f(0.0,0.0));
val _ = checkReal "f(~1.0,~1.0)" 1.5 (f(~1.0,~1.0));

3;
3+2;
open Math;
sqrt(2.0);
not(true);
true andalso false;
~1.2;
1.5e12;
~12;
14;
3 + 5;
"nine";
"";

val _ = checkInt  "3+2" 5 (3+2);
val _ = checkInt  "3 + 5" 8 (3 + 5);
val _ = checkReal "sqrt(2.0)" 1.4142135623730951 (sqrt(2.0));
val _ = checkReal "sqrt(2.0)^2 = 2.0" 2.0 (sqrt(2.0) * sqrt(2.0));
val _ = checkBool "not(true)" false (not(true));
val _ = checkBool "true andalso false" false (true andalso false);
val _ = checkBool "true orelse false" true (true orelse false);
val _ = checkReal "~1.2" (0.0 - 1.2) ~1.2;
val _ = checkReal "1.5e12" 1500000000000.0 1.5e12;
val _ = checkInt  "~12" (0 - 12) ~12;
val _ = checkEq showS "\"nine\" size" "nine" "nine";
val _ = checkInt  "size \"\"" 0 (size "");

val three = 3;
val five = 3+2;
val _ = checkInt "three" 3 three;
val _ = checkInt "five" 5 five;
val _ = checkInt "three + five" 8 (three + five);


section "double";
fun double(x) = 2*x;
val _ = checkInt "double(222)" 444 (double(222));
val _ = checkInt "double(0)" 0 (double(0));
val _ = checkInt "double(~7)" ~14 (double(~7));


section "max (3 args)";
fun max(x:int,y:int,z:int) =
    if ((x>y) andalso (x>z)) then x
        else (if (y>z) then y else z);
val _ = checkInt "max(3,2,2)" 3 (max(3,2,2));
val _ = checkInt "max(1,5,2)" 5 (max(1,5,2));
val _ = checkInt "max(1,2,9)" 9 (max(1,2,9));
val _ = checkInt "max(4,4,1) tie" 4 (max(4,4,1));
val _ = checkInt "max(5,5,5) all equal" 5 (max(5,5,5));
val _ = checkInt "max(~1,~5,~3) negatives" ~1 (max(~1,~5,~3));
(* property: agrees with Int.max for every permutation of small values *)
val triples = List.concat (List.concat
      (map (fn a => map (fn b => map (fn c => (a,b,c)) [~2,0,3]) [~2,0,3])
           [~2,0,3]));
val _ = checkAll "max = Int.max(Int.max) on 27 triples"
          (fn (a,b,c) => max(a,b,c) = Int.max(a, Int.max(b,c))) triples;


section "factorial (if-then-else)";
fun factorial(x) = if x=0 then 1
    else x*factorial(x-1);
val _ = checkInt "factorial(0)" 1 (factorial(0));
val _ = checkInt "factorial(1)" 1 (factorial(1));
val _ = checkInt "factorial(5)" 120 (factorial(5));
val _ = checkInt "factorial(10)" 3628800 (factorial(10));
val _ = checkAll "factorial(n) = n*factorial(n-1), n=1..12"
          (fn n => factorial n = n * factorial(n-1)) (List.tabulate(12, fn i => i+1));


section "gcd";
fun gcd(m,n):int = if m=n then n
                   else if m>n then gcd(m-n,n)
                   else gcd(m,n-m);
val _ = checkInt "gcd(12,30)" 6 (gcd(12,30));
val _ = checkInt "gcd(1,20)" 1 (gcd(1,20));
val _ = checkInt "gcd(126,2357)" 1 (gcd(126,2357));
val _ = checkInt "gcd(125,56345)" 5 (gcd(125,56345));
val _ = checkInt "gcd(7,7)" 7 (gcd(7,7));
(* property: compare with Euclid's algorithm using mod, all pairs 1..30 *)
fun euclid(a,0) = a | euclid(a,b) = euclid(b, a mod b);
val pairs = List.concat (List.tabulate(30, fn i =>
              List.tabulate(30, fn j => (i+1, j+1))));
val _ = checkAll "gcd = euclid on all pairs 1..30" (fn (a,b) => gcd(a,b) = euclid(a,b)) pairs;
val _ = checkAll "gcd divides both args, pairs 1..30"
          (fn (a,b) => a mod gcd(a,b) = 0 andalso b mod gcd(a,b) = 0) pairs;


section "Tuples";
val t1 = (1,2,3);
val t2 = (4,(5.0,6));
val t3 = (7,8.0,"nine");
val _ = checkInt "#1(t1)" 1 (#1(t1));
val _ = checkInt "#1(t2)" 4 (#1(t2));
val _ = checkReal "#1(#2(t2))" 5.0 (#1(#2(t2)));
val _ = checkInt "#2(#2(t2))" 6 (#2(#2(t2)));
val _ = checkEq showS "#3(t3)" "nine" (#3(t3));
val _ = checkBool "(1,2) = (2,3)" false ((1,2) = (2,3));
val _ = checkBool "(1,2) = (1,2)" true ((1,2) = (1,2));
(* type test: compiles only if the types are as shown *)
val _ = (t1 : int * int * int, t2 : int * (real * int), t3 : int * real * string);
val _ = report "tuple types (compile-time ascription)" true "types ok" "types ok";


section "Lists, hd, tl, ::, equality";
[1,2,3];
[true,false,true];
[[1,2,3],[4,5],[6]];
[];
nil;
hd;
tl;
val _ = checkInt "hd[1,2,3]" 1 (hd[1,2,3]);
val _ = checkIL  "hd[[1,2],[3]]" [1,2] (hd[[1,2],[3]]);
val _ = checkIL  "tl[1,2,3]" [2,3] (tl[1,2,3]);
val _ = checkEq (showL showIL) "tl[[1,2],[3]]" [[3]] (tl[[1,2],[3]]);
val _ = checkRaises "hd [] raises Empty" (fn () => hd ([] : int list));
val _ = checkRaises "tl [] raises Empty" (fn () => tl ([] : int list));
val _ = checkIL  "5::[]" [5] (5::[]);
val _ = checkIL  "1::[2,3]" [1,2,3] (1::[2,3]);
val _ = checkEq (showL showIL) "[1,2]::[[3],[4,5,6,7]]"
          [[1,2],[3],[4,5,6,7]] ([1,2]::[[3],[4,5,6,7]]);
val _ = checkBool "[1,2,3]=[1,2,3]" true ([1,2,3]=[1,2,3]);
val _ = checkBool "[1,2]=[2,1]" false ([1,2]=[2,1]);
val _ = checkBool "tl[1] = []" true (tl[1] = []);
val _ = checkBool "[1,2,3]=1::[2,3]" true ([1,2,3]=1::[2,3]);
val _ = checkBool "[1,2] = [1,2,3]" false ([1,2] = [1,2,3]);
val _ = checkBool "[1,2] <> [1,2,3]" true ([1,2] <> [1,2,3]);
val _ = checkBool "[] = nil" true (([] : int list) = nil);


section "concat (if-then-else)";
fun concat(x,y) = if x=[] then y
        else hd(x)::concat(tl(x),y);
val _ = checkIL "concat([1,2],[3])" [1,2,3] (concat([1,2],[3]));
val _ = checkIL "concat([1,2],[3,4,5])" [1,2,3,4,5] (concat([1,2],[3,4,5]));
val _ = checkIL "concat([],[1,2])" [1,2] (concat([],[1,2]));
val _ = checkIL "concat([1,2],[])" [1,2] (concat([1,2],[]));
val _ = checkIL "concat([],[])" [] (concat([],[]));
val _ = checkIL "[1,2] @ [3]" [1,2,3] ([1,2] @ [3]);
val _ = checkAll "concat(a,b) = a @ b, sample lists x sample lists"
          (fn a => List.all (fn b => concat(a,b) = a @ b) (List.take(sampleLists, 40)))
          sampleLists;


section "length (if-then-else)";
fun length(L) =
    if (L=nil) then 0
    else 1+length(tl(L));
val _ = checkInt "length[1,2,3]" 3 (length[1,2,3]);
val _ = checkInt "length[[5],[4],[3],[2,1]]" 4 (length[[5],[4],[3],[2,1]]);
val _ = checkInt "length[]" 0 (length([] : int list));
val _ = checkAll "length = List.length on sample lists"
          (fn L => length L = List.length L) sampleLists;


section "doubleall";
fun doubleall(L) =
    if L=[] then []
    else (2*hd(L))::doubleall(tl(L));
val _ = checkIL "doubleall[1,3,5,7]" [2,6,10,14] (doubleall[1,3,5,7]);
val _ = checkIL "doubleall[]" [] (doubleall[]);
val _ = checkIL "doubleall[~1,0]" [~2,0] (doubleall[~1,0]);
val _ = checkAll "doubleall = map (fn x => 2*x)"
          (fn L => doubleall L = map (fn x => 2*x) L) sampleLists;


section "reverse (if-then-else)";
fun reverse(L) =
    if L=nil then nil
    else reverse(tl(L)) @ [hd(L)];
val _ = checkIL "reverse [1,2,3]" [3,2,1] (reverse [1,2,3]);
val _ = checkIL "reverse nil" [] (reverse nil);
val _ = checkIL "reverse [9]" [9] (reverse [9]);
val _ = checkAll "reverse = List.rev" (fn L => reverse L = List.rev L) sampleLists;
val _ = checkAll "reverse(reverse L) = L" (fn L => reverse(reverse L) = L) sampleLists;


section "filter_even / sum_list";
(* filter_even - function that keeps only the even numbers in a list *)
fun filter_even(L) =
    if L=[] then []
    else if hd(L) mod 2=0 then hd(L)::filter_even(tl(L))
    else filter_even(tl(L));

(* sum_list - function that sums the elements of a list *)
fun sum_list(L) =
    if L= [] then 0
    else hd(L) + sum_list(tl(L));

val _ = checkIL "filter_even[1,2,3,4,5,6]" [2,4,6] (filter_even[1,2,3,4,5,6]);
val _ = checkIL "filter_even[1,3,5]" [] (filter_even[1,3,5]);
val _ = checkIL "filter_even[]" [] (filter_even[]);
val _ = checkIL "filter_even[~3,~2,0,1]" [~2,0] (filter_even[~3,~2,0,1]);
val _ = checkAll "filter_even = List.filter even"
          (fn L => filter_even L = List.filter (fn x => x mod 2 = 0) L) sampleLists;
val _ = checkInt "sum_list[1,2,3,4]" 10 (sum_list[1,2,3,4]);
val _ = checkInt "sum_list[]" 0 (sum_list[]);
val _ = checkInt "sum_list[~5,5]" 0 (sum_list[~5,5]);
val _ = checkAll "sum_list = foldl op+ 0"
          (fn L => sum_list L = foldl op+ 0 L) sampleLists;


section "Pattern-matching versions: reverse, fact, length, concat";
fun reverse(nil) = nil
  | reverse(x::xs) = reverse(xs) @ [x];
val _ = checkIL "reverse [1,2,3] (pattern)" [3,2,1] (reverse [1,2,3]);
val _ = checkAll "reverse (pattern) = List.rev" (fn L => reverse L = List.rev L) sampleLists;
val _ = checkEq (showL showS) "reverse on strings (no eqtype needed)"
          ["c","b","a"] (reverse ["a","b","c"]);

fun fact(0) = 1
  | fact(n) = n*fact(n-1);
val _ = checkInt "fact(0)" 1 (fact 0);
val _ = checkInt "fact(5)" 120 (fact 5);
val _ = checkAll "fact = factorial, n=0..12"
          (fn n => fact n = factorial n) (List.tabulate(13, fn i => i));

fun length(nil) = 0
  | length(h::t) = 1 + length(t);
val _ = checkInt "length[1,2,3] (pattern)" 3 (length [1,2,3]);
val _ = checkInt "length[] (pattern)" 0 (length []);
val _ = checkInt "length of reals (pattern works on non-eqtypes)" 2 (length [1.0,2.0]);
val _ = checkAll "length (pattern) = List.length"
          (fn L => length L = List.length L) sampleLists;

fun concat([],L) = L
  | concat(h::t,L) = h :: concat(t,L);
val _ = checkIL "concat([1,2],[3,4,5]) (pattern)" [1,2,3,4,5] (concat([1,2],[3,4,5]));
val _ = checkIL "concat([],[]) (pattern)" [] (concat([],[]));
val _ = checkAll "concat (pattern) = @"
          (fn a => List.all (fn b => concat(a,b) = a @ b) (List.take(sampleLists, 40)))
          sampleLists;

fun reverse1(nil) = nil
  | reverse1(x::L) = reverse(L) @ [x];
(* real is not an equality type, so compare element-wise with Real.== *)
val r1 = reverse1 [1.0,2.0,3.0];
val _ = report "reverse1 [1.0,2.0,3.0]"
          (ListPair.allEq Real.== (r1, [3.0,2.0,1.0]))
          (showL Real.toString r1) "[3.0,2.0,1.0]";
val _ = checkAll "reverse1 = List.rev" (fn L => reverse1 L = List.rev L) sampleLists;


section "Higher-order: apply";
fun apply(f,L) =
    if (L=[]) then []
    else f(hd(L))::(apply(f,tl(L)));

fun square(x) = (x:int)*x;
val _ = checkIL "apply(square,[2,3,4])" [4,9,16] (apply(square,[2,3,4]));
val _ = checkIL "apply(double,[1,3,5,7])" [2,6,10,14] (apply(double,[1,3,5,7]));
val _ = checkIL "apply(square,[])" [] (apply(square,[]));
val _ = checkIL "apply(fn x => x+1, [0,9])" [1,10] (apply(fn x => x+1, [0,9]));
val _ = checkAll "apply(square,L) = map square L"
          (fn L => apply(square,L) = map square L) sampleLists;


section "exp / exp1 (curried)";
fun exp(x,0) = 1
  | exp(x,y) = x * exp(x,y-1);
val _ = checkInt "exp(2,10)" 1024 (exp(2,10));
val _ = checkInt "exp(5,0)" 1 (exp(5,0));
val _ = checkInt "exp(~3,3)" ~27 (exp(~3,3));
val _ = checkAll "exp(b,e) = round(Math.pow) b,e in 0..6"
          (fn (b,e) => exp(b,e) = Real.round (Math.pow(real b, real e)))
          (List.concat (List.tabulate(7, fn b => List.tabulate(7, fn e => (b,e)))));

(* slide version: parses as (x * exp1 x y) - 1, never terminates -> not run *)
fun exp1 x 0 = 1
  | exp1 x y = x * exp1 x y-1;

(* fixed version *)
fun exp1' x 0 = 1
  | exp1' x y = x * exp1' x (y-1);
val _ = checkInt "exp1' 2 10 (curried, fixed)" 1024 (exp1' 2 10);
val pow2 = exp1' 2;   (* partial application *)
val _ = checkIL "partial application: map (exp1' 2) [0..4]" [1,2,4,8,16] (map pow2 [0,1,2,3,4]);


section "Nat datatype: plus, times, natint, intnat";
datatype Nat = Zero | Suc of Nat;

fun plus n Zero = n
  | plus n (Suc(p)) = Suc(plus n p);

fun times n Zero = Zero
  | times n (Suc(p)) = plus (times n p) n;

fun natint Zero = 0
  | natint (Suc(n)) = natint(n) + 1;

fun intnat 0 = Zero
  | intnat n = Suc(intnat(n-1));

val _ = report "plus (Suc Zero) (Suc Zero) = Suc(Suc Zero)"
          (plus (Suc(Zero)) (Suc(Zero)) = Suc(Suc(Zero))) "Suc(Suc Zero)" "Suc(Suc Zero)";
val _ = report "times (Suc Zero) (Suc Zero) = Suc Zero"
          (times (Suc(Zero)) (Suc(Zero)) = Suc(Zero)) "Suc Zero" "Suc Zero";
val _ = checkInt "natint(Suc(Suc(Suc Zero)))" 3 (natint(Suc(Suc(Suc(Zero)))));
val _ = report "intnat(3) = Suc(Suc(Suc Zero))"
          (intnat(3) = Suc(Suc(Suc(Zero)))) "Suc(Suc(Suc Zero))" "Suc(Suc(Suc Zero))";
val _ = checkInt "natint(intnat 0)" 0 (natint(intnat 0));
val _ = checkInt "natint(times (intnat 3) (intnat 4))" 12 (natint(times (intnat 3) (intnat 4)));
val small = List.concat (List.tabulate(8, fn a => List.tabulate(8, fn b => (a,b))));
val _ = checkAll "natint(intnat n) = n, n=0..50"
          (fn n => natint(intnat n) = n) (List.tabulate(51, fn i => i));
val _ = checkAll "plus matches +, a,b in 0..7"
          (fn (a,b) => natint(plus (intnat a) (intnat b)) = a+b) small;
val _ = checkAll "times matches *, a,b in 0..7"
          (fn (a,b) => natint(times (intnat a) (intnat b)) = a*b) small;
val _ = checkAll "plus is commutative, a,b in 0..7"
          (fn (a,b) => plus (intnat a) (intnat b) = plus (intnat b) (intnat a)) small;


section "Binary trees";
(* Binary tree processing *)
datatype 'a BinaryTree = btempty |
         bt of 'a * 'a BinaryTree * 'a BinaryTree;

fun left_subtree btempty = btempty
  | left_subtree(bt(_,left,_)) = left;

fun right_subtree btempty = btempty
  | right_subtree(bt(_,_,right)) = right;

exception label_has_nil_argument;

fun label btempty = raise label_has_nil_argument
  | label(bt(value,_,_)) = value;

fun lookup(btempty,_) = false
  | lookup(bt(root:int,left,right),x:int) =
      if (x = root) then true
      else (if (x <= root) then lookup(left,x)
            else lookup(right,x));

fun inorder(btempty) = []
  | inorder(bt(root:'a,left,right)) =
      inorder(left) @ (root :: inorder(right));

fun preorder(btempty) = []
  | preorder(bt(root:'a,left,right)) =
      root :: (preorder(left) @ preorder(right));

fun postorder(btempty) = []
  | postorder(bt(root:'a,left,right)) =
      (postorder(left) @ postorder(right)) @ (root :: []);

(* Sample binary trees *)
val Tree = bt(2,btempty,
              bt(3,btempty,
                 bt(7,bt(6,bt(5,btempty,btempty),
                         btempty),
                    bt(8,btempty,btempty))
                )
             );

val Tree1 = bt(3,btempty,btempty);

val Tree2 = bt(5,bt(1,btempty,btempty),btempty);

val Tree3 = bt(7,bt(4,btempty,btempty),
               bt(12,btempty,btempty));

val Tree4 = bt("*",
               bt("/",
                  bt("-",bt("7",btempty,btempty),
                         bt("a",btempty,btempty) ),
                  bt("5",btempty,btempty) ),
               bt("exp",
                  bt("+",bt("a",btempty,btempty),
                         bt("b",btempty,btempty) ),
                  bt("3",btempty,btempty) ));

val Expression = bt("+",
                    bt("*",
                       bt("+",
                          bt("2",btempty,btempty),
                          bt("5",btempty,btempty) ),
                       bt("*",
                          bt("3",btempty,btempty),
                          bt("4",btempty,btempty) ) ),
                    bt("*",
                       bt("1",btempty,btempty),
                       bt("6",btempty,btempty) ) );

(* lookup *)
val _ = checkBool "lookup(Tree,6)" true (lookup(Tree,6));
val _ = checkBool "lookup(Tree,1)" false (lookup(Tree,1));
val _ = checkBool "lookup(Tree,8)" true (lookup(Tree,8));
val _ = checkBool "lookup(Tree,9)" false (lookup(Tree,9));
val _ = checkBool "lookup(btempty,6)" false (lookup(btempty,6));
val _ = checkBool "lookup(Tree3,12)" true (lookup(Tree3,12));
val _ = checkBool "lookup(Tree2,1)" true (lookup(Tree2,1));
val _ = checkAll "lookup(Tree,x) = member(inorder Tree), x=~5..15"
          (fn x => lookup(Tree,x) = List.exists (fn y => y = x) (inorder Tree))
          (List.tabulate(21, fn i => i - 5));

(* traversals *)
val _ = checkIL "inorder(Tree)"   [2,3,5,6,7,8] (inorder(Tree));
val _ = checkIL "preorder(Tree)"  [2,3,7,6,5,8] (preorder(Tree));
val _ = checkIL "postorder(Tree)" [5,6,8,7,3,2] (postorder(Tree));
val _ = checkIL "inorder(btempty)" [] (inorder(btempty : int BinaryTree));
val _ = checkIL "inorder(Tree1)" [3] (inorder(Tree1));
val _ = checkIL "inorder(Tree2)" [1,5] (inorder(Tree2));
val _ = checkIL "preorder(Tree3)" [7,4,12] (preorder(Tree3));
val _ = checkIL "postorder(Tree3)" [4,12,7] (postorder(Tree3));
val _ = checkSL "inorder(Expression)"
          ["2","+","5","*","3","*","4","+","1","*","6"] (inorder(Expression));
val _ = checkSL "preorder(Expression)"
          ["+","*","+","2","5","*","3","4","*","1","6"] (preorder(Expression));
val _ = checkSL "postorder(Expression)"
          ["2","5","+","3","4","*","*","1","6","*","+"] (postorder(Expression));
val _ = checkSL "inorder(Tree4)"
          ["7","-","a","/","5","*","a","+","b","exp","3"] (inorder(Tree4));
val _ = checkSL "preorder(Tree4)"
          ["*","/","-","7","a","5","exp","+","a","b","3"] (preorder(Tree4));
val _ = checkSL "postorder(Tree4)"
          ["7","a","-","5","/","a","b","+","3","exp","*"] (postorder(Tree4));
val _ = report "inorder of a BST is sorted (Tree, Tree2, Tree3)"
          (List.all (fn L => ListPair.all (op <) (L, tl L) handle Empty => true)
                    [inorder Tree, inorder Tree2, inorder Tree3]) "sorted" "sorted";
val _ = checkAll "all traversals have same length (number of nodes)"
          (fn t => List.length (inorder t) = List.length (preorder t)
                   andalso List.length (preorder t) = List.length (postorder t))
          [Tree, Tree1, Tree2, Tree3, btempty];

(* subtree selectors and label *)
val _ = checkInt "label Tree" 2 (label Tree);
val _ = checkEq showS "label Tree4" "*" (label Tree4);
val _ = checkInt "label(right_subtree Tree)" 3 (label(right_subtree Tree));
val _ = checkInt "label(left_subtree Tree3)" 4 (label(left_subtree Tree3));
val _ = checkBool "left_subtree Tree = btempty" true (left_subtree Tree = btempty);
val _ = checkBool "left_subtree btempty = btempty" true
          (left_subtree (btempty : int BinaryTree) = btempty);
val _ = checkBool "right_subtree btempty = btempty" true
          (right_subtree (btempty : int BinaryTree) = btempty);
val _ = checkRaises "label btempty raises label_has_nil_argument"
          (fn () => label (btempty : int BinaryTree));
val _ = report "label btempty raises *exactly* label_has_nil_argument"
          ((label (btempty : int BinaryTree); false)
             handle label_has_nil_argument => true | _ => false)
          "label_has_nil_argument" "label_has_nil_argument";


(* ==================================================================== *)
section "Exercises slide (SMLExercises.pptx)";

(* Give expressions of the following types - checked by ascription *)
val e1 : int * real              = (3, 2.5);
fun e2 (i:int, r:real) : int     = i + trunc r;
val e3 : bool list               = [true, false, true];
val e4 : bool list list          = [[true], [false, true], []];
val _ = report "e1 : int * real" true "compiles" "compiles";
val _ = checkInt "e2 : (int*real) -> int, e2(3,2.7)" 5 (e2(3,2.7));
val _ = checkInt "e3 : bool list has 3 elems" 3 (List.length e3);
val _ = checkInt "e4 : bool list list has 3 elems" 3 (List.length e4);

(* What is the type of  fun f(x,y) = if x = 3 then 3.0 else y ?
   Answer: int * real -> real   (verified by the ascription below) *)
fun fq(x,y) = if x = 3 then 3.0 else y;
val _ : int * real -> real = fq;
val _ = checkReal "fq(3,9.0)" 3.0 (fq(3,9.0));
val _ = checkReal "fq(4,9.0)" 9.0 (fq(4,9.0));

(* fib using pattern matching (fib 0 = fib 1 = 1, same as the Prolog slide) *)
fun fib 0 = 1
  | fib 1 = 1
  | fib n = fib(n-1) + fib(n-2);
val _ = checkInt "fib 0" 1 (fib 0);
val _ = checkInt "fib 1" 1 (fib 1);
val _ = checkInt "fib 10" 89 (fib 10);
val _ = checkInt "fib 20" 10946 (fib 20);
val _ = checkAll "fib n = fib(n-1)+fib(n-2), n=2..20"
          (fn n => fib n = fib(n-1) + fib(n-2)) (List.tabulate(19, fn i => i+2));

(* add 5 to every element, without map and with map *)
fun add5 [] = []
  | add5 (x::xs) = (x+5) :: add5 xs;
fun add5map L = map (fn x => x + 5) L;
val _ = checkIL "add5 [1,2,3]" [6,7,8] (add5 [1,2,3]);
val _ = checkIL "add5 []" [] (add5 []);
val _ = checkIL "add5map [1,2,3]" [6,7,8] (add5map [1,2,3]);
val _ = checkIL "add5map [~5]" [0] (add5map [~5]);
val _ = checkAll "add5 = add5map on sample lists"
          (fn L => add5 L = add5map L) sampleLists;


(* ===== summary ===== *)
val _ = print ("\n=====\n"
               ^ "SML RESULTS: " ^ Int.toString (!passed) ^ " passed, "
               ^ Int.toString (!failed) ^ " failed\n"
               ^ "=====\n");
val _ = OS.Process.exit (if !failed = 0 then OS.Process.success
                         else OS.Process.failure);
