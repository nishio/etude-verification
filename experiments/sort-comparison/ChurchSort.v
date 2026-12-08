(* Functions and dependent products, written in modern Rocq syntax. *)
Notation "A -> B" := (forall _ : A, B) (at level 99, right associativity).

Definition N := forall X : Prop, (X -> X) -> X -> X.
Definition zero : N := fun X step base => base.
Definition succ (n : N) : N := fun X step base => step (n X step base).
Definition one := succ zero.
Definition three := succ (succ one).

Definition B := forall X : Prop, X -> X -> X.
Definition yes : B := fun X t f => t.
Definition no : B := fun X t f => f.
Definition neg (b : B) : B := b B no yes.
Definition both (a b : B) : B := a B b no.

(* A fold can carry two results at once. *)
Definition Pair (A D : Prop) := forall X : Prop, (A -> D -> X) -> X.
Definition pair (A D : Prop) (a : A) (d : D) : Pair A D :=
  fun X k => k a d.
Definition fstC (A D : Prop) (p : Pair A D) : A := p A (fun a d => a).
Definition sndC (A D : Prop) (p : Pair A D) : D := p D (fun a d => d).
Definition predC (n : N) : N :=
  fstC N N (n (Pair N N)
    (fun p => let k := sndC N N p in pair N N k (succ k))
    (pair N N zero zero)).
Definition isZero (n : N) : B := n B (fun _ => no) yes.
Definition leC (x y : N) : B := isZero (y N predC x).
Definition ltC (x y : N) : B := neg (leC y x).
Definition eqC (x y : N) : B := both (leC x y) (leC y x).

Definition L := forall X : Prop, (N -> X -> X) -> X -> X.
Definition nilC : L := fun X step base => base.
Definition consC (x : N) (xs : L) : L :=
  fun X step base => step x (xs X step base).
Definition appendC (xs ys : L) : L := xs L consC ys.
Definition keep (p : N -> B) (xs : L) : L :=
  xs L (fun x acc => p x L (consC x acc) acc) nilC.
Definition sizeC (xs : L) : N := xs N (fun _ n => succ n) zero.

(* Recover the head and tail by folding, keeping the rebuilt suffix. *)
Definition caseL (xs empty : L) (onCons : N -> L -> L) : L :=
  sndC L L (xs (Pair L L)
    (fun x p => let tail := fstC L L p in
       pair L L (consC x tail) (onCons x tail))
    (pair L L nilC empty)).
Definition splitSort (rec : L -> L) (xs : L) : L :=
  caseL xs nilC (fun pivot rest =>
    let small := fun x => ltC x pivot in
    appendC (rec (keep small rest))
            (consC pivot (rec (keep (fun x => neg (small x)) rest)))).
Definition quickC (xs : L) : L :=
  sizeC xs (L -> L) splitSort (fun _ => nilC) xs.

Definition countC (k : N) (xs : L) : N :=
  xs N (fun x n => eqC x k N (succ n) n) zero.
Definition orderedC (xs : L) : B :=
  xs (N -> B) (fun x next lower => both (leC lower x) (next x))
     (fun _ => yes) zero.
Definition EqualC (A : Prop) (a b : A) := forall P : A -> Prop, P a -> P b.
Definition reflC (A : Prop) (a : A) : EqualC A a a := fun P h => h.
Definition CountsOK (s : L -> L) :=
  forall (xs : L) (k : N), EqualC N (countC k (s xs)) (countC k xs).
Definition OrderOK (s : L -> L) :=
  forall xs : L, EqualC B (orderedC (s xs)) yes.

Definition input := consC three (consC one (consC three nilC)).
Definition expected := consC one (consC three (consC three nilC)).
Definition runOK : EqualC L (quickC input) expected := reflC L expected.
Definition runOrdered : EqualC B (orderedC (quickC input)) yes := reflC B yes.
Definition runCount : EqualC N (countC three (quickC input)) (succ one) :=
  reflC N (succ one).
Definition keepAll : CountsOK (fun xs => xs) := fun xs k => reflC N (countC k xs).

Definition ListInduction :=
  forall P : L -> Prop, P nilC ->
    (forall (x : N) (xs : L), P xs -> P (consC x xs)) ->
    forall xs : L, P xs.

(* Carry the finite construction as an explicit hypothesis. *)
Definition Built (xs : L) :=
  forall P : L -> Prop, P nilC ->
    (forall (x : N) (ys : L), P ys -> P (consC x ys)) -> P xs.
Definition builtNil : Built nilC := fun P base step => base.
Definition builtCons (x : N) (xs : L) (h : Built xs) : Built (consC x xs) :=
  fun P base step => step x xs (h P base step).
