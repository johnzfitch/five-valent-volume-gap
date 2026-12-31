/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the integer checker of the polynomial
test and of the row test. The definitions use recursors and the arithmetic of `Nat`, so that the kernel
evaluates them fast (about 0.2 s for a triple). `fN`, `fI`, `fLN`, `fL` only force the evaluation of an argument.
-/
import Mathlib.Data.Nat.Notation

namespace ThreeSpin.Sh

noncomputable section

def fN {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
def fI {α : Type} (z : Int) (k : Int → α) : α :=
  Int.rec (fun n => fN n fun n => k (Int.ofNat n)) (fun n => fN n fun n => k (Int.negSucc n)) z
def fLN {α : Type} (l : List Nat) : (List Nat → α) → α :=
  List.rec (fun k => k []) (fun x _ ih k => fN x fun x => ih fun xs => k (x :: xs)) l
def fL {α : Type} (l : List Int) : (List Int → α) → α :=
  List.rec (fun k => k []) (fun x _ ih k => fI x fun x => ih fun xs => k (x :: xs)) l

def sq (q : Int) : Nat := Int.rec (fun n => Nat.mul n n) (fun n => Nat.mul (Nat.succ n) (Nat.succ n)) q
def nrm (ws : List Nat) : List Int → Nat :=
  List.rec (fun _ => 0) (fun w _ ih qs => List.casesOn qs 0 fun q qs => Nat.add (Nat.mul w (sq q)) (ih qs)) ws
/-- e*q - f*p -/
def comb2 (e f : Nat) (q p : Int) : Int :=
  Int.rec (fun q => Int.rec (fun p => Int.subNatNat (Nat.mul e q) (Nat.mul f p))
      (fun p => Int.ofNat (Nat.add (Nat.mul e q) (Nat.mul f (Nat.succ p)))) p)
    (fun q => Int.rec (fun p => Int.negOfNat (Nat.add (Nat.mul e (Nat.succ q)) (Nat.mul f p)))
      (fun p => Int.subNatNat (Nat.mul f (Nat.succ p)) (Nat.mul e (Nat.succ q))) p) q
def stepL (e f : Nat) (xs : List Nat) : List Int → List Int → List Int :=
  List.rec (fun _ _ => []) (fun x _ ih qs ps => List.casesOn qs [] fun q qs => List.casesOn ps [] fun p ps =>
    List.cons (comb2 (Nat.mul e x) f q p) (ih qs ps)) xs
def chain (xs W : List Nat) (n : Nat) : List Int → List Int → Nat → Nat → List (Nat × Nat) :=
  Nat.rec (fun _ _ _ _ => []) (fun _ ih p q e H0 =>
    fN (nrm W q) fun H => fN (Nat.mul (Nat.mul e e) H0) fun G => fN (Nat.gcd H G) fun g =>
    fN (Nat.div H g) fun wn => fN (Nat.div G g) fun wd => fN (Nat.gcd wd e) fun gg =>
    fN (Nat.div wd gg) fun e' => fN (Nat.mul wn (Nat.div e gg)) fun f =>
    fL (stepL e' f xs q p) fun s => List.cons (wn, wd) (ih q s e' H)) n
def ones (xs : List Nat) : List Int := List.map (fun _ => Int.ofNat 1) xs
def links (xs W : List Nat) (n : Nat) : List (Nat × Nat) :=
  chain xs W n (ones xs) (List.map Int.ofNat xs) 1 (nrm W (ones xs))

def half (b : Nat) : List Nat := (List.range (b / 2 + 1)).map fun i => b % 2 + 2 * i
def rWn (b x m : Nat) : Nat := Nat.rec 1 (fun m r => Nat.mul r (Nat.sub (Nat.pow (Nat.add b (Nat.mul 2 (Nat.succ m))) 2) (Nat.mul x x))) m
def dbl (x w : Nat) : Nat := Nat.rec w (fun _ _ => Nat.mul 2 w) x
def fact (n : Nat) : Nat := Nat.rec 1 (fun n r => Nat.mul (Nat.succ n) r) n
def chz (a k : Nat) : Nat := fact a / (fact k * fact (a - k))


def hd (l : List Nat) : Nat := List.rec 0 (fun x _ _ => x) l
def tl (l : List Nat) : List Nat := List.rec [] (fun _ xs _ => xs) l
def lastL (l : List Nat) : Nat → Nat := List.rec (fun d => d) (fun x _ ih _ => ih x) l
def sumN (l : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add x ih) l
def vv (a j : Nat) : Nat := Nat.mul j (Nat.sub (Nat.succ a) j)
def gcdL (l : List Nat) : Nat → Nat := List.rec (fun g => g) (fun x _ ih g => ih (Nat.gcd x g)) l
def divL (g : Nat) (l : List Nat) : List Nat := List.rec [] (fun x _ ih => List.cons (Nat.div x g) ih) l

/-- forward pass; `P` previous tail, `K` current tail, as differences of naturals -/
def pass (a A B c U wd : Nat) (Z2 : List Nat) : List Nat → List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → Nat → (List Nat → Bool) → Bool :=
  List.rec
    (fun Z1 _ _ uu j Pp Pn Kp Kn k =>
      fN (Nat.add (Nat.mul (Nat.mul (vv a j) U) (Nat.mul (hd Z1) A)) (Nat.mul (hd uu) Pp)) fun p =>
      fN (Nat.mul (hd uu) Pn) fun n =>
      cond (Nat.beq Kp Kn) (cond (Nat.ble n p) (fN (Nat.mul wd (Nat.sub p n)) fun o => k (List.cons o [])) false) false)
    (fun z2 _ ih Z1 Cp Cn uu j Pp Pn Kp Kn k =>
      fN (Nat.mul (hd Z1) A) fun za => fN (Nat.mul (vv a j) U) fun vU => fN (hd uu) fun u =>
      fN (Nat.add (Nat.mul vU (Nat.add za Kn)) (Nat.mul u Pp)) fun p =>
      fN (Nat.add (Nat.mul vU Kp) (Nat.mul u Pn)) fun n =>
      cond (Nat.ble n p) (
      fN (Nat.mul wd (Nat.sub p n)) fun o =>
      fN (Nat.add Kp (Nat.add (Nat.mul z2 B) (Nat.mul (hd Cn) c))) fun Kp' =>
      fN (Nat.add Kn (Nat.add za (Nat.mul (hd Cp) c))) fun Kn' =>
      ih (tl Z1) (tl Cp) (tl Cn) (tl uu) (Nat.pred j) Kp Kn Kp' Kn' (fun l => k (List.cons o l))) false) Z2

/-- the pass for the auxiliary list -/
def passC (a U Cd : Nat) (Cp : List Nat) : List Nat → List Nat → Nat → Nat → Nat → Nat → (List Nat → List Nat → Bool) → Bool :=
  List.rec
    (fun _ uu j P Kp Kn k =>
      fN (Nat.mul (Nat.mul (vv a j) U) Cd) fun p => fN (Nat.mul (hd uu) P) fun n =>
      cond (Nat.beq Kp (Nat.add Kn Cd)) (fN (Nat.sub p n) fun x => fN (Nat.sub n p) fun y => k (List.cons x []) (List.cons y [])) false)
    (fun cp _ ih Cn uu j P Kp Kn k =>
      cond (Nat.ble Kn Kp) (
      fN (Nat.sub Kp Kn) fun K =>
      fN (Nat.mul (Nat.mul (vv a j) U) K) fun p => fN (Nat.mul (hd uu) P) fun n =>
      fN (Nat.sub p n) fun x => fN (Nat.sub n p) fun y =>
      fN (Nat.add Kp cp) fun Kp' => fN (Nat.add Kn (hd Cn)) fun Kn' =>
      ih (tl Cn) (tl uu) (Nat.pred j) K Kp' Kn' (fun l l' => k (List.cons x l) (List.cons y l'))) false) Cp

/-- the energy test -/
def ener (a U R L : Nat) (Z : List Nat) : List Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  List.rec
    (fun _ _ _ A S _ => Nat.ble (Nat.pow A 4) (Nat.mul (Nat.pow (Nat.mul S L) 4) R))
    (fun z _ ih uu j mi A S B =>
      fN (hd uu) fun u => fN (Nat.mul z B) fun zB =>
      fN (Nat.add (Nat.mul A u) (Nat.mul (Nat.mul mi (Nat.succ mi)) (Nat.mul z zB))) fun A =>
      fN (Nat.add (Nat.mul S u) zB) fun S =>
      fN (Nat.mul B (Nat.mul (vv a j) U)) fun B => ih (tl uu) (Nat.pred j) (Nat.succ mi) A S B) Z

/-- reduce the new list with the denominator `wn * (M * U)`, and test it -/
def finL (a m U R : Nat) (uu : List Nat) (r wn M : Nat) (l : List Nat) (cont : List Nat → Nat → Bool) : Bool :=
  fN (Nat.mul wn (Nat.mul M U)) fun L => fN (gcdL l L) fun g => fLN (divL g l) fun Z => fN (Nat.div L g) fun L =>
  cond (Nat.ble 1 L) (cond (ener a U R L Z uu r m 0 0 1) (cont Z L) false) false

/-- the step to an even degree `r` -/
def stepE (a m U R : Nat) (uu : List Nat) (wn wd r : Nat) (Z1 : List Nat) (L1 : Nat) (Z2 : List Nat) (L2 : Nat)
    (cont : List Nat → Nat → Bool) : Bool :=
  fN (Nat.gcd L1 L2) fun g => fN (Nat.div L2 g) fun A => fN (Nat.div L1 g) fun B =>
  pass a A B 0 U wd Z2 Z1 [] [] uu r 0 0 (Nat.mul A (sumN Z1)) (Nat.mul B (sumN Z2)) fun l =>
  finL a m U R uu r wn (Nat.mul L1 A) l cont

/-- the step to an odd degree `r`, with the auxiliary list `(Cp - Cn) / Cd` -/
def stepO (a m U R : Nat) (uu : List Nat) (wn wd r : Nat) (Z1 : List Nat) (L1 : Nat) (Z2 : List Nat) (L2 : Nat)
    (Cp Cn : List Nat) (Cd u : Nat) (cont : List Nat → List Nat → Nat → List Nat → Nat → Bool) : Bool :=
  fN (Nat.gcd L1 L2) fun g => fN (Nat.div L2 g) fun A => fN (Nat.div L1 g) fun B =>
  passC a U Cd Cp Cn uu (Nat.sub r 2) 0 (Nat.add Cd (sumN Cn)) (sumN Cp) fun p n =>
  fN (Nat.mul u Cd) fun D => fN (gcdL p (gcdL n D)) fun g =>
  fLN (divL g p) fun Cp => fLN (divL g n) fun Cn => fN (Nat.div D g) fun Cd =>
  fN (Nat.mul (lastL Z1 0) A) fun c =>
  fN (Nat.mul A Cd) fun A' => fN (Nat.mul B Cd) fun B' => fN (Nat.sub (sumN Z1) (lastL Z1 0)) fun s1 =>
  pass a A' B' c U wd Z2 Z1 Cp Cn uu r 0 0 (Nat.add (Nat.mul A' s1) (Nat.mul c (sumN Cp)))
    (Nat.add (Nat.mul B' (sumN Z2)) (Nat.mul c (sumN Cn))) fun l =>
  finL a m U R uu r wn (Nat.mul L1 A') l (cont Cp Cn Cd)

def mainL (a m U R : Nat) (uu : List Nat) (ws : List (Nat × Nat)) :
    Nat → Nat → List Nat → Nat → List Nat → Nat → List Nat → List Nat → Nat → List Nat → Bool :=
  List.rec (fun _ _ _ _ _ _ _ _ _ _ => true) (fun w _ ih par r Z1 L1 Z2 L2 Cp Cn Cd us =>
    Nat.casesOn par
      (stepE a m U R uu w.1 w.2 r Z1 L1 Z2 L2 fun Z L => ih 1 (Nat.succ r) Z L Z1 L1 Cp Cn Cd us)
      (fun _ => stepO a m U R uu w.1 w.2 r Z1 L1 Z2 L2 Cp Cn Cd (hd us) fun Cp Cn Cd Z L =>
        ih 0 (Nat.succ r) Z L Z1 L1 Cp Cn Cd (tl us))) ws

def mulLN (l : List Nat) : List Nat → List Nat :=
  List.rec (fun _ => []) (fun x _ ih ys => List.rec [] (fun y ys _ => List.cons (Nat.mul x y) (ih ys)) ys) l
def lcmL (l : List Nat) : Nat := List.rec 1 (fun x _ ih => Nat.mul x (Nat.div ih (Nat.gcd x ih))) l
def udn (m i : Nat) : Nat := Nat.sub (Nat.mul 4 (Nat.pow (Nat.add i m) 2)) 1
def unn (b m i : Nat) : Nat := Nat.mul (Nat.mul i (Nat.add i (Nat.mul 2 m))) (Nat.sub (Nat.pow (Nat.succ (Nat.add b m)) 2) (Nat.pow (Nat.add i m) 2))
def zList (a : Nat) : List Nat := (half a).map fun x => dbl x (chz a ((a + x) / 2))
def wList (b m : Nat) : List Nat := (half b).map fun x => rWn b x m

/-- the links of `Z` are `j (a + 1 - j)` -/
def chkY (a : Nat) (l : List (Nat × Nat)) : Nat → Bool :=
  List.rec (fun _ => true) (fun w _ ih j =>
    cond (Nat.ble 1 w.1) (cond (Nat.beq w.1 (Nat.mul w.2 (vv a j))) (ih (Nat.succ j)) false) false) l
/-- the links of `W` have the closed form `unn / udn` -/
def chkP (b m : Nat) (l : List (Nat × Nat)) : Nat → Bool :=
  List.rec (fun _ => true) (fun w _ ih j =>
    cond (Nat.ble 1 w.1) (cond (Nat.beq (Nat.mul w.1 (udn m j)) (Nat.mul w.2 (unn b m j))) (ih (Nat.succ j)) false) false) l

/-- all the lists of the degrees `r ≤ a` for one triple -/
def check (a : Nat) (xa Zl : List Nat) (b m : Nat) : Bool :=
  fLN (wList b m) fun W =>
  fLN (half b) fun xb =>
  fLN (mulLN W (List.map (fun x => dbl x 1) xb)) fun Wb =>
  cond (chkP b m (links xb Wb (a / 2)) 1) (
  fN (sumN Wb) fun h0 =>
  fN (sumN Zl) fun g0 =>
  fLN (mulLN W Zl) fun D =>
  fN (sumN D) fun d0 =>
  fN (lcmL ((List.range (a / 2)).map fun i => udn m (i + 1))) fun U =>
  fLN (List.cons 0 ((List.range (a / 2)).map fun i => Nat.mul (Nat.div U (udn m (i + 1))) (unn b m (i + 1)))) fun uu =>
  fN (Nat.mul (Nat.pow (Nat.mul m (Nat.succ (Nat.add b m))) 5) (Nat.pow m 2)) fun R =>
  fN (Nat.gcd (Nat.mul h0 g0) d0) fun g =>
  fN (Nat.div (Nat.mul h0 g0) g) fun z0 => fN (Nat.div d0 g) fun L0 =>
  cond (Nat.ble 1 L0) (cond (ener a U R L0 [z0] uu 0 m 0 0 1)
  (List.casesOn (links xa D a) false fun w ws => Prod.casesOn w fun wn wd =>
    fN (Nat.mul (Nat.mul z0 a) wd) fun z1 => fN (Nat.mul L0 wn) fun L1 =>
    fN (Nat.gcd z1 L1) fun g => fN (Nat.div z1 g) fun z1 => fN (Nat.div L1 g) fun L1 =>
    cond (Nat.ble 1 L1) (cond (ener a U R L1 [z1] uu 1 m 0 0 1)
      (mainL a m U R uu ws 0 2 [z1] L1 [z0] L0 [] [] 1 (tl uu)) false) false) false) false) false
def checkA (a : Nat) (l : List (Nat × Nat)) : Bool :=
  fLN (half a) fun xa => fLN (zList a) fun Zl =>
  cond (chkY a (links xa Zl a) 1) (l.all fun p => check a xa Zl p.1 p.2) false

/-! ### The row test -/

def dotN (l : List Nat) : List Nat → Nat :=
  List.rec (fun _ => 0) (fun x _ ih ys => List.rec 0 (fun y ys _ => Nat.add (Nat.mul x y) (ih ys)) ys) l
/-- `⌊2^64 / k^2⌋ + 1`, and `0` for `k = 0` -/
def inv (k : Nat) : Nat := Nat.rec 0 (fun k _ => Nat.succ (Nat.div (Nat.pow 2 64) (Nat.mul (Nat.succ k) (Nat.succ k)))) k
def absd (i j : Nat) : Nat := Nat.add (Nat.sub i j) (Nat.sub j i)
/-- `n` rows, from the row `j` down; `iv` is the list of the reciprocals from the row `j` on -/
def rows (W : List Nat) (T : Nat) (n : Nat) : List Nat → List Nat → Bool :=
  Nat.rec (fun _ _ => true) (fun _ ih iv Ws => fN (hd Ws) fun w =>
    cond (Nat.blt (Nat.mul 25 (Nat.add (dotN W iv) (Nat.mul (Nat.pow 2 64) w))) (Nat.mul T w)) (ih (tl iv) (tl Ws)) false) n
end
end ThreeSpin.Sh
