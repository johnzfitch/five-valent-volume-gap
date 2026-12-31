/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: evaluation of the two certificates by the kernel, the
programs. A polynomial with natural coefficients is stored as its value at a power of two.
-/
import ThreeSpin.ShellsCode

namespace LowerDegrees.Disk

open ThreeSpin.Sh

noncomputable section

/-- The loop of `dtab`: `n` further entries from the index `j`, `c = binom(2j, j)`. -/
def dloop (S n j c : Nat) (l : List Nat) (k : List Nat → Bool) : Bool :=
  Nat.rec (fun _ _ l k => k l)
    (fun _ ih j c l k =>
      fN (Nat.div (Nat.mul (Nat.mul S (Nat.succ (Nat.mul 2 j))) c) (Nat.pow 4 j)) fun d =>
      fN (Nat.div (Nat.mul c (Nat.add (Nat.mul 4 j) 2)) (Nat.succ j)) fun c => fN (Nat.succ j) fun j =>
        ih j c (d :: l) k) n j c l k

/-- `[D_n, …, D_0]`, `D_j = ⌊S d_j⌋`, `d_j = (2j + 1) binom(2j, j) / 4^j`. -/
def dtab (S n : Nat) (k : List Nat → Bool) : Bool := dloop S (Nat.succ n) 0 1 [] k

/-- `∑_{j < n} ⌊D_j E_j / q⌋ X^j` -/
def pk (X q n : Nat) (D E : List Nat) : Nat :=
  Nat.rec (fun _ _ => 0) (fun _ ih D E => List.rec 0 (fun d D _ => List.rec 0 (fun e E _ =>
    Nat.add (Nat.div (Nat.mul d e) q) (Nat.mul X (ih D E))) E) D) n D E

def drop' (n : Nat) (D : List Nat) : List Nat :=
  Nat.rec (fun D => D) (fun _ ih D => List.rec [] (fun _ D _ => ih D) D) n D

/-- `pk` in `n` blocks of length `c`; `Y = X^c`. -/
def pkb (X Y q c n : Nat) (D E : List Nat) : Nat :=
  Nat.rec (fun _ _ => 0) (fun _ ih D E => List.rec 0 (fun _ _ _ => 
    Nat.add (pk X q c D E) (Nat.mul Y (ih (drop' c D) (drop' c E)))) E) n D E

def rev' (D : List Nat) (acc : List Nat) : List Nat :=
  List.rec (fun acc => acc) (fun d _ ih acc => ih (d :: acc)) D acc

/-- `2 S (i + 1)(i + 2)` -/
def den (S i : Nat) : Nat := Nat.mul (Nat.mul 2 S) (Nat.mul (Nat.succ i) (Nat.succ (Nat.succ i)))

/-! ### The lower certificate -/

/-- the sum of the squares of the first `n` digits -/
def sqs (X n N acc : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (fun _ acc k => k acc) (fun _ ih N acc k =>
    fN (Nat.mod N X) fun d => fN (Nat.add acc (Nat.mul d d)) fun acc => fN (Nat.div N X) fun N => ih N acc k) n N acc k

/-- The rows `i, i - 1, …` (`n` of them); `E = [D_i, …, D_0]`, `o = 2 ∑_{j ≤ b} X^j`, `T` the reversed dual vector,
`Y = X^32`, `b < 224`. The answer is an upper bound of the sum of the rows. -/
def lowRows (X Y S o T b1 : Nat) (D : List Nat) (n i : Nat) (E : List Nat) (acc : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (fun _ _ acc k => k acc) (fun _ ih i E acc k =>
    fN (Nat.mul (Nat.add (pkb X Y (den S i) 32 7 D E) o) T) fun Q => sqs X b1 Q 0 fun s =>
    fN (Nat.add acc (Nat.mul (Nat.add (Nat.mul 2 i) 3) s)) fun acc => fN (Nat.pred i) fun i =>
      ih i (drop' 1 E) acc k) n i E acc k

/-- `∑_j a_j X^j` -/
def evl (X : Nat) (l : List Nat) : Nat := List.rec 0 (fun a _ ih => Nat.add a (Nat.mul X ih)) l

/-- The rows `i₁, i₁ - 1, …` contribute at most `c`. -/
def lowPiece (X S : Nat) (y : List Nat) (b n i c : Nat) : Bool :=
  fN X fun X => fN S fun S => fN (Nat.pow X 32) fun Y => fN (Nat.succ b) fun b1 =>
  fN (Nat.mul 2 (Nat.div (Nat.pow X b1) (Nat.pred X))) fun o => fN (evl X (rev' y [])) fun T =>
  dtab S b fun D => fLN (rev' D []) fun D => dtab S i fun E => lowRows X Y S o T b1 D n i E 0 fun a => Nat.ble a c

/-- The last term of the lower certificate: at most `c`. -/
def lowPen (X S : Nat) (y : List Nat) (b c : Nat) : Bool :=
  fN X fun X => fN S fun S => fN (Nat.succ b) fun b1 =>
  fN (Nat.div (Nat.pow X b1) (Nat.pred X)) fun o => fN (evl X (rev' y [])) fun T =>
  dtab S b fun D => fN (Nat.mul (Nat.add (evl X (rev' D [])) o) T) fun Q => sqs X b1 Q 0 fun s => Nat.ble s c

/-! ### The upper certificate -/

/-- The accumulators of the upper certificate. -/
structure Acc where
  F : Nat
  O : Nat
  Wl : Nat
  Wh : Nat
  Ml : Nat
  Mh : Nat

/-- `⌊2(3i³ + 6i² + 4 - 10i) T / ((2i + 1) H²)⌋` -/
def muT (T H i : Nat) : Nat :=
  Nat.div (Nat.mul (Nat.mul 2 (Nat.sub (Nat.add (Nat.add (Nat.mul 3 (Nat.pow i 3)) (Nat.mul 6 (Nat.pow i 2))) 4)
    (Nat.mul 10 i))) T) (Nat.mul (Nat.succ (Nat.mul 2 i)) (Nat.pow H 2))

/-- the entries `x_{i,l}`, `l ≤ H - i`, from the row -/
def rowR (X T H i P : Nat) : Nat := Nat.mod (Nat.div (Nat.mul P T) (Nat.pow X i)) (Nat.pow X (Nat.succ (Nat.sub H i)))

/-- The rows `i, i - 1, …` (`n` of them); `o = ∑_{j ≤ i} X^j`, `P₁ = X^{H + 1 - i}`. -/
def upRows (X Y S T Tt H : Nat) (D : List Nat) (n i : Nat) (E : List Nat) (o P1 : Nat) (A : Acc) (k : Acc → Bool) : Bool :=
  Nat.rec (fun _ _ _ _ A k => k A) (fun _ ih i E o P1 A k => Acc.rec (fun F O Wl Wh Ml Mh =>
    fN (pkb X Y (den S i) 32 41 D E) fun P => fN (Nat.add P (Nat.mul 2 o)) fun Q =>
    fN (Nat.add (Nat.mul 2 i) 3) fun c => fN (muT Tt H i) fun μ =>
    fN (Nat.add F P) fun F => fN (Nat.add O o) fun O =>
    fN (Nat.add Wl (Nat.mul c (Nat.mul P (rowR X T H i P)))) fun Wl =>
    fN (Nat.add Wh (Nat.mul c (Nat.mul Q (rowR X T H i Q)))) fun Wh =>
    fN (Nat.add Ml (Nat.mul (Nat.mul μ P1) P)) fun Ml => fN (Nat.add Mh (Nat.mul (Nat.mul (Nat.succ μ) P1) Q)) fun Mh =>
    fN (Nat.pred i) fun i => fN (Nat.div o X) fun o => fN (Nat.mul P1 X) fun P1 =>
      ih i (drop' 1 E) o P1 ⟨F, O, Wl, Wh, Ml, Mh⟩ k) A) n i E o P1 A k

/-- The final loop: `∑ t_n Wh_n` and the sum of the squares of the residuals. -/
def digs (X : Nat) (t : List Nat) (Pl Ph Nl Nh Wh V E : Nat) (k : Nat → Nat → Bool) : Bool :=
  List.rec (fun _ _ _ _ _ V E k => k V E) (fun a _ ih Pl Ph Nl Nh Wh V E k =>
    fN (Nat.add V (Nat.mul a (Nat.mod Wh X))) fun V =>
    fN (Nat.add (Nat.sub (Nat.mod Ph X) (Nat.mod Nl X)) (Nat.sub (Nat.mod Nh X) (Nat.mod Pl X))) fun e =>
    fN (Nat.add E (Nat.mul e e)) fun E =>
    fN (Nat.div Pl X) fun Pl => fN (Nat.div Ph X) fun Ph => fN (Nat.div Nl X) fun Nl => fN (Nat.div Nh X) fun Nh =>
    fN (Nat.div Wh X) fun Wh => ih Pl Ph Nl Nh Wh V E k) t Pl Ph Nl Nh Wh V E k

/-- `V ≤ v`, `E ≤ e` in the scale `S² Tt²`, resp. `S⁴ Tt²`. -/
def upAll (X S Tt H : Nat) (t : List Nat) (v e : Nat) : Bool :=
  fN X fun X => fN S fun S => fN Tt fun Tt => fN (Nat.pow X 32) fun Y => fN (evl X t) fun T =>
  dtab S (Nat.succ H) fun E => fLN (rev' E []) fun D =>
  fN (Nat.div (Nat.pow X (Nat.succ (Nat.succ H))) (Nat.pred X)) fun o =>
  fN (pkb X Y (den S (Nat.succ H)) 32 41 D E) fun P => fN (Nat.add P (Nat.mul 2 o)) fun Q =>
  fN (Nat.div (Nat.mul Tt (Nat.mul (Nat.mul 4 H) (Nat.add H 3))) (Nat.add (Nat.mul 2 H) 3)) fun c =>
  upRows X Y S T Tt H D (Nat.succ H) H (drop' 1 E) (Nat.div o X) X ⟨0, 0, 0, 0, 0, 0⟩ fun A =>
  Acc.rec (fun F O Wl Wh Ml Mh =>
    fN (Nat.mul S (Nat.add (Nat.mul Tt F) (Nat.mul c P))) fun Pl =>
    fN (Nat.mul S (Nat.add (Nat.mul Tt (Nat.add F (Nat.mul 2 O))) (Nat.mul (Nat.succ c) Q))) fun Ph =>
    fN (Nat.add Wl (Nat.mul S Ml)) fun Nl => fN (Nat.add Wh (Nat.mul S Mh)) fun Nh =>
    digs X t Pl Ph Nl Nh Wh 0 0 fun V E => cond (Nat.ble V v) (Nat.ble E e) false) A

end
end LowerDegrees.Disk
