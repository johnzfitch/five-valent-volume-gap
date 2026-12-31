/-
"Square-root growth in the five-spin crossover", Section 9: the program that evaluates the two norms of the trial function
on one cell. A polynomial in the local variable `x ∈ [0, 1]` is the list of its integer coefficients, a half-odd
trigonometric series is the list of its coefficients.
-/
import ThreeSpin.ShellsCode

namespace SquareRootGrowth.Cert

open ThreeSpin.Sh

noncomputable section

/-- addition, multiplication and negation of integers by the arithmetic of `Nat` only; the results are evaluated -/
def pos (n : Nat) : Int := fN n Int.ofNat
def isub (a b : Nat) : Int :=
  cond (Nat.ble b a) (pos (Nat.sub a b)) (fN (Nat.pred (Nat.sub b a)) Int.negSucc)
def iadd (a b : Int) : Int :=
  Int.rec (fun a => Int.rec (fun b => pos (Nat.add a b)) (fun b => isub a (Nat.succ b)) b)
    (fun a => Int.rec (fun b => isub b (Nat.succ a)) (fun b => fN (Nat.succ (Nat.add a b)) Int.negSucc) b) a
def ineg (a : Int) : Int := Int.rec (fun a => isub 0 a) (fun a => pos (Nat.succ a)) a
def imul (a b : Int) : Int :=
  Int.rec (fun a => Int.rec (fun b => pos (Nat.mul a b)) (fun b => isub 0 (Nat.mul a (Nat.succ b))) b)
    (fun a => Int.rec (fun b => isub 0 (Nat.mul (Nat.succ a) b))
      (fun b => pos (Nat.mul (Nat.succ a) (Nat.succ b))) b) a
/-- `a ≤ b` -/
def ile (a b : Int) : Bool := Int.rec (fun _ => true) (fun _ => false) (iadd b (ineg a))

abbrev P := List Int

def padd (p q : P) : P := List.rec (fun q => q) (fun a p ih q => List.rec (a :: p) (fun b q _ => iadd a b :: ih q) q) p q
def psc (c : Int) (p : P) : P := List.rec [] (fun a _ ih => imul c a :: ih) p
def pmul (p q : P) : P := List.rec [] (fun a _ ih => fL ih fun r => padd (psc a q) (Int.ofNat 0 :: r)) p
/-- `x p'` for the coefficients from the index `k` on -/
def pxd (p : P) : Nat → P := List.rec (fun _ => []) (fun a _ ih k => imul (Int.ofNat k) a :: ih (Nat.succ k)) p
/-- `p'` -/
def pder (p : P) : P := List.rec [] (fun _ p _ => pxd p 1) p
def hd (L : List P) : P := List.rec [] (fun a _ _ => a) L

/-- force a list of polynomials -/
def fLL {α : Type} (L : List P) : (List P → α) → α :=
  List.rec (fun k => k []) (fun p _ ih k => fL p fun p => ih fun L => k (p :: L)) L

/-- `α L_j + β (L_{j-1} + L_{j+1})` -/
def hop (α β : P) (L : List P) : P → List P :=
  List.rec (fun pr => [pmul β pr]) (fun a L ih pr => padd (pmul α a) (pmul β (padd pr (hd L))) :: ih a) L
/-- `L_{j+1} - L_{j-1}` -/
def sop (L : List P) : P → List P :=
  List.rec (fun pr => [psc (Int.negSucc 0) pr]) (fun a L ih pr => padd (hd L) (psc (Int.negSucc 0) pr) :: ih a) L
def neg1 (L : List P) : P := psc (Int.negSucc 0) (hd L)
/-- `γ p_j + δ q_j` -/
def madd (γ δ : P) (L : List P) : List P → List P :=
  List.rec (fun M => List.rec [] (fun b _ ih => pmul δ b :: ih) M)
    (fun a L ih M => List.rec (pmul γ a :: ih []) (fun b M _ => padd (pmul γ a) (pmul δ b) :: ih M) M) L
/-- `(2j + 1)(ε f_j + Z' f_j')` -/
def wop (ε ζ : P) (L : List P) : Nat → List P :=
  List.rec (fun _ => []) (fun a _ ih j => psc (Int.ofNat j) (padd (pmul ε a) (pmul ζ (pder a))) :: ih (Nat.add j 2)) L
/-- the sum of the squares -/
def sqs (L : List P) : P → (P → Bool) → Bool :=
  List.rec (fun acc k => k acc) (fun a _ ih acc k => fL (pmul a a) fun q => fL (padd acc q) fun acc => ih acc k) L
/-- `∑ p_i l / (k + i)`; `false` if a division is not exact -/
def itg (l : Nat) (p : P) : Nat → Int → (Int → Bool) → Bool :=
  List.rec (fun _ acc k => k acc) (fun a _ ih i acc k => cond (Nat.beq (Nat.mod l i) 0)
    (fI (iadd acc (imul a (Int.ofNat (Nat.div l i)))) fun acc => ih (Nat.succ i) acc k) false) p

/-- The cell `Z = a + h x`, `Z = U e^{-s}`: `M ≤ l ∫ Z⁵ ∑ f_j²` and `l ∫ Z ∑ g_j² ≤ K`. -/
def cell (U a h l : Nat) (M K : Int) (u : List P) : Bool :=
  fN U fun U => fN a fun a => fN h fun h => fN l fun l => fLL u fun u =>
  fL [Int.ofNat a, Int.ofNat h] fun Z => fL (pmul Z Z) fun Z2 => fL (pmul Z2 Z) fun Z3 => fL (pmul Z2 Z3) fun Z5 =>
  fI (Int.ofNat (Nat.mul U U)) fun U2 =>
  fL (padd [U2] Z2) fun α => fL (psc (ineg (Int.ofNat U)) Z) fun β =>
  fLL (hop α β u (neg1 u)) fun f1 => fLL (hop α β f1 (neg1 f1)) fun f =>
  fL (psc (Int.ofNat (Nat.mul 2 U)) Z) fun γ => fLL (hop γ α f (neg1 f)) fun w0 =>
  fL (psc (Int.ofNat (Nat.mul 4 (Nat.pow U 3))) Z3) fun δ => fLL (madd [1] δ w0 u) fun w =>
  fLL (sop w (neg1 w)) fun s => fLL (wop [Int.ofNat (Nat.mul 3 h)] Z f 1) fun d =>
  fL (psc (Int.ofNat h) (padd [U2] (psc (Int.negSucc 0) Z2))) fun κ => fL (psc (imul (Int.negSucc 7) U2) Z2) fun ν =>
  fLL (madd κ ν s d) fun g =>
  sqs f [] fun m => sqs g [] fun c =>
  itg l (pmul Z5 m) 1 0 fun m => itg l (pmul Z c) 1 0 fun c => cond (ile M m) (ile c K) false

/-! ### The joins -/

/-- `a = b` -/
def ieq (a b : Int) : Bool := Int.rec (fun n => Nat.beq n 0) (fun _ => false) (iadd a (ineg b))
/-- the value at `1` and at `0` -/
def sm (p : P) : Int := List.rec (Int.ofNat 0) (fun a _ ih => iadd a ih) p
def h0 (p : P) : Int := List.rec (Int.ofNat 0) (fun a _ _ => a) p

/-- value and two derivatives of `p` at the end of a cell of length `h'` and of `q` at the start of one of length `h` -/
def j1 (h' h : Nat) (p q : P) : Bool :=
  cond (ieq (sm p) (h0 q)) (fL (pder p) fun p => fL (pder q) fun q =>
    cond (ieq (imul (Int.ofNat h) (sm p)) (imul (Int.ofNat h') (h0 q)))
      (ieq (imul (Int.ofNat (Nat.mul h h)) (sm (pder p))) (imul (Int.ofNat (Nat.mul h' h')) (h0 (pder q)))) false) false

/-- all modes -/
def jn (h' h : Nat) (L : List P) : List P → Bool :=
  List.rec (fun M => List.rec true (fun q _ ih => cond (j1 h' h [] q) ih false) M)
    (fun p L ih M => List.rec (cond (j1 h' h p []) (ih []) false) (fun q M _ => cond (j1 h' h p q) (ih M) false) M) L

/-- the condition at the right end of the last cell -/
def jz (L : List P) : Bool := List.rec true (fun p _ ih => cond (ieq (sm p) (Int.ofNat 0)) ih false) L

end
end SquareRootGrowth.Cert
