/-
"The Spectrum on the Half-Strip", Section "A convergent family of upper bounds": the program that evaluates the two norms of a large trial
function on one cell. It computes the same series as `SquareRootGrowth.Cert.cell`, but a polynomial `∑ p_k x^k` is packed
into the one integer `∑ p_k b^k`, `b = 2^(w+1)`, so that a product of polynomials is one product of integers. The two sums of
squares are unpacked at the end. A bound for the coefficients shows that nothing overlaps.
-/
import SquareRootGrowth.CertCode

namespace HalfStrip.Number

open ThreeSpin.Sh SquareRootGrowth.Cert

noncomputable section

/-- the value at `b` -/
def ev (b : Int) (p : P) : Int := List.rec (Int.ofNat 0) (fun a _ ih => iadd a (imul b ih)) p
def evs (b : Int) (L : List P) : List Int := List.rec [] (fun p _ ih => ev b p :: ih) L
def ders (L : List P) : List P := List.rec [] (fun p _ ih => pder p :: ih) L

/-! ### Series with packed coefficients -/

def phd (L : List Int) : Int := List.rec (Int.ofNat 0) (fun a _ _ => a) L
/-- `α L_j + β (L_{j-1} + L_{j+1})` -/
def phop (α β : Int) (L : List Int) : Int → List Int :=
  List.rec (fun pr => [imul β pr]) (fun a L ih pr => iadd (imul α a) (imul β (iadd pr (phd L))) :: ih a) L
/-- the same with the reflection at the bottom -/
def phop' (α β : Int) (L : List Int) : List Int := phop α β L (ineg (phd L))
/-- `L_{j+1} - L_{j-1}` -/
def psop (L : List Int) : Int → List Int :=
  List.rec (fun pr => [ineg pr]) (fun a L ih pr => iadd (phd L) (ineg pr) :: ih a) L
/-- `γ p_j + δ q_j` -/
def pmadd (γ δ : Int) (L : List Int) : List Int → List Int :=
  List.rec (fun M => List.rec [] (fun b _ ih => imul δ b :: ih) M)
    (fun a _ ih M => List.rec (imul γ a :: ih []) (fun b M _ => iadd (imul γ a) (imul δ b) :: ih M) M) L
/-- `(2j + 1) p_j` -/
def pfr (L : List Int) : Nat → List Int :=
  List.rec (fun _ => []) (fun a _ ih j => imul (Int.ofNat j) a :: ih (Nat.add j 2)) L
/-- the sum of the squares -/
def psq (L : List Int) : Int := List.rec (Int.ofNat 0) (fun a _ ih => iadd (imul a a) ih) L

/-! ### Bounds and digits -/

def nab (a : Int) : Nat := Int.rec (fun a => a) (fun a => Nat.succ a) a
/-- the sum of the absolute values -/
def n1 (p : P) : Nat := List.rec 0 (fun a _ ih => Nat.add (nab a) ih) p
def nn (L : List P) : Nat := List.rec 0 (fun p _ ih => Nat.add (n1 p) ih) L
/-- the bound for `hop` -/
def bh (a b n : Nat) : Nat := Nat.mul (Nat.add a (Nat.mul 3 b)) n

/-- `∑_{i < K} H b^i` -/
def ofs (H B K : Nat) : Nat := Nat.rec 0 (fun _ ih => Nat.add H (Nat.mul B ih)) K
/-- the digits of `s` from `-H` to `H - 1`, after `ofs` was added -/
def dgs (H B K : Nat) : Nat → List Int :=
  Nat.rec (fun _ => []) (fun _ ih s => isub (Nat.mod s B) H :: fN (Nat.div s B) ih) K
def dg (H B K : Nat) (s : Int) : List Int := fN (Nat.add (nab s) (ofs H B K)) (dgs H B K)
/-- all coefficients are below `H` -/
def lt1 (H : Nat) (p : P) : Bool := List.rec true (fun a _ ih => cond (Nat.ble (Nat.succ (nab a)) H) ih false) p
/-- `q` is the polynomial with the value `s` at `b`, and `n` bounds what it has to be compared with -/
def okq (H : Nat) (b : Int) (q : P) (s : Int) (n : Nat) : Bool :=
  cond (ieq (ev b q) s) (cond (lt1 H q) (Nat.ble (Nat.succ (Nat.mul n n)) H) false) false

/-- The cell `Z = a + h x`, `Z = U e^{-s}`: `M ≤ l ∫ Z⁵ ∑ f_j²` and `l ∫ Z ∑ g_j² ≤ K`; `w` is the length of the digits, `k`
and `k'` are the numbers of coefficients of the two sums. -/
def pcell (U a h l w k k' : Nat) (M K : Int) (u : List P) : Bool :=
  fN U fun U => fN a fun a => fN h fun h => fN l fun l => fLL u fun u => fLL (ders u) fun ud =>
  fN (Nat.pow 2 w) fun H => fN (Nat.mul 2 H) fun B => fI (Int.ofNat B) fun b =>
  fL [Int.ofNat a, Int.ofNat h] fun Z => fL (pmul Z Z) fun Z2 => fL (pmul Z2 Z) fun Z3 => fL (pmul Z2 Z3) fun Z5 =>
  fI (Int.ofNat (Nat.mul U U)) fun U2 =>
  fL (padd [U2] Z2) fun α => fL (psc (ineg (Int.ofNat U)) Z) fun β => fL (pder α) fun α' => fL (pder β) fun β' =>
  fL (psc (Int.ofNat (Nat.mul 2 U)) Z) fun γ => fL (psc (Int.ofNat (Nat.mul 4 (Nat.pow U 3))) Z3) fun δ =>
  fL (psc (Int.ofNat h) (padd [U2] (psc (Int.negSucc 0) Z2))) fun κ => fL (psc (imul (Int.negSucc 7) U2) Z2) fun ν =>
  fI (ev b α) fun pα => fI (ev b β) fun pβ => fI (ev b α') fun pα' => fI (ev b β') fun pβ' =>
  fL (evs b u) fun v => fL (evs b ud) fun vd =>
  fL (phop' pα pβ v) fun f1 => fL (phop' pα pβ f1) fun f =>
  fL (pmadd (Int.ofNat 1) (Int.ofNat 1) (phop' pα' pβ' v) (phop' pα pβ vd)) fun d1 =>
  fL (pmadd (Int.ofNat 1) (Int.ofNat 1) (phop' pα' pβ' f1) (phop' pα pβ d1)) fun d2 =>
  fL (phop' (ev b γ) pα f) fun w0 => fI (ev b δ) fun pδ => fL (pmadd (Int.ofNat 1) pδ w0 v) fun w1 =>
  fL (psop w1 (ineg (phd w1))) fun s => fI (ev b Z) fun pZ =>
  fL (pfr (pmadd (Int.ofNat (Nat.mul 3 h)) pZ f d2) 1) fun e =>
  fI (ev b κ) fun pκ => fI (ev b ν) fun pν => fL (pmadd pκ pν s e) fun g =>
  fN (n1 α) fun nα => fN (n1 β) fun nβ => fN (n1 α') fun nα' => fN (n1 β') fun nβ' => fN (nn u) fun n0 =>
  fN (bh nα nβ n0) fun m1 => fN (bh nα nβ m1) fun mf =>
  fN (Nat.add (bh nα' nβ' n0) (bh nα nβ (nn ud))) fun md1 => fN (Nat.add (bh nα' nβ' m1) (bh nα nβ md1)) fun md =>
  fN (Nat.mul 3 (Nat.add (bh (n1 γ) nα mf) (Nat.mul (n1 δ) n0))) fun ms =>
  fN (Nat.mul (Nat.add 1 (Nat.mul 2 (List.length e))) (Nat.add (Nat.mul (Nat.mul 3 h) mf) (Nat.mul (n1 Z) md))) fun me =>
  fN (Nat.add (Nat.mul (n1 κ) ms) (Nat.mul (n1 ν) me)) fun mg =>
  fI (psq f) fun sf => fI (psq g) fun sg => fL (dg H B k sf) fun m => fL (dg H B k' sg) fun c =>
  cond (okq H b m sf mf) (cond (okq H b c sg mg)
    (itg l (pmul Z5 m) 1 0 fun m => itg l (pmul Z c) 1 0 fun c => cond (ile M m) (ile c K) false) false) false

/-- the coefficients of the modes on one cell: each number holds the `k` coefficients of one mode, as digits of `v + 1` bits
that are shifted by `2^v`, and the common factor is `2^r` -/
def unps (v r k : Nat) (L : List Nat) : List P :=
  fN (Nat.pow 2 v) fun H => fN (Nat.mul 2 H) fun B => fN (Nat.pow 2 r) fun R =>
    List.rec [] (fun s _ ih => psc (Int.ofNat R) (dgs H B k s) :: ih) L

end
end HalfStrip.Number
