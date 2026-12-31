/-
The algebra behind Proposition H.1. For a spin-1/2 operator `s` and angular momenta `x`, `y`, the elements
`P = 2 s·x + 1/2` and `Q = 2 s·y + 1/2` have the squares `x² + 1/4`, `y² + 1/4`, their commutator is
`4i s·(x × y)`, and their anticommutator is `(s + x + y)² - x² - y² - 1/4`. The overlaps of the paper's two
recoupling bases follow from this and no `6j` symbol is needed.
-/
import VolumeGap.SpinHalf

namespace VolumeGap

open Matrix Finset Racah

section Ring

variable {A : Type*} [Ring A] [Algebra ℂ A] {s x y : Fin 3 → A}

/-- `2 s·x + 1/2`. -/
noncomputable def halfOp (s x : Fin 3 → A) : A := (2 : ℂ) • dot s x + (1 / 2 : ℂ) • 1

lemma halfOp_sq (hs : IsPauli s) (hx : IsAng x) (hsx : Comm s x) :
    halfOp s x * halfOp s x = dot x x + (1 / 4 : ℂ) • 1 := by
  have h := pauli_mul (x := x) (y := x) hs hsx
  have e : dot s (cross x x) = Complex.I • dot s x := by
    simp only [dot, cross_self_of_isAng hx, mul_smul_comm, smul_sum]
  rw [e, smul_smul, show Complex.I / 2 * Complex.I = -(1 / 2) by linear_combination Complex.I_mul_I / 2] at h
  simp only [halfOp, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, h]
  module

lemma pauli_mul' (hs : IsPauli s) (hsy : Comm s y) (hxy : Comm x y) :
    dot s y * dot s x = (1 / 4 : ℂ) • dot x y - (Complex.I / 2) • dot s (cross x y) := by
  have h := pauli_mul (x := y) (y := x) hs hsy
  have e1 : dot y x = dot x y := (dot_comm hxy).symm
  have e2 : dot s (cross y x) = -dot s (cross x y) := by
    rw [dot, dot, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_neg]
    congr 1
    simp only [cross, neg_sub]
    rw [hxy (k + 2) (k + 1), hxy (k + 1) (k + 2)]
  rw [h, e1, e2]; module

lemma halfOp_comm (hs : IsPauli s) (hsx : Comm s x) (hsy : Comm s y) (hxy : Comm x y) :
    halfOp s x * halfOp s y - halfOp s y * halfOp s x = (4 * Complex.I) • dot s (cross x y) := by
  simp only [halfOp, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, pauli_mul hs hsx,
    pauli_mul' hs hsy hxy]
  module

lemma pauli_dot_self (hs : IsPauli s) : dot s s = (3 / 4 : ℂ) • 1 := by
  simp only [dot_eq, hs.sq]; module

lemma halfOp_anti (hs : IsPauli s) (hsx : Comm s x) (hsy : Comm s y) (hxy : Comm x y) :
    halfOp s x * halfOp s y + halfOp s y * halfOp s x =
      dot (s + x + y) (s + x + y) - dot x x - dot y y - (1 / 4 : ℂ) • 1 := by
  have e : dot (s + x + y) (s + x + y) = dot s s + dot x x + dot y y + (2 : ℂ) • dot s x + (2 : ℂ) • dot s y +
      (2 : ℂ) • dot x y := by
    simp only [dot_eq, Pi.add_apply, mul_add, add_mul, ← hsx _ _, ← hsy _ _, ← hxy _ _]
    module
  rw [e, pauli_dot_self hs]
  simp only [halfOp, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, pauli_mul hs hsx,
    pauli_mul' hs hsy hxy]
  module

lemma triple_eq_halfOp (hs : IsPauli s) (hsx : Comm s x) (hsy : Comm s y) (hxy : Comm x y) :
    dot s (cross x y) = (-(Complex.I / 4)) • (halfOp s x * halfOp s y - halfOp s y * halfOp s x) := by
  rw [halfOp_comm hs hsx hsy hxy, smul_smul,
    show -(Complex.I / 4) * (4 * Complex.I) = 1 by linear_combination -Complex.I_mul_I, one_smul]

/-- The triple product anticommutes with `2 s·y + 1/2`. -/
lemma triple_anti_right (hs : IsPauli s) (hy : IsAng y) (hsx : Comm s x) (hsy : Comm s y) (hxy : Comm x y)
    {c : ℂ} (hc : dot y y = c • 1) :
    dot s (cross x y) * halfOp s y = -(halfOp s y * dot s (cross x y)) := by
  have hQ : halfOp s y * halfOp s y = (c + 1 / 4) • 1 := by rw [halfOp_sq hs hy hsy, hc]; module
  rw [triple_eq_halfOp hs hsx hsy hxy, smul_mul_assoc, mul_smul_comm, ← smul_neg]
  congr 1
  have h1 : halfOp s x * halfOp s y * halfOp s y = halfOp s y * (halfOp s y * halfOp s x) := by
    rw [mul_assoc, ← mul_assoc (halfOp s y), hQ, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  rw [sub_mul, mul_sub, h1, mul_assoc]
  abel

/-- The triple product anticommutes with `2 s·x + 1/2`. -/
lemma triple_anti_left (hs : IsPauli s) (hx : IsAng x) (hsx : Comm s x) (hsy : Comm s y) (hxy : Comm x y)
    {c : ℂ} (hc : dot x x = c • 1) :
    dot s (cross x y) * halfOp s x = -(halfOp s x * dot s (cross x y)) := by
  have hQ : halfOp s x * halfOp s x = (c + 1 / 4) • 1 := by rw [halfOp_sq hs hx hsx, hc]; module
  rw [triple_eq_halfOp hs hsx hsy hxy, smul_mul_assoc, mul_smul_comm, ← smul_neg]
  congr 1
  have h1 : halfOp s y * halfOp s x * halfOp s x = halfOp s x * (halfOp s x * halfOp s y) := by
    rw [mul_assoc, ← mul_assoc (halfOp s x), hQ, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  rw [sub_mul, mul_sub, h1, mul_assoc]
  abel

lemma halfOp_eq_dot (hs : IsPauli s) (hsx : Comm s x) :
    halfOp s x = dot (s + x) (s + x) - dot x x - (1 / 4 : ℂ) • 1 := by
  have e : dot (s + x) (s + x) = dot s s + dot x x + (2 : ℂ) • dot s x := by
    simp only [dot_eq, Pi.add_apply, mul_add, add_mul, ← hsx _ _]
    module
  rw [e, pauli_dot_self hs, halfOp]; module

lemma halfOp_add (x y : Fin 3 → A) : halfOp s (x + y) = halfOp s x + halfOp s y - (1 / 2 : ℂ) • 1 := by
  have : dot s (x + y) = dot s x + dot s y := by
    simp only [dot_eq, Pi.add_apply, mul_add]; abel
  rw [halfOp, this, halfOp, halfOp]; module

end Ring

/-! ### Scalars commute with the total angular momentum -/

section Vertex

variable {N : ℕ} (a : Fin N → ℕ)

lemma isVec_sum_spinOn (I : Fin N) : IsVec (fun k => ∑ K, spinOn a K k) (spinOn a I) := by
  have key : ∀ k l, (∑ K, spinOn a K k) * spinOn a I l - spinOn a I l * (∑ K, spinOn a K k) =
      spinOn a I k * spinOn a I l - spinOn a I l * spinOn a I k := by
    intro k l
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single I (fun K _ hK => ?_) (by simp)
    rw [spinOn_commute a hK, sub_self]
  intro k
  have hang : IsAng (spinOn a I) := spinOn_comm a I
  obtain ⟨-, h2, h3⟩ := hang.isVec k
  exact ⟨sub_eq_zero.1 (by rw [key, sub_self]), by rw [key, h2], by rw [key, h3]⟩

/-- A matrix that commutes with the total angular momentum. -/
def IsScalarOp (M : Matrix (SpinIndex a) (SpinIndex a) ℂ) : Prop :=
  ∀ k, (∑ K, spinOn a K k) * M = M * ∑ K, spinOn a K k

variable {a}

lemma IsScalarOp.dot {x y : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ}
    (hx : IsVec (fun k => ∑ K, spinOn a K k) x) (hy : IsVec (fun k => ∑ K, spinOn a K k) y) :
    IsScalarOp a (dot x y) := fun k => dot_comm_of_isVec hx hy k

lemma IsScalarOp.mul {M M' : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h : IsScalarOp a M)
    (h' : IsScalarOp a M') : IsScalarOp a (M * M') := fun k => by
  rw [← Matrix.mul_assoc, h k, Matrix.mul_assoc, h' k, Matrix.mul_assoc]

lemma IsScalarOp.add {M M' : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h : IsScalarOp a M)
    (h' : IsScalarOp a M') : IsScalarOp a (M + M') := fun k => by
  rw [Matrix.mul_add, Matrix.add_mul, h k, h' k]

lemma IsScalarOp.sub {M M' : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h : IsScalarOp a M)
    (h' : IsScalarOp a M') : IsScalarOp a (M - M') := fun k => by
  rw [Matrix.mul_sub, Matrix.sub_mul, h k, h' k]

lemma IsScalarOp.smul {M : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h : IsScalarOp a M) (c : ℂ) :
    IsScalarOp a (c • M) := fun k => by
  rw [Matrix.mul_smul, Matrix.smul_mul, h k]

lemma IsScalarOp.one : IsScalarOp a 1 := fun k => by rw [Matrix.mul_one, Matrix.one_mul]

lemma IsScalarOp.halfOp {x y : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ}
    (hx : IsVec (fun k => ∑ K, spinOn a K k) x) (hy : IsVec (fun k => ∑ K, spinOn a K k) y) :
    IsScalarOp a (halfOp x y) := ((IsScalarOp.dot hx hy).smul _).add (IsScalarOp.one.smul _)

lemma IsScalarOp.mulVec {M : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h : IsScalarOp a M)
    {φ : SpinIndex a → ℂ} (hφ : ∀ k, (∑ K, spinOn a K k) *ᵥ φ = 0) (k : Fin 3) :
    (∑ K, spinOn a K k) *ᵥ (M *ᵥ φ) = 0 := by
  rw [mulVec_mulVec, h k, ← mulVec_mulVec, hφ k, mulVec_zero]

end Vertex

end VolumeGap
