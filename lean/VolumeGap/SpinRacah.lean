/-
The operator identities behind Proposition 4.4 of "The Volume Gap at Five-Valent Vertices", in an
arbitrary complex algebra: commuting angular momenta `j`, `k`, `l`, `m`, the pair sum `K = j + k`, the
difference `u = j - k`, and the scalars `L · u`, `K · L`. No representation is used here.
-/
import Mathlib

namespace VolumeGap

namespace Racah

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Finset

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The scalar product of two vector operators. -/
def dot (x y : Fin 3 → A) : A := ∑ k, x k * y k

/-- The component `k` of the vector product. -/
def cross (x y : Fin 3 → A) (k : Fin 3) : A := x (k + 1) * y (k + 2) - x (k + 2) * y (k + 1)

/-- The commutation relations of an angular momentum. -/
def IsAng (J : Fin 3 → A) : Prop :=
  ∀ k, J k * J (k + 1) - J (k + 1) * J k = Complex.I • J (k + 2)

/-- Two vector operators commute componentwise. -/
def Comm (x y : Fin 3 → A) : Prop := ∀ k l, x k * y l = y l * x k

lemma dot_eq (x y : Fin 3 → A) : dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 :=
  Fin.sum_univ_three _

lemma cross_zero (x y : Fin 3 → A) : cross x y 0 = x 1 * y 2 - x 2 * y 1 := rfl
lemma cross_one (x y : Fin 3 → A) : cross x y 1 = x 2 * y 0 - x 0 * y 2 := rfl
lemma cross_two (x y : Fin 3 → A) : cross x y 2 = x 0 * y 1 - x 1 * y 0 := rfl

section
variable {J : Fin 3 → A}

lemma IsAng.r10 (h : IsAng J) : J 1 * J 0 = J 0 * J 1 - Complex.I • J 2 := by
  have := h 0; simp only [zero_add] at this; rw [← this]; abel
lemma IsAng.r21 (h : IsAng J) : J 2 * J 1 = J 1 * J 2 - Complex.I • J 0 := by
  have := h 1; rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] at this
  rw [← this]; abel
lemma IsAng.r20 (h : IsAng J) : J 2 * J 0 = J 0 * J 2 + Complex.I • J 1 := by
  have := h 2; rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at this
  rw [← this]; abel
end

/-- A rewriting rule, applied inside a longer product. -/
lemma assoc_rule {x y z : A} (h : x * y = z) (w : A) : x * (y * w) = z * w := by
  rw [← mul_assoc, h]

omit [Ring A] [Algebra ℂ A] in
lemma I_cube : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring

variable {j k l : Fin 3 → A}

/-- `[2 j·k, L·(j - k)] = 4i L·(j × k)`. -/
lemma comm_pair (hj : IsAng j) (hk : IsAng k) (hjk : Comm j k) (hlj : Comm l j) (hlk : Comm l k) :
    dot j k * dot l (j - k) - dot l (j - k) * dot j k = (2 * Complex.I) • dot l (cross j k) := by
  have a1 := hj.r10; have a2 := hj.r21; have a3 := hj.r20
  have b1 := hk.r10; have b2 := hk.r21; have b3 := hk.r20
  have c := fun p q => (hjk p q).symm
  have d := fun p q => (hlj p q).symm
  have e := fun p q => (hlk p q).symm
  simp only [dot_eq, cross_zero, cross_one, cross_two, Pi.sub_apply, mul_add, add_mul, mul_sub, sub_mul,
    mul_assoc, a1, a2, a3, b1, b2, b3, c, d, e, assoc_rule a1, assoc_rule a2, assoc_rule a3,
    assoc_rule b1, assoc_rule b2, assoc_rule b3, assoc_rule (c _ _), assoc_rule (d _ _),
    assoc_rule (e _ _), smul_mul_assoc, mul_smul_comm]
  module

set_option maxHeartbeats 800000 in
/-- The commutator that gives the recursion of the links. -/
lemma comm_link (hj : IsAng j) (hk : IsAng k) (hl : IsAng l) (hjk : Comm j k) (hlj : Comm l j)
    (hlk : Comm l k) {cj ck : ℂ} (h1 : dot j j = cj • 1) (h2 : dot k k = ck • 1) :
    (2 * Complex.I) • (dot l (j - k) * dot l (cross j k) - dot l (cross j k) * dot l (j - k)) =
      -(dot l (j - k) * dot l (j - k)) - (cj - ck) • dot l (j - k) + dot l (j + k) * dot l (j + k)
        - dot l (j + k) * ((cj + ck) • 1 + (2 : ℂ) • dot j k)
        + (2 * (cj + ck)) • dot l (j + k) - (2 : ℂ) • (dot l l * ((cj + ck) • 1 + (2 : ℂ) • dot j k))
        + (2 * (cj + ck)) • dot l l := by
  have a1 := hj.r10; have a2 := hj.r21; have a3 := hj.r20
  have b1 := hk.r10; have b2 := hk.r21; have b3 := hk.r20
  have f1 := hl.r10; have f2 := hl.r21; have f3 := hl.r20
  have c := fun p q => (hjk p q).symm
  have d := fun p q => (hlj p q).symm
  have e := fun p q => (hlk p q).symm
  rw [dot_eq] at h1 h2
  have g1 : j 2 * j 2 = cj • 1 - j 0 * j 0 - j 1 * j 1 := by rw [← h1]; abel
  have g2 : k 2 * k 2 = ck • 1 - k 0 * k 0 - k 1 * k 1 := by rw [← h2]; abel
  simp only [dot_eq, cross_zero, cross_one, cross_two, Pi.sub_apply, Pi.add_apply, mul_add, add_mul,
    mul_sub, sub_mul, smul_add, smul_sub, smul_smul,
    mul_assoc, a1, a2, a3, b1, b2, b3, c, d, e, f1, f2, f3, g1, g2,
    assoc_rule a1, assoc_rule a2, assoc_rule a3,
    assoc_rule b1, assoc_rule b2, assoc_rule b3, assoc_rule f1, assoc_rule f2, assoc_rule f3,
    assoc_rule g1, assoc_rule g2, assoc_rule (c _ _), assoc_rule (d _ _),
    assoc_rule (e _ _), smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq, I_cube, Complex.I_pow_four]; try ring_nf)

/-- `[2 j·k, [2 j·k, M]] = 2 {K², M} - 4 (j² - k²) L·K` for `M = L·(j - k)`, the selection rule. -/
lemma comm_double (hj : IsAng j) (hk : IsAng k) (hjk : Comm j k) (hlj : Comm l j)
    (hlk : Comm l k) {cj ck : ℂ} (h1 : dot j j = cj • 1) (h2 : dot k k = ck • 1) :
    (2 * Complex.I) • (dot j k * dot l (cross j k) - dot l (cross j k) * dot j k) =
      (cj + ck) • dot l (j - k) + dot j k * dot l (j - k) + dot l (j - k) * dot j k
        - (cj - ck) • dot l (j + k) := by
  have a1 := hj.r10; have a2 := hj.r21; have a3 := hj.r20
  have b1 := hk.r10; have b2 := hk.r21; have b3 := hk.r20
  have c := fun p q => (hjk p q).symm
  have d := fun p q => (hlj p q).symm
  have e := fun p q => (hlk p q).symm
  rw [dot_eq] at h1 h2
  have g1 : j 2 * j 2 = cj • 1 - j 0 * j 0 - j 1 * j 1 := by rw [← h1]; abel
  have g2 : k 2 * k 2 = ck • 1 - k 0 * k 0 - k 1 * k 1 := by rw [← h2]; abel
  simp only [dot_eq, cross_zero, cross_one, cross_two, Pi.sub_apply, Pi.add_apply, mul_add, add_mul,
    mul_sub, sub_mul, smul_add, smul_sub, smul_smul,
    mul_assoc, a1, a2, a3, b1, b2, b3, c, d, e, g1, g2,
    assoc_rule a1, assoc_rule a2, assoc_rule a3,
    assoc_rule b1, assoc_rule b2, assoc_rule b3,
    assoc_rule g1, assoc_rule g2, assoc_rule (c _ _), assoc_rule (d _ _),
    assoc_rule (e _ _), smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq, I_cube, Complex.I_pow_four]; try ring_nf)

/-- `(j × k)·(j + k) = 0`. -/
lemma dot_cross_add (hj : IsAng j) (hk : IsAng k) (hjk : Comm j k) :
    dot (cross j k) (j + k) = 0 := by
  have a1 := hj.r10; have a2 := hj.r21; have a3 := hj.r20
  have b1 := hk.r10; have b2 := hk.r21; have b3 := hk.r20
  have c := fun p q => (hjk p q).symm
  simp only [dot_eq, cross_zero, cross_one, cross_two, Pi.add_apply, mul_add, add_mul, sub_mul, mul_sub,
    mul_assoc, a1, a2, a3, b1, b2, b3, c, assoc_rule a1, assoc_rule a2, assoc_rule a3,
    assoc_rule b1, assoc_rule b2, assoc_rule b3, assoc_rule (c _ _), smul_mul_assoc, mul_smul_comm]
  module

/-- `(K + L)·(K + L) = K² + L² + 2 K·L`. -/
lemma dot_add_self {x y : Fin 3 → A} (h : Comm x y) :
    dot (x + y) (x + y) = dot x x + dot y y + (2 : ℂ) • dot x y := by
  have c := fun p q => (h p q).symm
  simp only [dot_eq, Pi.add_apply, mul_add, add_mul, c]
  module

lemma dot_comm {x y : Fin 3 → A} (h : Comm x y) : dot x y = dot y x := by
  simp only [dot_eq, h _ _]

/-! ### The unit square -/

/-- `u` is a vector operator for the angular momentum `K`. -/
def IsVec (K u : Fin 3 → A) : Prop :=
  ∀ k, K k * u k = u k * K k ∧ K k * u (k + 1) - u (k + 1) * K k = Complex.I • u (k + 2) ∧
    K (k + 1) * u k - u k * K (k + 1) = -Complex.I • u (k + 2)

variable {K u L v : Fin 3 → A}

/-- The product of the two scalars `L·u` and `K·v` through the scalar `u·v`. -/
lemma mul_plaquette (hK : IsAng K) (hL : IsAng L) (hu : IsVec K u) (hv : IsVec L v)
    (hKL : Comm K L) (hKv : Comm K v) (huL : Comm u L) (huv : Comm u v) :
    (4 : ℂ) • (dot L u * dot K v) = (4 : ℂ) • (dot K L * dot u v) +
      (2 : ℂ) • (dot K K * dot u v - dot u v * dot K K) +
      (dot K K * (dot L L * dot u v - dot u v * dot L L) -
        (dot L L * dot u v - dot u v * dot L L) * dot K K) := by
  have a1 := hK.r10; have a2 := hK.r21; have a3 := hK.r20
  have b1 := hL.r10; have b2 := hL.r21; have b3 := hL.r20
  have c1 := fun p q => (hKL p q).symm
  have c2 := fun p q => (hKv p q).symm
  have c3 := fun p q => (huL p q).symm
  have c4 := fun p q => (huv p q).symm
  have e : ∀ {K u : Fin 3 → A}, IsVec K u → (∀ k, u k * K k = K k * u k) ∧
      u 1 * K 0 = K 0 * u 1 - Complex.I • u 2 ∧ u 2 * K 1 = K 1 * u 2 - Complex.I • u 0 ∧
      u 0 * K 2 = K 2 * u 0 - Complex.I • u 1 ∧ u 0 * K 1 = K 1 * u 0 + Complex.I • u 2 ∧
      u 1 * K 2 = K 2 * u 1 + Complex.I • u 0 ∧ u 2 * K 0 = K 0 * u 2 + Complex.I • u 1 := by
    intro K u h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h0 h1 h2
    refine ⟨fun k => (h k).1.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h0.2.1]; abel
    · rw [← h1.2.1]; abel
    · rw [← h2.2.1]; abel
    · rw [← sub_eq_iff_eq_add', ← neg_sub, h0.2.2, neg_smul, neg_neg]
    · rw [← sub_eq_iff_eq_add', ← neg_sub, h1.2.2, neg_smul, neg_neg]
    · rw [← sub_eq_iff_eq_add', ← neg_sub, h2.2.2, neg_smul, neg_neg]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := e hu
  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := e hv
  simp only [dot_eq, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_smul,
    mul_assoc, a1, a2, a3, b1, b2, b3, c1, c2, c3, c4, p0, p1, p2, p3, p4, p5, p6,
    q0, q1, q2, q3, q4, q5, q6,
    assoc_rule a1, assoc_rule a2, assoc_rule a3, assoc_rule b1, assoc_rule b2, assoc_rule b3,
    assoc_rule (c1 _ _), assoc_rule (c2 _ _), assoc_rule (c3 _ _), assoc_rule (c4 _ _),
    assoc_rule (p0 _), assoc_rule p1, assoc_rule p2, assoc_rule p3, assoc_rule p4, assoc_rule p5,
    assoc_rule p6, assoc_rule (q0 _), assoc_rule q1, assoc_rule q2, assoc_rule q3, assoc_rule q4,
    assoc_rule q5, assoc_rule q6, smul_mul_assoc, mul_smul_comm]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq, I_cube, Complex.I_pow_four]; try ring_nf)

end Racah

end VolumeGap
