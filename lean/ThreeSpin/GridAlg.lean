/-
Lemma 2.1 of "The Three-Spin Limit of the Five-Valent Volume Operator", the algebra: identities for
the vector operator `V = j × k` of two commuting angular momenta and its component `V 2`, with the sum
`K = j + k`. No representation is used here.
-/
import VolumeGap.SpinElements

namespace ThreeSpin

open VolumeGap VolumeGap.Racah Finset

set_option linter.unusedSimpArgs false

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The six relations of a vector operator, as rewriting rules. -/
lemma vec_rules {K u : Fin 3 → A} (h : IsVec K u) : (∀ k, u k * K k = K k * u k) ∧
    u 1 * K 0 = K 0 * u 1 - Complex.I • u 2 ∧ u 2 * K 1 = K 1 * u 2 - Complex.I • u 0 ∧
    u 0 * K 2 = K 2 * u 0 - Complex.I • u 1 ∧ u 0 * K 1 = K 1 * u 0 + Complex.I • u 2 ∧
    u 1 * K 2 = K 2 * u 1 + Complex.I • u 0 ∧ u 2 * K 0 = K 0 * u 2 + Complex.I • u 1 := by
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

variable {j k K V : Fin 3 → A}

/-- `j × k` is a vector operator for `j + k`. -/
lemma isVec_cross (hj : IsAng j) (hk : IsAng k) (hjk : Comm j k) : IsVec (j + k) (cross j k) := by
  have a1 := hj.r10; have a2 := hj.r21; have a3 := hj.r20
  have b1 := hk.r10; have b2 := hk.r21; have b3 := hk.r20
  have c := fun p q => (hjk p q).symm
  intro i
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, cross_zero, cross_one, cross_two, Pi.add_apply, mul_add,
    add_mul, sub_mul, mul_sub, mul_assoc, a1, a2, a3, b1, b2, b3, c, assoc_rule a1, assoc_rule a2,
    assoc_rule a3, assoc_rule b1, assoc_rule b2, assoc_rule b3, assoc_rule (c _ _), smul_mul_assoc,
    mul_smul_comm] <;>
  module

/-- The double commutator of `K²` with a vector operator orthogonal to `K`. -/
lemma vec_double (hK : IsAng K) (hV : IsVec K V) (h0 : dot V K = 0) :
    dot K K * (dot K K * V 2 - V 2 * dot K K) - (dot K K * V 2 - V 2 * dot K K) * dot K K =
      (2 : ℂ) • (dot K K * V 2 + V 2 * dot K K) := by
  have a1 := hK.r10; have a2 := hK.r21; have a3 := hK.r20
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := vec_rules hV
  have hc : ∀ k, K k * dot K K = dot K K * K k := dot_comm_of_isVec hK.isVec hK.isVec
  -- the first commutator
  have hD : dot K K * V 2 - V 2 * dot K K =
      (2 * Complex.I) • (K 1 * V 0 - K 0 * V 1) - (2 : ℂ) • V 2 := by
    simp only [dot_eq, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, a1, a2, a3, p0, p1, p2, p3, p4,
      p5, p6, assoc_rule a1, assoc_rule a2, assoc_rule a3, assoc_rule (p0 _), assoc_rule p1,
      assoc_rule p2, assoc_rule p3, assoc_rule p4, assoc_rule p5, assoc_rule p6, smul_mul_assoc,
      mul_smul_comm]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  have h0' : K 2 * V 2 = -(K 0 * V 0) - K 1 * V 1 := by
    rw [dot_eq, p0, p0, p0] at h0
    rw [← sub_eq_zero, ← h0]; abel
  rw [hD]
  simp only [dot_eq, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_smul, mul_assoc,
    a1, a2, a3, p0, p1, p2, p3, p4,
    p5, p6, h0', assoc_rule a1, assoc_rule a2, assoc_rule a3, assoc_rule (p0 _), assoc_rule p1,
    assoc_rule p2, assoc_rule p3, assoc_rule p4, assoc_rule p5, assoc_rule p6, smul_mul_assoc,
    mul_smul_comm, mul_neg, smul_neg]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq, I_cube]; try ring_nf)

/-- The recursion along the weights, for a vector operator orthogonal to `K`. -/
lemma vec_ladder (hK : IsAng K) (hV : IsVec K V) (h0 : dot V K = 0) :
    (K 0 + Complex.I • K 1) * V 2 * (K 0 - Complex.I • K 1) -
      (K 0 - Complex.I • K 1) * V 2 * (K 0 + Complex.I • K 1) = (4 : ℂ) • (V 2 * K 2) := by
  have a1 := hK.r10; have a2 := hK.r21; have a3 := hK.r20
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := vec_rules hV
  have h0' : K 2 * V 2 = -(K 0 * V 0) - K 1 * V 1 := by
    rw [dot_eq, p0, p0, p0] at h0
    rw [← sub_eq_zero, ← h0]; abel
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_smul, mul_assoc,
    a1, a2, a3, p0, p1, p2, p3, p4,
    p5, p6, h0', assoc_rule a1, assoc_rule a2, assoc_rule a3, assoc_rule (p0 _), assoc_rule p1,
    assoc_rule p2, assoc_rule p3, assoc_rule p4, assoc_rule p5, assoc_rule p6, smul_mul_assoc,
    mul_smul_comm, mul_neg, smul_neg]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq, I_cube]; try ring_nf)

/-- The length of `j × k`. -/
lemma cross_length (hj : IsAng j) (hk : IsAng k) (hjk : Comm j k) {cj ck : ℂ}
    (h1 : dot j j = cj • 1) (h2 : dot k k = ck • 1) :
    cross j k 2 * cross j k 2 + (cross j k 0 - Complex.I • cross j k 1) *
      (cross j k 0 + Complex.I • cross j k 1) =
      (cj * ck) • 1 - dot j k * dot j k - dot j k - dot j k * (j 2 + k 2) := by
  have a1 := hj.r10; have a2 := hj.r21; have a3 := hj.r20
  have b1 := hk.r10; have b2 := hk.r21; have b3 := hk.r20
  have c := fun p q => (hjk p q).symm
  rw [dot_eq] at h1 h2
  have g1 : j 2 * j 2 = cj • 1 - j 0 * j 0 - j 1 * j 1 := by rw [← h1]; abel
  have g2 : k 2 * k 2 = ck • 1 - k 0 * k 0 - k 1 * k 1 := by rw [← h2]; abel
  simp only [dot_eq, cross_zero, cross_one, cross_two, mul_add, add_mul,
    mul_sub, sub_mul, smul_add, smul_sub, smul_smul,
    mul_assoc, a1, a2, a3, b1, b2, b3, c, g1, g2,
    assoc_rule a1, assoc_rule a2, assoc_rule a3,
    assoc_rule b1, assoc_rule b2, assoc_rule b3,
    assoc_rule g1, assoc_rule g2, assoc_rule (c _ _), smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq, I_cube, Complex.I_pow_four]; try ring_nf)

/-- The same at `V 2` and `K` alone. -/
lemma cross_length' (hj : IsAng j) (hk : IsAng k) (hjk : Comm j k) {cj ck : ℂ}
    (h1 : dot j j = cj • 1) (h2 : dot k k = ck • 1) (hK : K = j + k) (hV : V = cross j k)
    {P M : A} (hP : P = K 0 + Complex.I • K 1) (hM : M = K 0 - Complex.I • K 1) :
    V 2 * V 2 + (M * V 2 - V 2 * M) * (V 2 * P - P * V 2) =
      (cj * ck) • 1 - dot j k * dot j k - dot j k - dot j k * K 2 := by
  have hv := isVec_cross hj hk hjk
  rw [← hK, ← hV] at hv
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := vec_rules hv
  have e1 : M * V 2 - V 2 * M = V 0 - Complex.I • V 1 := by
    rw [hM]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, p2, p6]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  have e2 : V 2 * P - P * V 2 = V 0 + Complex.I • V 1 := by
    rw [hP]; simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, p2, p6]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  rw [e1, e2, hV, cross_length hj hk hjk h1 h2, hK]
  rfl

end ThreeSpin
