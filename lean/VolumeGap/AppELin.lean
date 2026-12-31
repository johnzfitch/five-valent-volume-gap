/-
"The Volume Gap at Five-Valent Vertices", Appendix E (`appD_z32.tex`): the smallest eigenvalue of a
symmetric matrix, the smallest singular value of a rectangular matrix, and their description by
quadratic forms. The final statements of the appendix are in `AppE.lean`.
-/
import VolumeGap.Basic

namespace VolumeGap

open Matrix Finset Module.End

section Defs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- `λ_min(M)`: the smallest eigenvalue of `M`. For a real symmetric `M` with at least one row it is the
least element of the set of eigenvalues (`lamMin_isLeast`). For the matrix with no rows it is `0`, and
then `1 / lamMin M = 0`; the paper's value of `1 / λ_min` is `0` there too. -/
noncomputable def lamMin (M : Matrix ι ι ℝ) : ℝ := sInf {μ : ℝ | HasEigenvalue (toLin' M) μ}

/-- `σ_min(B) = √λ_min(Bᵀ B)`: the smallest singular value of `B`, one singular value for each column.
For a matrix with no columns the value is `0` and means nothing. -/
noncomputable def smin (B : Matrix κ ι ℝ) : ℝ := √(lamMin (Bᵀ * B))

theorem lamMin_isLeast [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    IsLeast {μ : ℝ | HasEigenvalue (toLin' M) μ} (lamMin M) := by
  obtain ⟨v, ev, hev, -⟩ := exists_eigenbasis hM
  exact (Set.Nonempty.csInf_mem ⟨ev (Classical.arbitrary ι), hev _⟩ (finite_hasEigenvalue _) :
    sInf _ ∈ _) |> fun h => ⟨h, fun μ hμ => csInf_le (finite_hasEigenvalue _).bddBelow hμ⟩

lemma lamMin_of_isEmpty [IsEmpty ι] (M : Matrix ι ι ℝ) : lamMin M = 0 := by
  have : {μ : ℝ | HasEigenvalue (toLin' M) μ} = ∅ := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨x, hx, -⟩ := hasEigenvalue_iff_mulVec.1 h
    exact hx (Subsingleton.elim _ _)
  rw [lamMin, this, Real.sInf_empty]

omit [Fintype ι] [DecidableEq ι] in
lemma gram_isHermitian (D : Matrix κ ι ℝ) : (Dᵀ * D).IsHermitian := by
  have := isHermitian_conjTranspose_mul_self D
  rwa [conjTranspose_eq_transpose_of_trivial] at this

omit [DecidableEq ι] in
lemma dotProduct_gram (D : Matrix κ ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (Dᵀ * D) *ᵥ x = ∑ i, (D *ᵥ x) i ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sum_sq_eq_dotProduct]

/-- `λ_min(M) ‖x‖² ≤ xᵀ M x` for a real symmetric `M`. -/
theorem lamMin_mul_le {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x : ι → ℝ) :
    lamMin M * ∑ i, x i ^ 2 ≤ x ⬝ᵥ M *ᵥ x := by
  obtain ⟨v, ev, hev, hv, hP, -⟩ := exists_eigenbasis hM
  rw [sum_sq_eq_dotProduct, hP x x, hP x _, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h1 : lamMin M ≤ ev k := csInf_le (finite_hasEigenvalue _).bddBelow (hev k)
  rw [dotProduct_mulVec_symm hM, hv, smul_dotProduct, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right h1 (mul_self_nonneg (v k ⬝ᵥ x))]

/-- `λ_min(DᵀD) ‖x‖² ≤ ‖D x‖²`. -/
theorem lamMin_gram_mul_le (D : Matrix κ ι ℝ) (x : ι → ℝ) :
    lamMin (Dᵀ * D) * ∑ i, x i ^ 2 ≤ ∑ i, (D *ᵥ x) i ^ 2 := by
  rw [← dotProduct_gram]; exact lamMin_mul_le (gram_isHermitian D) x

/-- A bound of the quadratic form is a bound of `λ_min`. -/
theorem le_lamMin_gram [Nonempty ι] {D : Matrix κ ι ℝ} {g : ℝ}
    (h : ∀ x : ι → ℝ, g * ∑ i, x i ^ 2 ≤ ∑ i, (D *ᵥ x) i ^ 2) : g ≤ lamMin (Dᵀ * D) := by
  obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 (lamMin_isLeast (gram_isHermitian D)).1
  have h1 := h x
  rw [← dotProduct_gram, hx, dotProduct_smul, smul_eq_mul, sum_sq_eq_dotProduct] at h1
  exact le_of_mul_le_mul_right h1 (dotProduct_self_pos hx0)

lemma lamMin_gram_nonneg (D : Matrix κ ι ℝ) : 0 ≤ lamMin (Dᵀ * D) := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [lamMin_of_isEmpty]
  · exact le_lamMin_gram fun x => by rw [zero_mul]; exact sum_nonneg fun i _ => sq_nonneg _

omit [DecidableEq ι] in
lemma sum_sq_pos_of_ne {x : ι → ℝ} (hx : x ≠ 0) : 0 < ∑ i, x i ^ 2 := by
  rw [sum_sq_eq_dotProduct]; exact dotProduct_self_pos hx

omit [DecidableEq ι] in
lemma sum_sq_mulVec_pos {D : Matrix κ ι ℝ} (hD : Function.Injective D.mulVec) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, (D *ᵥ x) i ^ 2 := by
  refine lt_of_le_of_ne (sum_nonneg fun i _ => sq_nonneg _) fun h => hx (hD ?_)
  rw [mulVec_zero]
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h.symm i (mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1 this

lemma lamMin_gram_pos [Nonempty ι] {D : Matrix κ ι ℝ} (hD : Function.Injective D.mulVec) :
    0 < lamMin (Dᵀ * D) := by
  obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 (lamMin_isLeast (gram_isHermitian D)).1
  have h1 := sum_sq_mulVec_pos hD hx0
  rw [← dotProduct_gram, hx, dotProduct_smul, smul_eq_mul] at h1
  exact (mul_pos_iff_of_pos_right (dotProduct_self_pos hx0)).1 h1

/-- `F ≥ 1/λ_min(DᵀD)` says `‖x‖² ≤ F ‖D x‖²`, for an injective `D`. -/
theorem form_of_inv_lamMin_le {D : Matrix κ ι ℝ} (hD : Function.Injective D.mulVec) {F : ℝ}
    (h : 1 / lamMin (Dᵀ * D) ≤ F) (x : ι → ℝ) : ∑ i, x i ^ 2 ≤ F * ∑ i, (D *ᵥ x) i ^ 2 := by
  have h0 : 0 ≤ ∑ i, (D *ᵥ x) i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [univ_eq_empty, sum_empty]
    exact mul_nonneg (le_trans (by rw [lamMin_of_isEmpty, div_zero]) h) h0
  · have hp := lamMin_gram_pos hD
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h h0)
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
    exact lamMin_gram_mul_le D x

theorem inv_lamMin_le_of_form {D : Matrix κ ι ℝ} {F : ℝ} (hF : 0 ≤ F)
    (h : ∀ x : ι → ℝ, ∑ i, x i ^ 2 ≤ F * ∑ i, (D *ᵥ x) i ^ 2) : 1 / lamMin (Dᵀ * D) ≤ F := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [lamMin_of_isEmpty, div_zero]; exact hF
  · have hF' : 0 < F := by
      refine lt_of_le_of_ne hF fun h0 => ?_
      have := h fun _ => 1
      rw [← h0, zero_mul] at this
      have h2 := sum_sq_pos_of_ne (x := fun _ : ι => (1 : ℝ))
        (fun h => one_ne_zero (congrFun h (Classical.arbitrary ι)))
      linarith
    have h1 : 1 / F ≤ lamMin (Dᵀ * D) := le_lamMin_gram fun x => by
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hF', mul_comm]
      exact h x
    rw [one_div]
    exact inv_le_of_inv_le₀ hF' (by rwa [one_div] at h1)

omit [DecidableEq ι] in
lemma injective_of_form {D : Matrix κ ι ℝ} {F : ℝ}
    (h : ∀ x : ι → ℝ, ∑ i, x i ^ 2 ≤ F * ∑ i, (D *ᵥ x) i ^ 2) : Function.Injective D.mulVec := by
  intro x y hxy
  by_contra hne
  have h1 := h (x - y)
  rw [mulVec_sub, show D *ᵥ x = D *ᵥ y from hxy, sub_self] at h1
  have h2 := sum_sq_pos_of_ne (sub_ne_zero.2 hne)
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
    mul_zero] at h1
  linarith

lemma smin_nonneg (B : Matrix κ ι ℝ) : 0 ≤ smin B := Real.sqrt_nonneg _

lemma smin_sq (B : Matrix κ ι ℝ) : smin B ^ 2 = lamMin (Bᵀ * B) := Real.sq_sqrt (lamMin_gram_nonneg B)

/-- The variational meaning of `σ_min`: it is the largest `s ≥ 0` with `s ‖x‖ ≤ ‖B x‖` for all `x`. -/
theorem smin_isGreatest [Nonempty ι] (B : Matrix κ ι ℝ) :
    IsGreatest {s : ℝ | 0 ≤ s ∧ ∀ x : ι → ℝ, s ^ 2 * ∑ i, x i ^ 2 ≤ ∑ i, (B *ᵥ x) i ^ 2} (smin B) := by
  refine ⟨⟨smin_nonneg B, fun x => ?_⟩, fun s hs => ?_⟩
  · rw [smin_sq]; exact lamMin_gram_mul_le B x
  · refine (sq_le_sq₀ hs.1 (smin_nonneg B)).1 ?_
    rw [smin_sq]; exact le_lamMin_gram hs.2

/-- The operator norm of a left inverse is at most its Frobenius norm. -/
theorem form_of_left_inverse [DecidableEq κ] {D : Matrix κ ι ℝ} {E : Matrix ι κ ℝ} (hE : E * D = 1) (x : ι → ℝ) (c : ι) :
    x c ^ 2 ≤ (∑ k, E c k ^ 2) * ∑ i, (D *ᵥ x) i ^ 2 := by
  have h : x c = ∑ k, E c k * (D *ᵥ x) k := by
    have : (E *ᵥ (D *ᵥ x)) c = x c := by rw [mulVec_mulVec, hE, one_mulVec]
    rw [← this]; rfl
  rw [h]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end Defs

end VolumeGap
