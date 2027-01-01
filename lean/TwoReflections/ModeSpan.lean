/-
"Two Reflections at Fixed Common Spin", the wave: a vector with a small residual lies close to the span of the eigenvectors that are not far away.
-/
import TwoReflections.ModeProj

namespace TwoReflections.Mode

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

lemma coef_basis (hM : M.IsHermitian) (j k : ι) : coef hM (fun i => ((hM.eigenvectorBasis k i : ℝ) : ℂ)) j = if j = k then 1 else 0 := by
  have h := hM.eigenvectorBasis.inner_eq_ite j k
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [star_trivial, dotProduct] at h
  unfold coef
  have e : ∑ i, ((hM.eigenvectorBasis j i : ℝ) : ℂ) * ((hM.eigenvectorBasis k i : ℝ) : ℂ) = ((∑ i, hM.eigenvectorBasis k i * hM.eigenvectorBasis j i : ℝ) : ℂ) := by
    push_cast; exact sum_congr rfl fun i _ => mul_comm _ _
  rw [e, h]
  split_ifs <;> simp

/-- A unit vector at a simple eigenvalue. -/
lemma unit_line (hM : M.IsHermitian) {u : ι → ℂ} {μ : ℝ} {j₀ : ι} (hj : ∀ j ≠ j₀, hM.eigenvalues j ≠ μ) (hu : ∀ i, ∑ j, (M i j : ℂ) * u j = μ * u i)
    (hu1 : ∑ i, ‖u i‖ ^ 2 = 1) : ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ i, u i = d * ((hM.eigenvectorBasis j₀ i : ℝ) : ℂ) := by
  have hd0 : ∀ j ≠ j₀, coef hM u j = 0 := fun j hj0 => by
    have h1 := coef_mul hM u j
    simp only [hu] at h1
    have h2 : coef hM (fun i => (μ : ℂ) * u i) j = μ * coef hM u j := by
      simp only [coef, mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [h2] at h1
    have h3 : ((hM.eigenvalues j - μ : ℝ) : ℂ) * coef hM u j = 0 := by push_cast; linear_combination -h1
    exact (mul_eq_zero.1 h3).resolve_left (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (hj j hj0)))
  have pu : ∑ j, ‖coef hM u j‖ ^ 2 = 1 := (parseval hM u).trans hu1
  refine ⟨coef hM u j₀, ?_, fun i => ?_⟩
  · rw [← sum_erase_add _ _ (mem_univ j₀), sum_eq_zero fun j hj1 => by rw [hd0 j (ne_of_mem_erase hj1)]; simp, zero_add] at pu
    nlinarith [norm_nonneg (coef hM u j₀), sq_nonneg (‖coef hM u j₀‖ - 1)]
  · have h1 := parseval hM fun i => u i - coef hM u j₀ * ((hM.eigenvectorBasis j₀ i : ℝ) : ℂ)
    rw [sum_eq_zero fun j _ => by
      rw [coef_sub, coef_basis]
      split_ifs with h
      · rw [h]; simp
      · rw [hd0 j h]; simp] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1.symm i (mem_univ i)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-- **The part of `W` off the span of the near eigenvectors.** -/
theorem span_rest (hM : M.IsHermitian) {W : ι → ℂ} {t g r : ℝ} (hg : 0 < g) (hres : ∑ i, ‖∑ j, (M i j : ℂ) * W j - t * W i‖ ^ 2 ≤ r)
    {T : Finset ℕ} {j₀ : ℕ → ι} (hinj : Set.InjOn j₀ T) (hfar : ∀ j, (∀ k ∈ T, j ≠ j₀ k) → g ≤ |hM.eigenvalues j - t|)
    {u : ℕ → ι → ℂ} (hu : ∀ k ∈ T, ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ i, u k i = d * ((hM.eigenvectorBasis (j₀ k) i : ℝ) : ℂ)) :
    ∑ i, ‖W i - ∑ k ∈ T, (∑ s, (starRingEnd ℂ) (u k s) * W s) * u k i‖ ^ 2 ≤ r / g ^ 2 := by
  set V : ι → ℂ := fun i => W i - ∑ k ∈ T, (∑ s, (starRingEnd ℂ) (u k s) * W s) * u k i with hV
  have e1 : ∀ k ∈ T, ∀ i, (∑ s, (starRingEnd ℂ) (u k s) * W s) * u k i = coef hM W (j₀ k) * ((hM.eigenvectorBasis (j₀ k) i : ℝ) : ℂ) := fun k hk i => by
    obtain ⟨d, hd, h⟩ := hu k hk
    have hdd : (starRingEnd ℂ) d * d = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]; norm_num
    have h1 : ∑ s, (starRingEnd ℂ) (u k s) * W s = (starRingEnd ℂ) d * coef hM W (j₀ k) := by
      unfold coef
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [h s, map_mul, Complex.conj_ofReal]; ring
    rw [h1, h i]
    linear_combination (coef hM W (j₀ k) * ((hM.eigenvectorBasis (j₀ k) i : ℝ) : ℂ)) * hdd
  have e2 : ∀ j, coef hM V j = coef hM W j - ∑ k ∈ T, coef hM W (j₀ k) * (if j = j₀ k then 1 else 0) := fun j => by
    have h1 : ∀ i, V i = W i - ∑ k ∈ T, coef hM W (j₀ k) * ((hM.eigenvectorBasis (j₀ k) i : ℝ) : ℂ) := fun i => by
      simp only [hV]; rw [sum_congr rfl fun k hk => e1 k hk i]
    conv_lhs => unfold coef
    simp only [h1, mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← coef_basis hM j (j₀ k)]
    unfold coef
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have e3 : ∀ j, g ^ 2 * ‖coef hM V j‖ ^ 2 ≤ ‖coef hM (fun i => ∑ k, (M i k : ℂ) * W k - t * W i) j‖ ^ 2 := fun j => by
    have h2 : coef hM (fun i => ∑ k, (M i k : ℂ) * W k - t * W i) j = ((hM.eigenvalues j - t : ℝ) : ℂ) * coef hM W j := by
      rw [coef_sub, coef_mul]; push_cast; ring
    rw [h2, e2]
    by_cases hj : ∃ k ∈ T, j = j₀ k
    · obtain ⟨k, hk, rfl⟩ := hj
      have h3 : ∑ k' ∈ T, coef hM W (j₀ k') * (if j₀ k = j₀ k' then 1 else 0) = coef hM W (j₀ k) := by
        rw [sum_eq_single_of_mem k hk fun k' hk' hne => by
          rw [ite_eq_right fun h => hne (hinj hk' hk h.symm), mul_zero]]
        simp
      rw [h3, sub_self, norm_zero]
      have := sq_nonneg ‖((hM.eigenvalues (j₀ k) - t : ℝ) : ℂ) * coef hM W (j₀ k)‖
      linarith
    · push Not at hj
      rw [sum_eq_zero fun k hk => by rw [ite_eq_right (hj k hk), mul_zero], sub_zero, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le (hfar j hj) 2) (sq_nonneg _)
  rw [le_div_iff₀ (by positivity), ← parseval hM V, mul_comm, mul_sum]
  exact (sum_le_sum fun j _ => e3 j).trans ((parseval hM _).trans_le hres)

/-- The level next to `t`. -/
lemma level_near (hM : M.IsHermitian) {W : ι → ℂ} {t g ε μ : ℝ} (hW : 0 < ∑ i, ‖W i‖ ^ 2) (hε : 0 ≤ ε)
    (hres : ∑ i, ‖∑ j, (M i j : ℂ) * W j - t * W i‖ ^ 2 ≤ ε ^ 2 * ∑ i, ‖W i‖ ^ 2) {j₀ : ι} (h0 : hM.eigenvalues j₀ = μ) (hj : ∀ j ≠ j₀, g ≤ |hM.eigenvalues j - t|)
    (hμ : |μ - t| < g) : |μ - t| ≤ ε := by
  have hne : W ≠ 0 := by rintro rfl; simp at hW
  obtain ⟨j, h⟩ := exists_eigenvalue hM hne hε hres
  by_cases hjj : j = j₀
  · rw [← h0, ← hjj]; exact h
  · exact hμ.le.trans ((hj j hjj).trans h)

end TwoReflections.Mode
