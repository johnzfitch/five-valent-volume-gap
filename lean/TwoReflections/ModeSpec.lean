/-
"Two Reflections at Fixed Common Spin", Section 5: from a vector with a small residual to a level of a real symmetric matrix.
-/
import TwoReflections.CountList
import Mathlib.Analysis.Matrix.Spectrum

namespace TwoReflections.Mode

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- An approximate eigenvector gives an eigenvalue. -/
theorem exists_eigenvalue_real (hM : M.IsHermitian) {w : ι → ℝ} (hw : w ≠ 0) {t ε : ℝ} (hε : 0 ≤ ε)
    (h : ∑ i, ((M *ᵥ w) i - t * w i) ^ 2 ≤ ε ^ 2 * ∑ i, w i ^ 2) : ∃ i, |hM.eigenvalues i - t| ≤ ε := by
  by_contra! hcon
  set b := hM.eigenvectorBasis
  let W : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  let V : EuclideanSpace ℝ ι := WithLp.toLp 2 (M *ᵥ w - t • w)
  have h1 : ∀ i, inner ℝ (b i) V = (hM.eigenvalues i - t) * inner ℝ (b i) W := fun i => by
    have h2 : M *ᵥ (b i).ofLp = hM.eigenvalues i • (b i).ofLp := hM.mulVec_eigenvectorBasis i
    have h3 : (b i).ofLp ⬝ᵥ (M *ᵥ w) = (M *ᵥ (b i).ofLp) ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
      congr 2
    have h4 : ∀ u : EuclideanSpace ℝ ι, inner ℝ (b i) u = (b i).ofLp ⬝ᵥ u.ofLp := fun u => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
    rw [h4, h4]
    change (b i).ofLp ⬝ᵥ (M *ᵥ w - t • w) = _ * ((b i).ofLp ⬝ᵥ w)
    rw [dotProduct_sub, h3, h2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h5 : ∑ i, inner ℝ (b i) V ^ 2 = ∑ i, ((M *ᵥ w) i - t * w i) ^ 2 := by
    have := b.sum_sq_norm_inner_right V
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [this, EuclideanSpace.real_norm_sq_eq]
    rfl
  have h6 : ∑ i, inner ℝ (b i) W ^ 2 = ∑ i, w i ^ 2 := by
    have := b.sum_sq_norm_inner_right W
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [this, EuclideanSpace.real_norm_sq_eq]
  rw [← h5, ← h6, mul_sum] at h
  obtain ⟨i, hi⟩ : ∃ i, inner ℝ (b i) W ≠ 0 := by
    by_contra! h0
    have h7 : ∑ i, w i ^ 2 = 0 := by rw [← h6]; exact sum_eq_zero fun i _ => by rw [h0 i]; ring
    exact hw (funext fun i => pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i)).1 h7 i (mem_univ i)))
  refine absurd h (not_le.2 (sum_lt_sum (fun i _ => ?_) ⟨i, mem_univ _, ?_⟩))
  · rw [h1, mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs (hM.eigenvalues i - t)]; exact pow_le_pow_left₀ hε (hcon i).le 2) (sq_nonneg _)
  · rw [h1, mul_pow]
    exact mul_lt_mul_of_pos_right (by rw [← sq_abs (hM.eigenvalues i - t)]; exact pow_lt_pow_left₀ (hcon i) hε two_ne_zero) (by positivity)

/-- The same for a complex vector. -/
theorem exists_eigenvalue (hM : M.IsHermitian) {w : ι → ℂ} (hw : w ≠ 0) {t ε : ℝ} (hε : 0 ≤ ε)
    (h : ∑ i, ‖∑ j, (M i j : ℂ) * w j - t * w i‖ ^ 2 ≤ ε ^ 2 * ∑ i, ‖w i‖ ^ 2) : ∃ i, |hM.eigenvalues i - t| ≤ ε := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : ∀ i, (∑ j, (M i j : ℂ) * w j - t * w i).re = (M *ᵥ fun j => (w j).re) i - t * (w i).re := fun i => by
    simp [mulVec, dotProduct]
  have him : ∀ i, (∑ j, (M i j : ℂ) * w j - t * w i).im = (M *ᵥ fun j => (w j).im) i - t * (w i).im := fun i => by
    simp [mulVec, dotProduct]
  simp only [hn, hre, him, sum_add_distrib, mul_add] at h
  by_cases h1 : (fun j => (w j).re) = 0
  · have h2 : (fun j => (w j).im) ≠ 0 := fun h2 => hw (funext fun j => Complex.ext (congrFun h1 j) (congrFun h2 j))
    refine exists_eigenvalue_real hM h2 hε ?_
    rw [h1] at h
    have h3 : ∀ i, (w i).re = 0 := fun i => congrFun h1 i
    simpa [h3] using h
  · by_cases h2 : ∑ i, ((M *ᵥ fun j => (w j).re) i - t * (w i).re) ^ 2 ≤ ε ^ 2 * ∑ i, (w i).re ^ 2
    · exact exists_eigenvalue_real hM h1 hε h2
    · have h3 : ∑ i, ((M *ᵥ fun j => (w j).im) i - t * (w i).im) ^ 2 < ε ^ 2 * ∑ i, (w i).im ^ 2 := by linarith
      refine exists_eigenvalue_real hM (fun h4 => ?_) hε h3.le
      have h5 : ∀ i, (w i).im = 0 := fun i => congrFun h4 i
      rw [h4] at h3
      simp [h5] at h3

/-- A positive eigenvalue is a level. -/
theorem exists_level (hM : M.IsHermitian) (i : ι) (hi : 0 < hM.eigenvalues i) : ∃ k, HalfStrip.level M k = hM.eigenvalues i := by
  classical
  set μ := hM.eigenvalues i with hμ
  have hc : ∀ x, SquareRootGrowth.levelCount M x = (univ.filter fun j => 0 < hM.eigenvalues j ∧ hM.eigenvalues j ≤ x).card := fun x => by
    unfold SquareRootGrowth.levelCount
    rw [dite_eq_left hM]
  refine ⟨(univ.filter fun j => 0 < hM.eigenvalues j ∧ hM.eigenvalues j < μ).card, ?_⟩
  unfold HalfStrip.level
  have : {x | (univ.filter fun j => 0 < hM.eigenvalues j ∧ hM.eigenvalues j < μ).card < SquareRootGrowth.levelCount M x} = Set.Ici μ := by
    ext x
    rw [Set.mem_ofPred_eq, hc, Set.mem_Ici]
    constructor
    · intro h
      by_contra hx
      refine absurd h (not_lt.2 (card_le_card fun j hj => ?_))
      rw [mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.1, hj.2.2.trans_lt (not_le.1 hx)⟩
    · intro h
      refine card_lt_card ((ssubset_iff_of_subset fun j hj => ?_).2 ⟨i, ?_, ?_⟩)
      · rw [mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.1, hj.2.2.le.trans h⟩
      · exact mem_filter.2 ⟨mem_univ _, hi, h⟩
      · exact fun h2 => lt_irrefl _ (mem_filter.1 h2).2.2
  rw [this, csInf_Ici]

end TwoReflections.Mode
