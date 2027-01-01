/-
"Two Reflections at Fixed Common Spin", the wave: a vector with a small residual is close to the eigenvector if the other eigenvalues are far.
-/
import TwoReflections.ModeSpec

namespace TwoReflections.Mode

open Matrix Finset

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- The coefficient of a complex vector in the real eigenbasis. -/
noncomputable def coef (hM : M.IsHermitian) (v : ι → ℂ) (j : ι) : ℂ := ∑ i, ((hM.eigenvectorBasis j i : ℝ) : ℂ) * v i

lemma coef_re (hM : M.IsHermitian) (v : ι → ℂ) (j : ι) : (coef hM v j).re = inner ℝ (hM.eigenvectorBasis j) (WithLp.toLp 2 fun i => (v i).re) ∧
    (coef hM v j).im = inner ℝ (hM.eigenvectorBasis j) (WithLp.toLp 2 fun i => (v i).im) := by
  constructor <;> simp [coef, PiLp.inner_apply, mul_comm]

lemma parseval (hM : M.IsHermitian) (v : ι → ℂ) : ∑ j, ‖coef hM v j‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h : ∀ w : ι → ℝ, ∑ j, (inner ℝ (hM.eigenvectorBasis j) (WithLp.toLp 2 w)) ^ 2 = ∑ i, w i ^ 2 := fun w => by
    have h1 := hM.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 w)
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [h1, EuclideanSpace.norm_sq_eq]
    simp
  simp only [hn, sum_add_distrib, coef_re, h]

lemma coef_sub (hM : M.IsHermitian) (v w : ι → ℂ) (c : ℂ) (j : ι) : coef hM (fun i => v i - c * w i) j = coef hM v j - c * coef hM w j := by
  simp only [coef, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

lemma coef_mul (hM : M.IsHermitian) (v : ι → ℂ) (j : ι) : coef hM (fun i => ∑ k, (M i k : ℂ) * v k) j = hM.eigenvalues j * coef hM v j := by
  have h : ∀ k, ∑ i, hM.eigenvectorBasis j i * M i k = hM.eigenvalues j * hM.eigenvectorBasis j k := fun k => by
    have h1 := congrFun (hM.mulVec_eigenvectorBasis j) k
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← hM.apply i k, star_trivial]
  unfold coef
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) (h k)
  push_cast at h2
  rw [← mul_assoc, ← h2, sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- **The eigenvector next to a quasi-mode.** -/
theorem near_eigenvector (hM : M.IsHermitian) {W u : ι → ℂ} {t ε g μ : ℝ} (hW : 0 < ∑ i, ‖W i‖ ^ 2) (hg : 0 < g) (hε : 0 ≤ ε)
    (hres : ∑ i, ‖∑ j, (M i j : ℂ) * W j - t * W i‖ ^ 2 ≤ ε ^ 2 * ∑ i, ‖W i‖ ^ 2) {j₀ : ι} (hj : ∀ j ≠ j₀, g ≤ |hM.eigenvalues j - t|)
    (hμ : |μ - t| < g) (hu : ∀ i, ∑ j, (M i j : ℂ) * u j = μ * u i) (hu1 : ∑ i, ‖u i‖ ^ 2 = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∑ i, ‖u i - z * ((√(∑ i, ‖W i‖ ^ 2))⁻¹ * W i)‖ ^ 2 ≤ 2 * (ε / g) ^ 2 := by
  set c := coef hM W with hc
  set d := coef hM u with hd
  set N2 := ∑ i, ‖W i‖ ^ 2 with hN2
  have pW : ∑ j, ‖c j‖ ^ 2 = N2 := parseval hM W
  have pu : ∑ j, ‖d j‖ ^ 2 = 1 := (parseval hM u).trans hu1
  have hd0 : ∀ j ≠ j₀, d j = 0 := fun j hj0 => by
    have h1 := coef_mul hM u j
    simp only [hu] at h1
    have h2 : coef hM (fun i => (μ : ℂ) * u i) j = μ * d j := by
      simp only [hd, coef, mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [h2] at h1
    have h3 : ((hM.eigenvalues j - μ : ℝ) : ℂ) * d j = 0 := by push_cast; linear_combination -h1
    refine (mul_eq_zero.1 h3).resolve_left (Complex.ofReal_ne_zero.2 fun h4 => ?_)
    have h5 := hj j hj0
    rw [sub_eq_zero.1 h4] at h5
    linarith
  have hdj : ‖d j₀‖ = 1 := by
    rw [← sum_erase_add _ _ (mem_univ j₀), sum_eq_zero fun j hj1 => by rw [hd0 j (ne_of_mem_erase hj1)]; simp, zero_add] at pu
    nlinarith [norm_nonneg (d j₀), sq_nonneg (‖d j₀‖ - 1)]
  -- the part of `W` off the eigenvector
  set X := ∑ j ∈ univ.erase j₀, ‖c j‖ ^ 2 with hX
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : X + ‖c j₀‖ ^ 2 = N2 := by rw [hX, sum_erase_add _ _ (mem_univ j₀), pW]
  have hXb : X ≤ (ε / g) ^ 2 * N2 := by
    have h1 := parseval hM fun i => ∑ j, (M i j : ℂ) * W j - t * W i
    have h2 : ∀ j, coef hM (fun i => ∑ k, (M i k : ℂ) * W k - t * W i) j = ((hM.eigenvalues j - t : ℝ) : ℂ) * c j := fun j => by
      rw [coef_sub hM (fun i => ∑ k, (M i k : ℂ) * W k) W t j, coef_mul]; push_cast; ring
    simp only [h2] at h1
    have h3 : g ^ 2 * X ≤ ε ^ 2 * N2 := by
      refine le_trans ?_ (h1.le.trans hres)
      rw [hX, mul_sum]
      refine le_trans (sum_le_sum fun j hj1 => ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _)
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le (hj j (ne_of_mem_erase hj1)) 2) (sq_nonneg _)
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  set s := √N2 with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hW
  have hss : s ^ 2 = N2 := Real.sq_sqrt hW.le
  obtain ⟨z, hz, hzc⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ z * c j₀ = ‖c j₀‖ * d j₀ := by
    by_cases h0 : c j₀ = 0
    · exact ⟨1, norm_one, by rw [h0]; simp⟩
    · have hn : ‖c j₀‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨‖c j₀‖ * d j₀ / c j₀, ?_, div_mul_cancel₀ _ h0⟩
      rw [norm_div, norm_mul, Complex.norm_real, norm_norm, hdj, mul_one, div_self hn]
  refine ⟨z, hz, ?_⟩
  have e1 : ∀ i, u i - z * (((s⁻¹ : ℝ) : ℂ) * W i) = u i - (z * ((s : ℝ) : ℂ)⁻¹) * W i := fun i => by push_cast; ring
  simp_rw [e1]
  rw [← parseval hM fun i => u i - (z * ((s : ℝ) : ℂ)⁻¹) * W i]
  simp only [coef_sub hM u W]
  rw [← sum_erase_add _ _ (mem_univ j₀)]
  have q1 : ∑ j ∈ univ.erase j₀, ‖coef hM u j - z * ((s : ℝ) : ℂ)⁻¹ * coef hM W j‖ ^ 2 = X / N2 := by
    rw [hX, sum_div]
    refine sum_congr rfl fun j hj1 => ?_
    rw [← hd, hd0 j (ne_of_mem_erase hj1), zero_sub, norm_neg, norm_mul, norm_mul, hz, one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs0.le, mul_pow, inv_pow, hss]
    exact (div_eq_inv_mul _ _).symm
  have q2 : ‖coef hM u j₀ - z * ((s : ℝ) : ℂ)⁻¹ * coef hM W j₀‖ = 1 - ‖c j₀‖ / s := by
    have h1 : coef hM u j₀ - z * ((s : ℝ) : ℂ)⁻¹ * coef hM W j₀ = ((1 - ‖c j₀‖ / s : ℝ) : ℂ) * d j₀ := by
      push_cast; rw [← hd, ← hc]; linear_combination (-((s : ℝ) : ℂ)⁻¹) * hzc
    have h2 : ‖c j₀‖ ≤ s := by rw [hs]; exact Real.le_sqrt_of_sq_le (by linarith)
    rw [h1, norm_mul, hdj, mul_one, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hs0).2 h2))]
  rw [q1, q2]
  have h3 : X / N2 ≤ (ε / g) ^ 2 := (div_le_iff₀ hW).2 hXb
  set a := ‖c j₀‖ / s with ha
  have ha0 : 0 ≤ a := by positivity
  have h4 : a ^ 2 = 1 - X / N2 := by rw [ha, div_pow, hss, eq_sub_iff_add_eq, ← add_div, add_comm, hsplit, div_self hW.ne']
  have h5 : a ≤ 1 := by nlinarith [div_nonneg hX0 hW.le]
  nlinarith

/-- An interval that separates the level `i` from its neighbours contains exactly one eigenvalue. -/
theorem one_eigenvalue (hM : M.IsHermitian) {i : ℕ} {lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo < HalfStrip.level M i) (h2 : HalfStrip.level M i < hi)
    (h3 : hi < HalfStrip.level M (i + 1)) (h4 : i ≠ 0 → HalfStrip.level M (i - 1) < lo) (h5 : i ≠ 0 → 0 < HalfStrip.level M (i - 1)) :
    ∃ j₀, hM.eigenvalues j₀ = HalfStrip.level M i ∧ ∀ j ≠ j₀, hM.eigenvalues j ≤ lo ∨ hi < hM.eigenvalues j := by
  classical
  have hc : ∀ x, SquareRootGrowth.levelCount M x = (univ.filter fun j => 0 < hM.eigenvalues j ∧ hM.eigenvalues j ≤ x).card := fun x => by
    unfold SquareRootGrowth.levelCount
    rw [dite_eq_left hM]
  have mono : ∀ {x y}, x ≤ y → SquareRootGrowth.levelCount M x ≤ SquareRootGrowth.levelCount M y := fun {x y} hxy => by
    rw [hc, hc]
    exact card_le_card fun j hj => by
      rw [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1, hj.2.2.trans hxy⟩
  have bdd : ∀ k, BddBelow {x | k < SquareRootGrowth.levelCount M x} := fun k => ⟨0, fun x hx => (Count.levelCount_pos (pos_of_gt hx)).le⟩
  have up : ∀ k x, x < HalfStrip.level M k → SquareRootGrowth.levelCount M x ≤ k := fun k x hx => by
    by_contra! h
    exact absurd (csInf_le (bdd k) h) (not_le.2 hx)
  have low : ∀ k x, 0 < HalfStrip.level M k → HalfStrip.level M k < x → k < SquareRootGrowth.levelCount M x := fun k x hk hx => by
    have hne : {x | k < SquareRootGrowth.levelCount M x}.Nonempty := by
      by_contra h
      unfold HalfStrip.level at hk
      rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sInf_empty] at hk
      exact lt_irrefl _ hk
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
    exact lt_of_lt_of_le hy (mono hyx.le)
  have c1 : SquareRootGrowth.levelCount M lo = i := by
    refine le_antisymm (up i lo h1) ?_
    by_cases hi0 : i = 0
    · omega
    · have := low (i - 1) lo (h5 hi0) (h4 hi0); omega
  have c2 : SquareRootGrowth.levelCount M hi = i + 1 := le_antisymm (up _ _ h3) (low i hi (h0.trans_lt h1) h2)
  rw [hc] at c1 c2
  have hsub : (univ.filter fun j => 0 < hM.eigenvalues j ∧ hM.eigenvalues j ≤ lo) ⊆ univ.filter fun j => 0 < hM.eigenvalues j ∧ hM.eigenvalues j ≤ hi := fun j hj => by
    rw [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1, hj.2.2.trans (h1.trans h2).le⟩
  have hcard := card_sdiff_of_subset hsub
  rw [c1, c2, Nat.add_sub_cancel_left] at hcard
  obtain ⟨j₀, hj₀⟩ := card_eq_one.1 hcard
  have mem : ∀ j, lo < hM.eigenvalues j → hM.eigenvalues j ≤ hi → j = j₀ := fun j a1 a2 => by
    have : j ∈ ({j₀} : Finset ι) := by
      rw [← hj₀, mem_sdiff, mem_filter, mem_filter]
      exact ⟨⟨mem_univ _, h0.trans_lt a1, a2⟩, fun h => absurd h.2.2 (not_le.2 a1)⟩
    exact mem_singleton.1 this
  refine ⟨j₀, ?_, fun j hj => ?_⟩
  · have hm : j₀ ∈ ({j₀} : Finset ι) := mem_singleton_self _
    rw [← hj₀, mem_sdiff, mem_filter, mem_filter] at hm
    obtain ⟨⟨-, b1, b2⟩, b3⟩ := hm
    have b4 : lo < hM.eigenvalues j₀ := by by_contra! h; exact b3 ⟨mem_univ _, b1, h⟩
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy => ?_) ?_
    · -- the count below `y` is already `i + 1`
      by_contra! h
      have k1 := low i (min y hi) (h0.trans_lt h1) (lt_min hy h2)
      have k2 : SquareRootGrowth.levelCount M (min y hi) ≤ i := by
        rw [hc, ← c1]
        refine card_le_card fun j hj => ?_
        rw [mem_filter] at hj ⊢
        refine ⟨hj.1, hj.2.1, ?_⟩
        by_contra! h6
        have := mem j h6 (hj.2.2.trans (min_le_right _ _))
        rw [this] at hj
        exact absurd (hj.2.2.trans (min_le_left _ _)) (not_le.2 h)
      omega
    · by_contra! h
      have k1 := up i _ h
      have k2 : SquareRootGrowth.levelCount M hi ≤ SquareRootGrowth.levelCount M (hM.eigenvalues j₀) := by
        rw [hc, hc]
        refine card_le_card fun j hj => ?_
        rw [mem_filter] at hj ⊢
        refine ⟨hj.1, hj.2.1, ?_⟩
        rcases le_or_gt (hM.eigenvalues j) lo with h6 | h6
        · exact h6.trans b4.le
        · rw [mem j h6 hj.2.2]
      rw [← hc] at c2
      omega
  · by_contra! h
    exact hj (mem j h.1 h.2)

end

end TwoReflections.Mode
