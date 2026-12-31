/-
Singular values of a real square matrix: the variational bound for the last one, and for a 2x2 matrix
the two values `‖M‖` and `|det M|/‖M‖`.
-/
import VolumeGap.AppHCone

namespace VolumeGap.AppH

open Matrix Finset Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma vnorm_eq_dot {ι : Type*} [Fintype ι] (v : ι → ℝ) : vnorm v ^ 2 = v ⬝ᵥ v := by
  rw [vnorm_sq, dotProduct]; exact sum_congr rfl fun i _ => sq _

lemma vnorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) : vnorm (c • v) = |c| * vnorm v := by
  rw [vnorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, vnorm]

lemma vnorm_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} (h : v ≠ 0) : 0 < vnorm v := by
  rw [vnorm, norm_pos_iff]
  exact fun h0 => h ((WithLp.toLp_eq_zero 2).1 h0)

omit [DecidableEq ι] in
/-- `‖M v‖ = σ ‖v‖` if `Mᵀ M v = σ² v`. -/
lemma vnorm_of_sing {M : Matrix ι ι ℝ} {v : ι → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (h : (Mᵀ * M) *ᵥ v = σ ^ 2 • v) :
    vnorm (M *ᵥ v) = σ * vnorm v := by
  rw [← sq_eq_sq₀ (vnorm_nonneg _) (mul_nonneg hσ (vnorm_nonneg _)), mul_pow, vnorm_eq_dot, vnorm_eq_dot,
    dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, smul_dotProduct, smul_eq_mul]

lemma adjoint_comp_eq (M : Matrix ι ι ℝ) :
    (toEuclideanLin M).adjoint ∘ₗ toEuclideanLin M = toEuclideanLin (Mᵀ * M) := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  ext v : 1
  simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]

omit [DecidableEq ι] in
lemma finrank_euclid : finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace

lemma smin_nonneg (M : Matrix ι ι ℝ) : 0 ≤ smin M := LinearMap.singularValues_nonneg _ _

/-- The smallest singular value is attained at a unit vector `v` with `Mᵀ M v = s_min² v`. -/
theorem exists_smin [Nonempty ι] (M : Matrix ι ι ℝ) :
    ∃ v : ι → ℝ, vnorm v = 1 ∧ (Mᵀ * M) *ᵥ v = smin M ^ 2 • v := by
  have hc : Fintype.card ι - 1 < finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclid]; have := Fintype.card_pos (α := ι); omega
  obtain ⟨w, hw⟩ := ((toEuclideanLin M).hasEigenvalue_adjoint_comp_self_sq_singularValues hc).exists_hasEigenvector
  have h1 := hw.apply_eq_smul
  rw [adjoint_comp_eq] at h1
  have h2 : (Mᵀ * M) *ᵥ WithLp.ofLp w = smin M ^ 2 • WithLp.ofLp w := congrArg WithLp.ofLp h1
  have h0 : WithLp.ofLp w ≠ 0 := fun h => hw.2 ((WithLp.ofLp_eq_zero 2).1 h)
  refine ⟨(vnorm (WithLp.ofLp w))⁻¹ • WithLp.ofLp w, ?_, ?_⟩
  · rw [vnorm_smul, abs_of_nonneg (inv_nonneg.2 (vnorm_nonneg _)), inv_mul_cancel₀ (vnorm_pos h0).ne']
  · rw [mulVec_smul, h2, smul_comm]

/-- `s_min(M) ‖v‖ ≤ ‖M v‖`. -/
theorem smin_le (M : Matrix ι ι ℝ) (v : ι → ℝ) : smin M * vnorm v ≤ vnorm (M *ᵥ v) := by
  set T := toEuclideanLin M with hT
  set hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis finrank_euclid with hb
  set x : EuclideanSpace ℝ ι := WithLp.toLp 2 v with hx
  have h1 : ‖T x‖ ^ 2 = ∑ i : Fin (Fintype.card ι), T.singularValues i ^ 2 * inner ℝ (b i) x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
      ← b.sum_inner_mul_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [← hS (b i) x, hS.apply_eigenvectorBasis, ← T.sq_singularValues_fin finrank_euclid i, inner_smul_left,
      real_inner_comm x]
    simp; ring
  have h2 : ‖x‖ ^ 2 = ∑ i : Fin (Fintype.card ι), inner ℝ (b i) x ^ 2 := by
    rw [← b.sum_sq_norm_inner_right x]; simp
  change smin M * ‖x‖ ≤ ‖T x‖
  rw [← sq_le_sq₀ (mul_nonneg (smin_nonneg _) (norm_nonneg _)) (norm_nonneg _), mul_pow, h1, h2, mul_sum]
  refine sum_le_sum fun i _ => ?_
  gcongr
  · exact smin_nonneg _
  · exact T.singularValues_antitone (by have := i.2; omega)

/-! ### The case 2x2 -/

/-- For a nonzero 2x2 matrix the smaller singular value is `|det M|/‖M‖`. -/
theorem smin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ≠ 0) : smin M = |M.det| / opNorm M := by
  have hop : 0 < opNorm M := by
    rw [opNorm, norm_pos_iff]
    intro h
    refine hM (toEuclideanLin.injective ?_)
    rw [map_zero]
    exact LinearMap.toContinuousLinearMap.injective (h.trans (map_zero _).symm)
  -- the rotation by a right angle exchanges the two singular vectors
  have adj : ∀ v w : Fin 2 → ℝ, (M *ᵥ v) 0 * (M *ᵥ w) 1 - (M *ᵥ v) 1 * (M *ᵥ w) 0 =
      M.det * (v 0 * w 1 - v 1 * w 0) := by
    intro v w; simp [mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]; ring
  have cs : ∀ v w : Fin 2 → ℝ, |v 0 * w 1 - v 1 * w 0| ≤ vnorm v * vnorm w := by
    intro v w
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _))
    rw [mul_pow, vnorm_sq, vnorm_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1)]
  let J : (Fin 2 → ℝ) → Fin 2 → ℝ := fun v => ![-v 1, v 0]
  have hJ : ∀ v, vnorm (J v) = vnorm v := fun v => by
    rw [← sq_eq_sq₀ (vnorm_nonneg _) (vnorm_nonneg _), vnorm_sq, vnorm_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [J]; ring
  have hJ2 : ∀ v, v 0 * J v 1 - v 1 * J v 0 = vnorm v ^ 2 := fun v => by
    rw [vnorm_sq, Fin.sum_univ_two]; simp [J]; ring
  -- `|det| ‖v‖ ≤ ‖M v‖ ‖M‖`
  have low : ∀ v, |M.det| * vnorm v ^ 2 ≤ vnorm (M *ᵥ v) * (opNorm M * vnorm v) := fun v => by
    have h1 := cs (M *ᵥ v) (M *ᵥ J v)
    rw [adj, hJ2, abs_mul, abs_of_nonneg (sq_nonneg (vnorm v))] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (vnorm_nonneg _))
    rw [← hJ v]; exact vnorm_mulVec_le _ _
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hop]
    -- `‖M w‖ smin ≤ |det| ‖w‖`
    have hi : ∀ w, smin M * vnorm (M *ᵥ w) ≤ |M.det| * vnorm w := by
      intro w
      rcases eq_or_ne M.det 0 with h0 | h0
      · obtain ⟨v, hv, hv'⟩ := exists_mulVec_eq_zero_iff.2 h0
        have h1 := smin_le M v
        rw [hv', show vnorm (0 : Fin 2 → ℝ) = 0 by simp [vnorm]] at h1
        have h2 : smin M = 0 := le_antisymm (by nlinarith [vnorm_pos hv]) (smin_nonneg _)
        rw [h2, h0]; simp
      · obtain ⟨z, hz⟩ : ∃ z, M *ᵥ z = J (M *ᵥ w) := by
          refine ⟨M⁻¹ *ᵥ J (M *ᵥ w), ?_⟩
          rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0), one_mulVec]
        have h1 := adj w z
        rw [hz, hJ2] at h1
        have h2 := smin_le M z
        rw [hz, hJ] at h2
        have h3 : vnorm (M *ᵥ w) ^ 2 ≤ |M.det| * (vnorm w * vnorm z) := by
          rw [← abs_of_nonneg (sq_nonneg (vnorm (M *ᵥ w))), h1, abs_mul]
          exact mul_le_mul_of_nonneg_left (cs _ _) (abs_nonneg _)
        rcases (vnorm_nonneg (M *ᵥ w)).eq_or_lt with h4 | h4
        · rw [← h4, mul_zero]; exact mul_nonneg (abs_nonneg _) (vnorm_nonneg _)
        · refine le_of_mul_le_mul_right ?_ h4
          have := smin_nonneg M
          calc smin M * vnorm (M *ᵥ w) * vnorm (M *ᵥ w) = smin M * vnorm (M *ᵥ w) ^ 2 := by ring
            _ ≤ smin M * (|M.det| * (vnorm w * vnorm z)) := by gcongr
            _ = |M.det| * vnorm w * (smin M * vnorm z) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (vnorm_nonneg _))
    rcases (smin_nonneg M).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact abs_nonneg _
    · rw [mul_comm, ← le_div_iff₀ h0]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ h0, mul_comm]
      exact hi (WithLp.ofLp x)
  · obtain ⟨v, hv, hv'⟩ := exists_smin M
    have h1 := low v
    rw [vnorm_of_sing (smin_nonneg _) hv', hv] at h1
    rw [div_le_iff₀ hop]
    simpa using h1

end VolumeGap.AppH
