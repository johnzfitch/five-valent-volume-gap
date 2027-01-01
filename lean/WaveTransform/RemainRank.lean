/-
Theorem 8.1, part 2: the norm of a large rank one operator with a bounded perturbation.
-/
import WaveTransform.TransformMain

namespace WaveTransform.RRank

open Set Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The norm of a symmetric operator is the bound of its quadratic form. -/
theorem norm_le_form {T : H →L[ℝ] H} (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, |inner ℝ (T x) x| ≤ c * ‖x‖ ^ 2) : ‖T‖ ≤ c := by
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hT]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simpa [hx] using hc
  · have : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
    rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_of_pos this, div_le_iff₀ this]
    exact h x

/-- The largest value of a rank one operator with a bounded perturbation. -/
theorem rank_one (e : H) (he : e ≠ 0) (S : H →L[ℝ] H) (hS : ∀ x y, inner ℝ (S x) y = inner ℝ x (S y))
    (K : ℝ → H →L[ℝ] H) {M : ℝ} (hK : ∀ Y x, K Y x = ((Y - M) * inner ℝ e x) • e + S x) :
    Tendsto (fun Y => ‖K Y‖ - ((Y - M) * ‖e‖ ^ 2 + inner ℝ e (S e) / ‖e‖ ^ 2)) atTop (𝓝 0) := by
  have he0 : 0 < ‖e‖ := norm_pos_iff.2 he
  set s := ‖S‖
  have hs : 0 ≤ s := norm_nonneg _
  -- the bound from above
  have up : ∀ Y, M < Y → 8 * s < (Y - M) * ‖e‖ ^ 2 → ‖K Y‖ ≤ (Y - M) * ‖e‖ ^ 2 + inner ℝ e (S e) / ‖e‖ ^ 2 + 8 * s ^ 2 / ((Y - M) * ‖e‖ ^ 2) := by
    intro Y hY hY2
    set t := (Y - M) * ‖e‖ ^ 2 with ht
    have ht0 : 0 < t := by have := sub_pos.2 hY; positivity
    set q := inner ℝ e (S e) / ‖e‖ ^ 2 with hq
    have hqs : |q| ≤ s := by
      rw [hq, abs_div, abs_of_pos (by positivity : 0 < ‖e‖ ^ 2), div_le_iff₀ (by positivity)]
      refine (abs_real_inner_le_norm _ _).trans ?_
      nlinarith [S.le_opNorm e, norm_nonneg e]
    have hB : 0 ≤ t + q + 8 * s ^ 2 / t := by
      have := (abs_le.1 hqs).1
      have : 0 ≤ 8 * s ^ 2 / t := by positivity
      linarith
    have hsym : (K Y).IsSymmetric := fun x y => by
      change inner ℝ (K Y x) y = inner ℝ x (K Y y)
      rw [hK, hK, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hS, real_inner_comm x e]
      simp only [conj_trivial]; ring
    have form : ∀ x, |inner ℝ (K Y x) x| ≤ (t + q + 8 * s ^ 2 / t) * ‖x‖ ^ 2 := by
      intro x
      set c := inner ℝ e x / ‖e‖ ^ 2 with hc
      set z := x - c • e with hz
      have hez : inner ℝ e z = 0 := by
        rw [hz, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hc]; field_simp; ring
      have hx : x = c • e + z := by rw [hz]; abel
      have hx2 : ‖x‖ ^ 2 = c ^ 2 * ‖e‖ ^ 2 + ‖z‖ ^ 2 := by
        rw [hx, norm_add_sq_real, inner_smul_left, hez, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; simp
      have h1 : inner ℝ (K Y x) x = t * (c ^ 2 * ‖e‖ ^ 2) + (c ^ 2 * inner ℝ e (S e) + 2 * c * inner ℝ (S e) z + inner ℝ (S z) z) := by
        have hex : inner ℝ e x = c * ‖e‖ ^ 2 := by rw [hc]; field_simp
        rw [hK, inner_add_left, inner_smul_left, hex, ht]
        have : inner ℝ (S x) x = c ^ 2 * inner ℝ e (S e) + 2 * c * inner ℝ (S e) z + inner ℝ (S z) z := by
          rw [hx, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hS z e, hS e e, real_inner_comm (S e) z]
          simp only [conj_trivial]; ring
        rw [this]; simp only [conj_trivial]; ring
      have a1 : |inner ℝ (S e) z| ≤ s * ‖e‖ * ‖z‖ := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (S.le_opNorm e) (norm_nonneg _))
      have a2 : |inner ℝ (S z) z| ≤ s * ‖z‖ ^ 2 := (abs_real_inner_le_norm _ _).trans (by nlinarith [S.le_opNorm z, norm_nonneg z])
      have a3 : inner ℝ e (S e) = q * ‖e‖ ^ 2 := by rw [hq]; field_simp
      set α := |c| * ‖e‖ with hα
      have hα0 : 0 ≤ α := by positivity
      have hα2 : c ^ 2 * ‖e‖ ^ 2 = α ^ 2 := by rw [hα, mul_pow, sq_abs]
      set β := ‖z‖
      have hβ : 0 ≤ β := norm_nonneg _
      have a4 : |2 * c * inner ℝ (S e) z| ≤ 2 * s * α * β := by
        rw [abs_mul, abs_mul, abs_two, hα]
        have := mul_le_mul_of_nonneg_left a1 (abs_nonneg c)
        nlinarith
      have hq1 := abs_le.1 hqs
      have a5 := abs_le.1 a4
      have a6 := abs_le.1 a2
      have key : 2 * s * α * β ≤ 8 * s ^ 2 / t * α ^ 2 + t / 8 * β ^ 2 := by
        have e1 : 8 * s ^ 2 / t * α ^ 2 + t / 8 * β ^ 2 - 2 * s * α * β = ((8 * s * α - t * β) ^ 2 + 64 * s ^ 2 * α ^ 2 ) / (8 * t) - 8 * s ^ 2 / t * α ^ 2 + 8 * s ^ 2 / t * α ^ 2 * 0 + 0 := by field_simp; ring
        have e2 : ((8 * s * α - t * β) ^ 2 + 64 * s ^ 2 * α ^ 2 ) / (8 * t) - 8 * s ^ 2 / t * α ^ 2 = (8 * s * α - t * β) ^ 2 / (8 * t) := by field_simp; ring
        have e3 : 0 ≤ (8 * s * α - t * β) ^ 2 / (8 * t) := by positivity
        linarith
      have hp : 0 ≤ 8 * s ^ 2 / t := by positivity
      rw [h1, hx2, a3, hα2, show c ^ 2 * (q * ‖e‖ ^ 2) = q * α ^ 2 by rw [← hα2]; ring, abs_le]
      have b1 : 0 ≤ (t + q - s - t / 8) * β ^ 2 := mul_nonneg (by linarith [hq1.1]) (sq_nonneg _)
      have b2 : 0 ≤ (t + q) * α ^ 2 := mul_nonneg (by linarith [hq1.1]) (sq_nonneg _)
      have b3 : 0 ≤ 8 * s ^ 2 / t * β ^ 2 := mul_nonneg hp (sq_nonneg _)
      have b4 : (t + q + 8 * s ^ 2 / t) * (α ^ 2 + β ^ 2) = 2 * ((t + q) * α ^ 2) - (t + q) * α ^ 2 + (t + q - s - t / 8) * β ^ 2 + s * β ^ 2 + t / 8 * β ^ 2 + 8 * s ^ 2 / t * α ^ 2 + 8 * s ^ 2 / t * β ^ 2 := by ring
      rw [b4]
      constructor
      · linarith [a5.1, a6.1]
      · linarith [a5.2, a6.2]
    exact norm_le_form hsym hB form
  -- the bound from below
  have low : ∀ Y, (Y - M) * ‖e‖ ^ 2 + inner ℝ e (S e) / ‖e‖ ^ 2 ≤ ‖K Y‖ := fun Y => by
    have h1 : inner ℝ (K Y e) e = ((Y - M) * ‖e‖ ^ 2 + inner ℝ e (S e) / ‖e‖ ^ 2) * ‖e‖ ^ 2 := by
      rw [hK, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hS]; simp only [conj_trivial]; field_simp
    have h2 : inner ℝ (K Y e) e ≤ ‖K Y‖ * ‖e‖ ^ 2 := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by nlinarith [(K Y).le_opNorm e, norm_nonneg e]))
    rw [h1] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hT : Tendsto (fun Y : ℝ => (Y - M) * ‖e‖ ^ 2) atTop atTop := (tendsto_atTop_add_const_right _ (-M) tendsto_id).atTop_mul_const (by positivity)
  have hl : Tendsto (fun Y : ℝ => 8 * s ^ 2 / ((Y - M) * ‖e‖ ^ 2)) atTop (𝓝 0) := hT.const_div_atTop _
  refine squeeze_zero' (Eventually.of_forall fun Y => sub_nonneg.2 (low Y)) ?_ hl
  filter_upwards [eventually_gt_atTop M, hT.eventually_gt_atTop (8 * s)] with Y h1 h2
  linarith [up Y h1 h2]

end WaveTransform.RRank
