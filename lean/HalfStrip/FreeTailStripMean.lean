/-
The symbols of the flattening operators: bounds, limits, and the multiplier of the logarithmic mean. For Section 3 of `HalfStrip/FREETAIL.md`.
-/
import HalfStrip.FreeTailStripLp

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal

/-! ### The symbols -/

theorem zeta_re_nonneg (w ξ : ℝ) : 0 ≤ (zeta w ξ).re := by
  unfold zeta
  split_ifs
  · exact Real.sqrt_nonneg _
  · simp [Complex.mul_re]

theorem add_zeta_ne {δ : ℝ} (hδ : 0 < δ) (w ξ : ℝ) : (δ : ℂ) + zeta w ξ ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := zeta_re_nonneg w ξ
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h1
  linarith

theorem norm_flat_le {δ : ℝ} (hδ : 0 < δ) (w ξ : ℝ) : ‖flat δ w ξ‖ ≤ 1 := by
  have h2 := zeta_re_nonneg w ξ
  rw [flat, norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  rw [norm_div, div_le_one (norm_pos_iff.2 (add_zeta_ne hδ w ξ))]
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
  nlinarith

theorem zeta_ne {w ξ : ℝ} (hw : 0 ≤ w) (h : |4 * Real.pi * ξ| ≠ w) : zeta w ξ ≠ 0 := by
  have h0 := abs_nonneg (4 * Real.pi * ξ)
  unfold zeta
  split_ifs with h1
  · have h2 : |4 * Real.pi * ξ| < w := lt_of_le_of_ne h1 h
    have : 0 < w ^ 2 - (4 * Real.pi * ξ) ^ 2 := by rw [← sq_abs (4 * Real.pi * ξ)]; nlinarith
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 this).ne'
  · have h2 : w < |4 * Real.pi * ξ| := not_le.1 h1
    have h3 : 0 < (4 * Real.pi * ξ) ^ 2 - w ^ 2 := by rw [← sq_abs (4 * Real.pi * ξ)]; nlinarith
    have h4 : ξ ≠ 0 := fun h5 => by rw [h5, mul_zero, abs_zero] at h2; linarith
    refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_) (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h3).ne')
    rcases lt_or_gt_of_ne h4 with h5 | h5 <;> simp [h5]

theorem ae_zeta_ne {w : ℝ} (hw : 0 ≤ w) : ∀ᵐ ξ, zeta w ξ ≠ 0 := by
  have h1 : ∀ᵐ ξ : ℝ, ξ ≠ w / (4 * Real.pi) := Measure.ae_ne _ _
  have h2 : ∀ᵐ ξ : ℝ, ξ ≠ -w / (4 * Real.pi) := Measure.ae_ne _ _
  have hpi := Real.pi_pos
  filter_upwards [h1, h2] with ξ h1 h2
  refine zeta_ne hw fun h => ?_
  rcases le_or_gt 0 (4 * Real.pi * ξ) with h3 | h3
  · rw [abs_of_nonneg h3] at h; exact h1 (by rw [← h]; field_simp)
  · rw [abs_of_neg h3] at h; exact h2 (by rw [← h]; field_simp)

theorem tendsto_flat {w ξ : ℝ} (h : zeta w ξ ≠ 0) : Tendsto (fun δ => flat δ w ξ) (𝓝 0) (𝓝 1) := by
  have h1 : Tendsto (fun δ : ℝ => (δ : ℂ) + zeta w ξ) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) + zeta w ξ)) := (Complex.continuous_ofReal.tendsto 0).add_const _
  rw [Complex.ofReal_zero, zero_add] at h1
  have h2 := ((tendsto_const_nhds (x := zeta w ξ)).div h1 h).pow 3
  rw [div_self h, one_pow] at h2
  exact h2

theorem measurable_zeta : Measurable fun p : ℝ × ℝ => zeta p.1 p.2 := by
  have e : (fun p : ℝ × ℝ => zeta p.1 p.2) = fun p => if |4 * Real.pi * p.2| ≤ p.1 then (√(p.1 ^ 2 - (4 * Real.pi * p.2) ^ 2) : ℂ)
      else if 0 < p.2 then Complex.I * (√((4 * Real.pi * p.2) ^ 2 - p.1 ^ 2) : ℂ) else
        if p.2 < 0 then -(Complex.I * (√((4 * Real.pi * p.2) ^ 2 - p.1 ^ 2) : ℂ)) else 0 := by
    ext p
    unfold zeta
    split_ifs with h1 h2 h3
    · rfl
    · simp [h2]
    · simp [h3]
    · have : p.2 = 0 := le_antisymm (not_lt.1 h2) (not_lt.1 h3)
      simp [this]
  rw [e]
  refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) ?_
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) ?_
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

theorem measurable_flat : Measurable fun p : ℝ × ℝ × ℝ => flat p.1 p.2.1 p.2.2 := by
  have h1 : Measurable fun p : ℝ × ℝ × ℝ => zeta p.2.1 p.2.2 := measurable_zeta.comp measurable_snd
  have h2 : Measurable fun p : ℝ × ℝ × ℝ => (p.1 : ℂ) := Complex.measurable_ofReal.comp measurable_fst
  exact (h1.div (h2.add h1)).pow_const 3

/-- The scaling of the symbol. -/
theorem flat_scale {δ : ℝ} (hδ : 0 < δ) (w ξ : ℝ) : flat δ w ξ = flat 1 (w / δ) (ξ / δ) := by
  have h1 : zeta w ξ = δ * zeta (w / δ) (ξ / δ) := by
    have e1 : 4 * Real.pi * (ξ / δ) = 4 * Real.pi * ξ / δ := by ring
    have e2 : ∀ x : ℝ, √(x / δ ^ 2) = √x / δ := fun x => by rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hδ.le]
    have e3 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
    unfold zeta
    simp only [e1, abs_div, abs_of_pos hδ, div_le_div_iff_of_pos_right hδ, div_pow, ← sub_div, e2]
    split_ifs
    · push_cast; field_simp
    · have e4 : SignType.sign (ξ / δ) = SignType.sign ξ := by
        rcases lt_trichotomy ξ 0 with h | h | h
        · rw [sign_neg h, sign_neg (div_neg_of_neg_of_pos h hδ)]
        · rw [h, zero_div]
        · rw [sign_pos h, sign_pos (div_pos h hδ)]
      rw [e4]; push_cast; field_simp
  have e3 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have h2 : (δ : ℂ) + δ * zeta (w / δ) (ξ / δ) = δ * (1 + zeta (w / δ) (ξ / δ)) := by ring
  unfold flat
  rw [h1, h2, mul_div_mul_left _ _ e3]; norm_num

/-- The Lipschitz constants are bounded for `δ` in compact subsets of `(0, ∞)`. -/
theorem flat_lipschitz_unif (c : ℝ) {x : ℝ} (hx : 0 < x) : ∃ M : NNReal, ∀ δ, x ≤ δ → ∀ w ∈ Icc 0 c,
    (∀ ξ, ‖flat δ w ξ‖ ≤ M) ∧ LipschitzWith M (flat δ w) := by
  obtain ⟨M, hM⟩ := flat_lipschitz (c / x) one_pos
  refine ⟨M * Real.toNNReal (max 1 (1 / x)), fun δ hδ w hw => ?_⟩
  have hδ0 := hx.trans_le hδ
  have h1 : w / δ ∈ Icc 0 (c / x) := ⟨div_nonneg hw.1 hδ0.le, div_le_div₀ (hw.1.trans hw.2) hw.2 hx hδ⟩
  obtain ⟨h2, h3, -⟩ := hM _ h1
  constructor
  · intro ξ
    rw [flat_scale hδ0]
    refine (h2 _).trans ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    exact le_mul_of_one_le_right M.2 (le_max_left _ _)
  · refine LipschitzWith.of_dist_le_mul fun ξ η => ?_
    rw [flat_scale hδ0 w ξ, flat_scale hδ0 w η]
    refine (h3.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ M.2
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hδ0, div_eq_inv_mul, ← one_div]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (abs_nonneg _)
    exact one_div_le_one_div_of_le hx hδ

end HalfStrip.FreeTail.Strip
