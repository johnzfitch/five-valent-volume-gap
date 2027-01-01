/-
Flattened tails exist (section 1 of `HalfStrip/FREETAIL.md`): the statement `exists_flattened` of `FreeTail.lean`.
It uses the two statements `lipschitz_multiplier` and `flat_lipschitz` of that file.
-/
import HalfStrip.FreeTailFlatNorm

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology FourierTransform
open scoped Interval ENNReal ContDiff

variable {c lam U₀ δ : ℝ} {f k : ℝ × ℝ → ℝ}

theorem toPT (hc : 0 < c) (h : IsTail c lam U₀ f k) : PT c lam U₀ f k :=
  ⟨h.cont, h.meas, h.meas', h.left, integrableOn_k hc h.meas' h.normk, h.prim⟩

theorem measurable_FF' (hf : Measurable f) (δ : ℝ) : Measurable (FF c U₀ δ f) :=
  (measurable_FF hf).comp (by fun_prop : Measurable fun p : ℝ × ℝ => (δ, p))

/-- The flattening operator does not increase the norm of `f`. -/
theorem norm_FF_le (hU : 0 ≤ U₀) (hδ : 0 ≤ δ) (h : PT c lam U₀ f k) :
    ∫⁻ p in band c, ENNReal.ofReal (FF c U₀ δ f p ^ 2 / (bra p.1 * wall c p.2)) ≤ ∫⁻ p in band c, ENNReal.ofReal (f p ^ 2 / (bra p.1 * wall c p.2)) := by
  have hb := continuous_bra.measurable
  have hw := measurable_wall c
  have hf := h.meas
  have hF := measurable_FF' (c := c) (U₀ := U₀) hf δ
  rw [lintegral_band (by fun_prop), lintegral_band (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
  simp only [split_f, FF_eq]
  have hv' : v ∈ Icc (-c) c := Ioo_subset_Icc_self hv
  have hl := h.locf hv'
  have m3 := (loc3 (c := c) (v := v) (δ := δ) hl).meas
  have ml := hl.meas
  rw [lintegral_mul_const _ (by fun_prop), lintegral_mul_const _ (by fun_prop)]
  refine mul_le_mul_left ?_ _
  refine weighted_le hU m3 ml (fun U h2 => S_of_le h2 (h.left (U, v) h2).1) fun B => ?_
  have hs : IntegrableOn (fun U => f (U, v) ^ 2) (Ioc U₀ B) := by
    have h1 : ContinuousOn (fun y => f (y, v) ^ 2) (Icc U₀ B) := (h.cont.comp (by fun_prop) fun y _ => ⟨mem_univ _, hv'⟩).pow 2
    exact h1.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨c1, c2⟩ := contraction3 (c := c) (v := v) hδ hl hs
  rw [← ofReal_integral_eq_lintegral_ofReal c1 (Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal c2

/-- At almost every `v` the forcing has the symbol of the flattening operator. -/
theorem ae_isMul (hU : 0 ≤ U₀) (hδ : 0 < δ) (h : IsTail c lam U₀ f k) :
    ∀ᵐ v ∂volume.restrict (Ioo (-c) c), IsMul (flat δ (wall c v)) (fun U => k (U, v)) (fun U => FF c U₀ δ k (U, v)) := by
  filter_upwards [slices_k h.meas' h.normk] with v hv
  have hm : Measurable fun U => k (U, v) := h.meas'.comp (by fun_prop)
  have h2 := memLp_slice hm hv
  have hl : Loc U₀ fun U => k (U, v) := ⟨hm, fun B => (h2.restrict _).integrable (by norm_num)⟩
  simp only [FF_eq]
  exact isMul_F3 hU hδ hl (fun U h3 => (h.left (U, v) h3).2) h2

/-- The norm of the flattened forcing is finite. -/
theorem normk_FF (hc : 0 < c) (hU : 0 ≤ U₀) (hδ : 0 < δ) (h : IsTail c lam U₀ f k) :
    ∫⁻ p in band c, ENNReal.ofReal (FF c U₀ δ k p ^ 2 * (bra p.1 * wall c p.2)) < ⊤ := by
  have hb := continuous_bra.measurable
  have hw := measurable_wall c
  have hk := h.meas'
  have hF := measurable_FF' (c := c) (U₀ := U₀) hk δ
  obtain ⟨C, hC⟩ := lipschitz_multiplier
  obtain ⟨M, hM⟩ := flat_lipschitz c hδ
  have hn := h.normk
  rw [lintegral_band (by fun_prop)] at hn ⊢
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C * M ^ 2)) hn)
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_isMul hU hδ h] with v hv
  obtain ⟨m1, m2, -⟩ := hM _ (wall_mem hc v)
  simp only [split_k]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_mul_const _ (by fun_prop), ← mul_assoc]
  exact mul_le_mul_left (hC _ M m1 m2 _ _ hv) _

/-- Flattened tails exist, with a norm that does not increase, and they converge to the tail as `δ → 0`. -/
theorem exists_flattened {c lam U₀ : ℝ} (hc : 0 < c) (hU : 1 ≤ U₀) {f k : ℝ × ℝ → ℝ} (h : IsTail c lam U₀ f k) :
    ∃ fd kd : ℝ → ℝ × ℝ → ℝ, Measurable (Function.uncurry fd) ∧ Measurable (Function.uncurry kd) ∧
      (∀ δ > 0, IsFlattened c lam U₀ δ f k (fd δ) (kd δ)) ∧
      Tendsto (fun δ => ∫⁻ p in band c, ENNReal.ofReal ((fd δ p - f p) ^ 2 / (bra p.1 * wall c p.2))) (𝓝[>] 0) (𝓝 0) := by
  have hU0 : 0 ≤ U₀ := zero_le_one.trans hU
  have hP := toPT hc h
  refine ⟨fun δ => FF c U₀ δ f, fun δ => FF c U₀ δ k, measurable_FF h.meas, measurable_FF h.meas', fun δ hδ => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨FF_cont hP hc, measurable_FF' h.meas δ, measurable_FF' h.meas' δ, fun p hp => ⟨FF_left hp (h.left p hp).1, FF_left hp (h.left p hp).2⟩,
      fun U v h1 h2 => FF_prim hP hc h1 h2, (norm_FF_le hU0 hδ.le hP).trans_lt h.normf, normk_FF hc hU0 hδ h⟩
  · filter_upwards [ae_isMul hU0 hδ h, slices_f h.meas h.normf, ae_restrict_mem measurableSet_Ioo] with v h1 h2 hv
    refine ⟨h1, fun ψ φ hψ hs hφ => ?_⟩
    simp only [FF_eq]
    exact dual_F3 hc hU0 hδ (hP.locf (Ioo_subset_Icc_self hv)) (fun U h3 => (h.left (U, v) h3).1) h2 hψ hs hφ
  · have hb := continuous_bra.measurable
    have hw := measurable_wall c
    have hbox : MeasurableSet (band c) := MeasurableSet.univ.prod measurableSet_Ioo
    have := tendsto_of_norm_le (μ := volume.restrict (band c)) (f := f) (r := fun p => 1 / (bra p.1 * wall c p.2)) (u := fun δ => FF c U₀ δ f)
      h.meas (by fun_prop) (measurable_FF' h.meas) (fun p => div_nonneg zero_le_one (mul_nonneg (bra_pos _).le (Real.sqrt_nonneg _)))
      (by simpa only [mul_one_div] using h.normf) (fun δ hδ => by simpa only [mul_one_div] using norm_FF_le hU0 (le_of_lt hδ) hP)
      ((ae_restrict_iff' hbox).2 (Eventually.of_forall fun p hp => FF_tendsto hP (Ioo_subset_Icc_self hp.2)))
    simpa only [mul_one_div] using this

end HalfStrip.FreeTail.Flat
