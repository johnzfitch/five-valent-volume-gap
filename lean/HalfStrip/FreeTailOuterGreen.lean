/-
The outer part of a tail, 10: Green's formula for a tail and a superposition of waves.
-/
import HalfStrip.FreeTailOuterInt

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c lam U₀ : ℝ} {f k : ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℂ}

/-- The symbol of `4 ∂_U ∂_v - U v + λ`. -/
noncomputable def ZS (lam : ℝ) (h : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ := 2 * Complex.I * (q.1 * dv h q - q.2 * dx h q) + lam * h q

theorem Sm.ZS (hh : Sm h) : Sm (ZS lam h) := by
  have h1 := (hh.dv.mul contDiff_fst').sub (hh.dx.mul contDiff_snd')
  exact (h1.mul (contDiff_const (c := 2 * Complex.I))).add (hh.mul (contDiff_const (c := (lam : ℂ))))

theorem W_ZS (hh : Sm h) (p : ℝ × ℝ) : W (ZS lam h) p = 4 * W (mU (dv h)) p - (p.1 * p.2 - lam : ℝ) * W h p := by
  have h1 := hh.dv.mU
  have h2 := hh.dx.mul (contDiff_snd'.const_smul (2 * Complex.I))
  have h3 := hh.mul (contDiff_const (c := (lam : ℂ)))
  have e : ZS lam h = fun q => ((4 : ℂ) * mU (dv h) q - (2 * Complex.I * q.2) * dx h q) + lam * h q := by
    ext q; simp only [ZS, mU]; ring
  have h4 : Sm fun q => (4 : ℂ) * mU (dv h) q := h1.mul contDiff_const
  have h5 : Sm fun q : ℝ × ℝ => (2 * Complex.I * q.2) * dx h q := hh.dx.mul (contDiff_const.mul contDiff_snd')
  rw [e, W_add (h4.sub h5) h3, W_sub h4 h5, W_const_mul, W_const_mul, W_mul_v (fun v => 2 * Complex.I * v), W_dx hh]
  push_cast
  linear_combination (p.2 * p.1 * W h p : ℂ) * Complex.I_sq

theorem r3_le (U : ℝ) : ((1 + U ^ 2) ^ 3)⁻¹ ≤ r2 U := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by nlinarith [sq_nonneg U]) (by norm_num))

theorem W_le_r2 (hh : Sm h) : ∃ C, 0 ≤ C ∧ ∀ p, ‖W h p‖ ≤ C * r2 p.1 := by
  obtain ⟨C, hC, h1⟩ := W_decay hh
  exact ⟨C, hC, fun p => (h1 p).trans (mul_le_mul_of_nonneg_left (r3_le _) hC)⟩

/-- A function with an integrable product with `r2` is integrable against functions that are bounded by `r2`. -/
theorem int_of_r2 {μ : Measure (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (hg : Integrable (fun p : ℝ × ℝ => g p * r2 p.1) μ) (hm : Measurable g) {H : ℝ × ℝ → ℂ}
    (hH : AEStronglyMeasurable H μ) {C : ℝ} (hb : ∀ p, ‖H p‖ ≤ C * r2 p.1) : Integrable (fun p => (g p : ℂ) * H p) μ := by
  refine (hg.norm.const_mul C).mono' ((Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul hH) (ae_of_all _ fun p => ?_)
  rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_of_nonneg (r2_pos _).le]
  calc _ ≤ ‖g p‖ * (C * r2 p.1) := mul_le_mul_of_nonneg_left (hb p) (norm_nonneg _)
    _ = _ := by ring

theorem band_part {y : ℝ} (hy : y ≤ c) : (volume : Measure ℝ).prod (volume.restrict (Ioo (-c) y)) ≤ (volume : Measure (ℝ × ℝ)).restrict (band c) := by
  rw [band_measure]
  exact Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hy) le_rfl)

/-- Green's formula. -/
theorem green (hc : 0 < c) (hU : 1 ≤ U₀) (ht : IsTail c lam U₀ f k) (hh : Sm h) {y : ℝ} (hy : y ∈ Icc (-c) c) :
    ∫ U, (f (U, y) : ℂ) * (4 * W (mU h) (U, y)) = ∫ v in Ioo (-c) y, ∫ U, ((f (U, v) : ℂ) * W (ZS lam h) (U, v) - (k (U, v) : ℂ) * W h (U, v)) := by
  have hFm := tl_meas_F ht
  have cH := continuous_W hh
  have cV := continuous_W hh.dv
  -- the first integration by parts for a wave
  have P : ∀ {g : ℝ × ℝ → ℂ}, Sm g → ∀ v ∈ Icc (-c) c, ∫ U, (f (U, v) : ℂ) * (4 * W (mU g) (U, v)) = -∫ p in quad c U₀ v, (FF lam f k p : ℂ) * W g (p.1, v) := by
    intro g hg v hv
    obtain ⟨C, hC, b0⟩ := W_decay hg
    obtain ⟨D, hD, b1⟩ := W_decay hg.mU
    refine tl_parts hc hU ht hv (G := fun U => W g (U, v)) (G' := fun U => W (mU g) (U, v)) (C := C + D) (fun U => W_hasDerivAt_U hg U v)
      ((continuous_W hg.mU).comp (by fun_prop)) (by positivity) (fun U => (b0 (U, v)).trans ?_) (fun U => (b1 (U, v)).trans ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hle := band_part (c := c) hy.2
  obtain ⟨CV, hCV, bV⟩ := W_le_r2 hh.dv
  obtain ⟨CU, hCU, bU⟩ := W_le_r2 hh.dv.mU
  obtain ⟨CH, hCH, bH⟩ := W_le_r2 hh
  -- integrability on the band
  have iF : Integrable (fun p : ℝ × ℝ => (FF lam f k p : ℂ) * W h p) ((volume : Measure ℝ).prod (volume.restrict (Ioo (-c) y))) :=
    int_of_r2 ((tl_int_F hc hU ht).mono_measure hle) hFm cH.aestronglyMeasurable bH
  have iV : Integrable (fun p : ℝ × ℝ => (f p : ℂ) * W (mU (dv h)) p) ((volume : Measure ℝ).prod (volume.restrict (Ioo (-c) y))) :=
    int_of_r2 ((tl_int_f0 hc hU ht).mono_measure hle) ht.meas (continuous_W hh.dv.mU).aestronglyMeasurable bU
  have sF := iF.swap.prod_right_ae
  have sV := iV.swap.prod_right_ae
  have e1 : ∀ᵐ v ∂volume.restrict (Ioo (-c) y), ∫ U, ((f (U, v) : ℂ) * W (ZS lam h) (U, v) - (k (U, v) : ℂ) * W h (U, v)) =
      -(∫ p in quad c U₀ v, (FF lam f k p : ℂ) * W (dv h) (p.1, v)) - ∫ U, (FF lam f k (U, v) : ℂ) * W h (U, v) := by
    filter_upwards [sF, sV, ae_restrict_mem measurableSet_Ioo] with v h1 h2 hv
    rw [← P hh.dv v ⟨hv.1.le, hv.2.le.trans hy.2⟩, ← integral_sub]
    · congr 1; ext U
      rw [W_ZS hh]; simp only [FF]; push_cast; ring
    · refine (h2.const_mul 4).congr (ae_of_all _ fun U => ?_)
      simp only [Function.comp, Prod.swap]; ring
    · exact h1
  rw [integral_congr_ae e1, P hh y hy]
  -- the double integral with `v` between
  have hQ := tl_int_quad hc hU ht hy.2
  have J : Integrable (Function.uncurry fun (v : ℝ) (p : ℝ × ℝ) => {p : ℝ × ℝ | p.2 < v}.indicator (fun p => (FF lam f k p : ℂ)) p * W (dv h) (p.1, v))
      ((volume.restrict (Ioo (-c) y)).prod (volume.restrict (quad c U₀ y))) := by
    have hS : MeasurableSet {q : ℝ × ℝ × ℝ | q.2.2 < q.1} := measurableSet_lt (by fun_prop) (by fun_prop)
    refine ((integrable_const CV).mul_prod hQ.norm).mono' ?_ (ae_of_all _ fun q => ?_)
    · have : (Function.uncurry fun (v : ℝ) (p : ℝ × ℝ) => {p : ℝ × ℝ | p.2 < v}.indicator (fun p => (FF lam f k p : ℂ)) p * W (dv h) (p.1, v)) =
          fun q : ℝ × ℝ × ℝ => {q : ℝ × ℝ × ℝ | q.2.2 < q.1}.indicator (fun q => (FF lam f k q.2 : ℂ)) q * W (dv h) (q.2.1, q.1) := by ext q; rfl
      rw [this]
      exact ((Measurable.indicator (by fun_prop) hS).mul (cV.measurable.comp (by fun_prop))).aestronglyMeasurable
    · simp only [Function.uncurry]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (r2_pos _).le]
      have b := bV (q.2.1, q.1)
      have b' : ‖{p : ℝ × ℝ | p.2 < q.1}.indicator (fun p => (FF lam f k p : ℂ)) q.2‖ ≤ ‖FF lam f k q.2‖ :=
        (norm_indicator_le_norm_self _ _).trans (by rw [Complex.norm_real])
      calc _ ≤ ‖FF lam f k q.2‖ * (CV * r2 q.2.1) := mul_le_mul b' b (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
  have e2 : ∀ v ∈ Ioo (-c) y, ∫ p in quad c U₀ v, (FF lam f k p : ℂ) * W (dv h) (p.1, v) =
      ∫ p in quad c U₀ y, {p : ℝ × ℝ | p.2 < v}.indicator (fun p => (FF lam f k p : ℂ)) p * W (dv h) (p.1, v) := by
    intro v hv
    have hS : MeasurableSet {p : ℝ × ℝ | p.2 < v} := measurableSet_lt (by fun_prop) (by fun_prop)
    have : quad c U₀ v = quad c U₀ y ∩ {p : ℝ × ℝ | p.2 < v} := by
      ext p; simp only [quad, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_ofPred_eq]
      exact ⟨fun hp => ⟨⟨hp.1, hp.2.1, hp.2.2.trans hv.2⟩, hp.2.2⟩, fun hp => ⟨hp.1.1, hp.1.2.1, hp.2⟩⟩
    rw [this, ← setIntegral_indicator hS]
    congr 1; ext p
    by_cases hh : p ∈ {p : ℝ × ℝ | p.2 < v}
    · rw [indicator_of_mem hh, indicator_of_mem hh]
    · rw [indicator_of_notMem hh, indicator_of_notMem hh, zero_mul]
  have e3 : ∫ v in Ioo (-c) y, ∫ p in quad c U₀ v, (FF lam f k p : ℂ) * W (dv h) (p.1, v) =
      ∫ p in quad c U₀ y, (FF lam f k p : ℂ) * (W h (p.1, y) - W h p) := by
    rw [setIntegral_congr_fun measurableSet_Ioo e2, integral_integral_swap J]
    refine setIntegral_congr_fun (measurableSet_quad _ _ _) fun p hp => ?_
    have hp2 : p.2 ∈ Ioo (-c) y := hp.2
    have : ∀ v, {p : ℝ × ℝ | p.2 < v}.indicator (fun p => (FF lam f k p : ℂ)) p * W (dv h) (p.1, v) =
        (FF lam f k p : ℂ) * (Ioi p.2).indicator (fun v => W (dv h) (p.1, v)) v := by
      intro v
      by_cases hh : p.2 < v
      · rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 < v} from hh), indicator_of_mem (show v ∈ Ioi p.2 from hh)]
      · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 < v} from hh), indicator_of_notMem (show v ∉ Ioi p.2 from hh)]; simp
    simp only [this]
    have hi : Ioo (-c) y ∩ Ioi p.2 = Ioo p.2 y := by
      ext v; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun hh => ⟨hh.2, hh.1.2⟩, fun hh => ⟨⟨hp2.1.trans hh.1, hh.2⟩, hh.1⟩⟩
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ioi, hi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp2.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => W_hasDerivAt_v hh p.1 v) ((cV.comp (by fun_prop)).intervalIntegrable _ _)]
  have e4 : ∫ v in Ioo (-c) y, ∫ U, (FF lam f k (U, v) : ℂ) * W h (U, v) = ∫ p in quad c U₀ y, (FF lam f k p : ℂ) * W h p := by
    rw [← integral_prod_symm (fun p : ℝ × ℝ => (FF lam f k p : ℂ) * W h p) iF, quad, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have : ((volume.restrict (Ioi U₀)).prod (volume.restrict (Ioo (-c) y)) : Measure (ℝ × ℝ)) =
        ((volume : Measure ℝ).prod (volume.restrict (Ioo (-c) y))).restrict (Ioi U₀ ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [this]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_).symm
    have : p.1 ≤ U₀ := not_lt.mp fun hh => hp ⟨hh, mem_univ _⟩
    rw [tl_F_zero ht p this]; simp
  have hQF : ∀ {g : ℝ × ℝ → ℂ}, Continuous g → (∃ C, ∀ p : ℝ × ℝ, ‖g p‖ ≤ C * r2 p.1) → Integrable (fun p : ℝ × ℝ => (FF lam f k p : ℂ) * g p) (volume.restrict (quad c U₀ y)) := by
    rintro g hg ⟨C, hC⟩; exact int_of_r2 hQ hFm hg.aestronglyMeasurable hC
  have q1 := hQF (g := fun p => W h (p.1, y)) (cH.comp (by fun_prop)) ⟨CH, fun p => bH (p.1, y)⟩
  have q2 := hQF cH ⟨CH, bH⟩
  have m1 : Integrable (fun v => ∫ p in quad c U₀ v, (FF lam f k p : ℂ) * W (dv h) (p.1, v)) (volume.restrict (Ioo (-c) y)) :=
    J.integral_prod_left.congr ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun v hv => (e2 v hv).symm))
  have m2 : Integrable (fun v => ∫ U, (FF lam f k (U, v) : ℂ) * W h (U, v)) (volume.restrict (Ioo (-c) y)) := iF.integral_prod_right
  have m3 : Integrable (fun v => -∫ p in quad c U₀ v, (FF lam f k p : ℂ) * W (dv h) (p.1, v)) (volume.restrict (Ioo (-c) y)) := m1.neg
  rw [integral_sub m3 m2, integral_neg, e3, e4]
  simp only [mul_sub]
  rw [integral_sub q1 q2]; ring

end HalfStrip.FreeTail.Outer
