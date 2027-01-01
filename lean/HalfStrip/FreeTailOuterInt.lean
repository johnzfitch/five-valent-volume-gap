/-
The outer part of a tail, 9: integrability of the data of a tail against functions which decay in `U`, and the first integration by parts.
-/
import HalfStrip.FreeTailOuterWave

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c lam U₀ : ℝ} {f k : ℝ × ℝ → ℝ}

theorem wall_pos {c v : ℝ} (hv : v ∈ Ioo (-c) c) : 0 < wall c v := Real.sqrt_pos.mpr (by nlinarith [hv.1, hv.2])

theorem wall_le {c : ℝ} (hc : 0 < c) (v : ℝ) : wall c v ≤ c := Real.sqrt_le_iff.mpr ⟨hc.le, by nlinarith [sq_nonneg v]⟩

theorem measurable_wall (c : ℝ) : Measurable (wall c) := by unfold wall; fun_prop

theorem integrable_inv_wall (hc : 0 < c) : IntegrableOn (fun v => (wall c v)⁻¹) (Ioo (-c) c) := by
  have hd : ∀ v ∈ Ioo (-c) c, HasDerivAt (fun v => Real.arcsin (v / c)) ((wall c v)⁻¹) v := by
    intro v hv
    have h1 : v / c < 1 := by rw [div_lt_one hc]; exact hv.2
    have h2 : -1 < v / c := by rw [lt_div_iff₀ hc]; linarith [hv.1]
    refine ((Real.hasDerivAt_arcsin h2.ne' h1.ne).comp v ((hasDerivAt_id v).div_const c)).congr_deriv ?_
    have : √(1 - (v / c) ^ 2) = wall c v / c := by
      have h3 : 0 ≤ c ^ 2 - v ^ 2 := by nlinarith [hv.1, hv.2]
      rw [wall, show 1 - (v / c) ^ 2 = (c ^ 2 - v ^ 2) / c ^ 2 by field_simp, Real.sqrt_div h3, Real.sqrt_sq hc.le]
    rw [this]; have := (wall_pos hv).ne'; field_simp
  have := intervalIntegral.integrableOn_deriv_of_nonneg (a := -c) (b := c) (g := fun v => Real.arcsin (v / c)) (g' := fun v => (wall c v)⁻¹)
    (Real.continuous_arcsin.comp (continuous_id.div_const c)).continuousOn (fun v hv => hd v hv) (fun v hv => (inv_pos.mpr (wall_pos hv)).le)
  exact this.mono_set Ioo_subset_Ioc_self

/-- The weight `(1 + U²)⁻²`. -/
noncomputable def r2 (U : ℝ) : ℝ := ((1 + U ^ 2) ^ 2)⁻¹

theorem r2_pos (U : ℝ) : 0 < r2 U := by unfold r2; positivity
theorem r2_cont : Continuous r2 := by unfold r2; exact Continuous.inv₀ (by fun_prop) fun U => by positivity

theorem measurableSet_band (c : ℝ) : MeasurableSet (band c) := MeasurableSet.univ.prod measurableSet_Ioo

theorem band_measure (c : ℝ) : (volume : Measure (ℝ × ℝ)).restrict (band c) = (volume : Measure ℝ).prod (volume.restrict (Ioo (-c) c)) := by
  rw [band, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- Cauchy-Schwarz with a weight. -/
theorem integrable_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {g m om : α → ℝ} (hg : AEMeasurable g μ) (hm : AEMeasurable m μ) (hom : AEMeasurable om μ)
    (pos : ∀ᵐ x ∂μ, 0 < om x) (h1 : ∫⁻ x, ENNReal.ofReal (g x ^ 2 * om x) ∂μ < ⊤) (h2 : ∫⁻ x, ENNReal.ofReal (m x ^ 2 / om x) ∂μ < ⊤) :
    Integrable (fun x => g x * m x) μ := by
  refine ⟨(hg.mul hm).aestronglyMeasurable, ?_⟩
  have h := lintegral_cs (μ := μ) (f := fun x => ENNReal.ofReal (|g x| * √(om x))) (g := fun x => ENNReal.ofReal (|m x| / √(om x))) (by fun_prop) (by fun_prop)
  have e0 : ∫⁻ x, ‖g x * m x‖ₑ ∂μ = ∫⁻ x, ENNReal.ofReal (|g x| * √(om x)) * ENNReal.ofReal (|m x| / √(om x)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [pos] with x hx
    have := (Real.sqrt_pos.mpr hx).ne'
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, Real.norm_eq_abs, abs_mul]; congr 1; field_simp
  have e1 : ∫⁻ x, ENNReal.ofReal (|g x| * √(om x)) ^ 2 ∂μ = ∫⁻ x, ENNReal.ofReal (g x ^ 2 * om x) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [pos] with x hx
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, sq_abs, Real.sq_sqrt hx.le]
  have e2 : ∫⁻ x, ENNReal.ofReal (|m x| / √(om x)) ^ 2 ∂μ = ∫⁻ x, ENNReal.ofReal (m x ^ 2 / om x) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [pos] with x hx
    rw [← ENNReal.ofReal_pow (by positivity), div_pow, sq_abs, Real.sq_sqrt hx.le]
  rw [e1, e2] at h
  rw [HasFiniteIntegral, e0]
  by_contra hh
  rw [not_lt, top_le_iff] at hh
  rw [hh] at h
  exact absurd (h.trans_lt (ENNReal.mul_lt_top h1 h2)) (by simp)

theorem ae_band_wall (c : ℝ) : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict (band c), 0 < wall c p.2 := by
  filter_upwards [ae_restrict_mem (measurableSet_band c)] with p hp using wall_pos hp.2

theorem tl_int_f (hc : 0 < c) (h : IsTail c lam U₀ f k) : Integrable (fun p : ℝ × ℝ => f p * (p.1 * r2 p.1)) (volume.restrict (band c)) := by
  have hm := measurable_wall c
  have hb := continuous_bra.measurable
  have hr := r2_cont.measurable
  have hf := h.meas
  refine integrable_cs (om := fun p => (bra p.1 * wall c p.2)⁻¹) h.meas.aemeasurable (by fun_prop) (by fun_prop) ?_ (by simpa [div_eq_mul_inv] using h.normf) ?_
  · filter_upwards [ae_band_wall c] with p hp using inv_pos.mpr (mul_pos (bra_pos _) hp)
  · have I : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * c) (volume.restrict (band c)) := by
      rw [band_measure]; exact integrable_inv_one_add_sq.mul_prod (integrable_const c)
    refine lt_of_le_of_lt (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_) I.lintegral_lt_top
    have h1 : bra p.1 ≤ 1 + p.1 ^ 2 := by
      have := bra_sq p.1; have := one_le_bra p.1; nlinarith
    have h2 := wall_le hc p.2
    have h3 : 0 ≤ wall c p.2 := Real.sqrt_nonneg _
    have h0 := (bra_pos p.1).le
    rw [div_inv_eq_mul, r2]
    calc _ = p.1 ^ 2 * bra p.1 * (((1 + p.1 ^ 2) ^ 4)⁻¹ * wall c p.2) := by field_simp
      _ ≤ (1 + p.1 ^ 2) * (1 + p.1 ^ 2) * (((1 + p.1 ^ 2) ^ 3)⁻¹ * c) := by
          have : ((1 + p.1 ^ 2) ^ 4)⁻¹ ≤ ((1 + p.1 ^ 2) ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by nlinarith [sq_nonneg p.1]) (by norm_num))
          gcongr; linarith
      _ = _ := by field_simp

theorem tl_int_k (hc : 0 < c) (h : IsTail c lam U₀ f k) : Integrable (fun p : ℝ × ℝ => k p * r2 p.1) (volume.restrict (band c)) := by
  have hm := measurable_wall c
  have hb := continuous_bra.measurable
  have hr := r2_cont.measurable
  refine integrable_cs (om := fun p => bra p.1 * wall c p.2) h.meas'.aemeasurable (by fun_prop) (by fun_prop) ?_ h.normk ?_
  · filter_upwards [ae_band_wall c] with p hp using mul_pos (bra_pos _) hp
  · have I : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (wall c p.2)⁻¹) (volume.restrict (band c)) := by
      rw [band_measure]; exact integrable_inv_one_add_sq.mul_prod (integrable_inv_wall hc)
    refine lt_of_le_of_lt (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_) I.lintegral_lt_top
    have h3 : 0 ≤ (wall c p.2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have h4 : (bra p.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_bra _)
    have h5 := (inv_pos.mpr (bra_pos p.1)).le
    rw [r2, div_eq_mul_inv, mul_inv, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h3
    calc _ ≤ (((1 + p.1 ^ 2) ^ 2)⁻¹) ^ 2 * 1 := by gcongr
      _ = ((1 + p.1 ^ 2) ^ 4)⁻¹ := by rw [mul_one, inv_pow, ← pow_mul]
      _ ≤ _ := inv_anti₀ (by positivity) (le_self_pow₀ (by nlinarith [sq_nonneg p.1]) (by norm_num))

/-- `F = k + U v f - λ f`, so that `4 f_{Uv} = F`. -/
def FF (lam : ℝ) (f k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := k p + p.1 * p.2 * f p - lam * f p

theorem tl_meas_F (h : IsTail c lam U₀ f k) : Measurable (FF lam f k) := by
  have := h.meas; have := h.meas'; unfold FF; fun_prop

theorem tl_F_zero (h : IsTail c lam U₀ f k) (p : ℝ × ℝ) (hp : p.1 ≤ U₀) : FF lam f k p = 0 := by
  rw [FF, (h.left p hp).1, (h.left p hp).2]; ring

theorem tl_f_le (hU : 1 ≤ U₀) (h : IsTail c lam U₀ f k) (p : ℝ × ℝ) : |f p| ≤ |f p * p.1| := by
  rcases le_or_gt p.1 U₀ with hp | hp
  · rw [(h.left p hp).1]; simp
  · rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) ((hU.trans hp.le).trans (le_abs_self _))

theorem tl_int_f0 (hc : 0 < c) (hU : 1 ≤ U₀) (h : IsTail c lam U₀ f k) : Integrable (fun p : ℝ × ℝ => f p * r2 p.1) (volume.restrict (band c)) := by
  have hf := h.meas; have hr := r2_cont.measurable
  refine (tl_int_f hc h).mono (by fun_prop) (ae_of_all _ fun p => ?_)
  rw [← mul_assoc, norm_mul, norm_mul (f p * p.1), Real.norm_eq_abs, Real.norm_eq_abs (f p * p.1)]
  exact mul_le_mul_of_nonneg_right (tl_f_le hU h p) (norm_nonneg _)

theorem tl_int_F (hc : 0 < c) (hU : 1 ≤ U₀) (h : IsTail c lam U₀ f k) : Integrable (fun p : ℝ × ℝ => FF lam f k p * r2 p.1) (volume.restrict (band c)) := by
  have i1 : Integrable (fun p : ℝ × ℝ => p.2 * (f p * (p.1 * r2 p.1))) (volume.restrict (band c)) := by
    refine (tl_int_f hc h).bdd_mul (c := c) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (measurableSet_band c)] with p hp
    exact abs_le.mpr ⟨hp.2.1.le, hp.2.2.le⟩
  refine (((tl_int_k hc h).add i1).sub ((tl_int_f0 hc hU h).const_mul lam)).congr (ae_of_all _ fun p => ?_)
  simp only [FF, Pi.add_apply, Pi.sub_apply]; ring

/-- The set `U > U₀`, `-c < v < y`. -/
def quad (c U₀ y : ℝ) : Set (ℝ × ℝ) := Ioi U₀ ×ˢ Ioo (-c) y

theorem measurableSet_quad (c U₀ y : ℝ) : MeasurableSet (quad c U₀ y) := measurableSet_Ioi.prod measurableSet_Ioo

theorem quad_subset {y : ℝ} (hy : y ≤ c) : quad c U₀ y ⊆ band c := prod_mono (subset_univ _) (Ioo_subset_Ioo_right hy)

theorem tl_int_quad (hc : 0 < c) (hU : 1 ≤ U₀) (h : IsTail c lam U₀ f k) {y : ℝ} (hy : y ≤ c) :
    Integrable (fun p : ℝ × ℝ => FF lam f k p * r2 p.1) (volume.restrict (quad c U₀ y)) :=
  (tl_int_F hc hU h).mono_measure (Measure.restrict_mono (quad_subset hy) le_rfl)

/-- The first integration by parts, in `U`. -/
theorem tl_parts (hc : 0 < c) (hU : 1 ≤ U₀) (h : IsTail c lam U₀ f k) {y : ℝ} (hy : y ∈ Icc (-c) c) {G G' : ℝ → ℂ} {C : ℝ} (hd : ∀ U, HasDerivAt G (G' U) U)
    (hG' : Continuous G') (hC : 0 ≤ C) (b0 : ∀ U, ‖G U‖ ≤ C * ((1 + U ^ 2) ^ 3)⁻¹) (b1 : ∀ U, ‖G' U‖ ≤ C * ((1 + U ^ 2) ^ 3)⁻¹) :
    ∫ U, (f (U, y) : ℂ) * (4 * G' U) = -∫ p in quad c U₀ y, (FF lam f k p : ℂ) * G p.1 := by
  have hFm := tl_meas_F h
  have hQ := tl_int_quad hc hU h hy.2
  have hbd : ∀ U : ℝ, ((1 + U ^ 2) ^ 3)⁻¹ ≤ (1 + U ^ 2)⁻¹ := fun U => inv_anti₀ (by positivity) (le_self_pow₀ (by nlinarith [sq_nonneg U]) (by norm_num))
  have iG' : Integrable G' := by
    refine (integrable_inv_one_add_sq.const_mul C).mono' hG'.aestronglyMeasurable (ae_of_all _ fun U => (b1 U).trans ?_)
    exact mul_le_mul_of_nonneg_left (hbd U) hC
  have e1 : ∀ U, (f (U, y) : ℂ) * (4 * G' U) = ∫ p in quad c U₀ y, ({p : ℝ × ℝ | p.1 ≤ U}.indicator (fun p => (FF lam f k p : ℂ)) p * G' U) := by
    intro U
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ U} := measurableSet_le (by fun_prop) (by fun_prop)
    rw [integral_mul_const, setIntegral_indicator hS]
    have hs : quad c U₀ y ∩ {p : ℝ × ℝ | p.1 ≤ U} = Ioc U₀ U ×ˢ Ioo (-c) y := by
      ext p; simp only [quad, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_ofPred_eq, mem_Ioc]; tauto
    rw [hs, integral_complex_ofReal]
    rcases le_or_gt U₀ U with hh | hh
    · rw [h.prim U y hh hy]
      simp only [FF]; push_cast; ring
    · rw [Ioc_eq_empty (not_lt.mpr hh.le), empty_prod, (h.left (U, y) hh.le).1]; simp
  simp only [e1]
  rw [integral_integral_swap]
  · rw [← integral_neg]
    refine setIntegral_congr_fun (measurableSet_quad _ _ _) fun p hp => ?_
    have : ∀ U, {p : ℝ × ℝ | p.1 ≤ U}.indicator (fun p => (FF lam f k p : ℂ)) p * G' U = (FF lam f k p : ℂ) * (Ici p.1).indicator G' U := by
      intro U
      by_cases hh : p.1 ≤ U
      · rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 ≤ U} from hh), indicator_of_mem (show U ∈ Ici p.1 from hh)]
      · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 ≤ U} from hh), indicator_of_notMem (show U ∉ Ici p.1 from hh)]; simp
    simp only [this]
    rw [integral_const_mul, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto (m := 0) (hd p.1).continuousAt.continuousWithinAt (fun U _ => hd U) iG'.integrableOn]
    · ring
    · refine squeeze_zero_norm b0 ?_
      have t : Tendsto (fun U : ℝ => (1 + U ^ 2) ^ 3) atTop atTop := by
        refine tendsto_atTop_mono (fun U => ?_) tendsto_id
        have h1 : (1 : ℝ) + U ^ 2 ≤ (1 + U ^ 2) ^ 3 := le_self_pow₀ (by nlinarith [sq_nonneg U]) (by norm_num)
        simp only [id]; nlinarith [sq_nonneg (U - 1)]
      simpa using (tendsto_inv_atTop_zero.comp t).const_mul C
  · have hS : MeasurableSet {q : ℝ × ℝ × ℝ | q.2.1 ≤ q.1} := measurableSet_le (by fun_prop) (by fun_prop)
    have I := (integrable_inv_one_add_sq.const_mul C).mul_prod hQ.norm
    have hG'm := hG'.measurable
    refine I.mono' ?_ ?_
    · have : (Function.uncurry fun (U : ℝ) (p : ℝ × ℝ) => {p : ℝ × ℝ | p.1 ≤ U}.indicator (fun p => (FF lam f k p : ℂ)) p * G' U) =
          fun q : ℝ × ℝ × ℝ => {q : ℝ × ℝ × ℝ | q.2.1 ≤ q.1}.indicator (fun q => (FF lam f k q.2 : ℂ)) q * G' q.1 := by
        ext q; rfl
      rw [this]
      exact ((Measurable.indicator (by fun_prop) hS).mul (by fun_prop)).aestronglyMeasurable
    · have hq : ∀ᵐ q ∂(volume : Measure ℝ).prod (volume.restrict (quad c U₀ y)), q.2 ∈ quad c U₀ y :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_quad _ _ _))
      filter_upwards [hq] with q hq
      simp only [Function.uncurry]
      by_cases hh : q.2.1 ≤ q.1
      · rw [indicator_of_mem (show q.2 ∈ {p : ℝ × ℝ | p.1 ≤ q.1} from hh), norm_mul, Complex.norm_real, norm_mul, Real.norm_of_nonneg (r2_pos _).le]
        have h0 : 0 < q.2.1 := by linarith [show U₀ < q.2.1 from hq.1]
        have h1 : ((1 + q.1 ^ 2) ^ 3)⁻¹ ≤ (1 + q.1 ^ 2)⁻¹ * r2 q.2.1 := by
          rw [r2, ← mul_inv]
          refine inv_anti₀ (by positivity) ?_
          rw [pow_succ' (1 + q.1 ^ 2) 2]
          gcongr
        calc _ ≤ ‖FF lam f k q.2‖ * (C * ((1 + q.1 ^ 2)⁻¹ * r2 q.2.1)) :=
              mul_le_mul_of_nonneg_left ((b1 _).trans (mul_le_mul_of_nonneg_left h1 hC)) (norm_nonneg _)
          _ = _ := by ring
      · rw [indicator_of_notMem (show q.2 ∉ {p : ℝ × ℝ | p.1 ≤ q.1} from hh), zero_mul, norm_zero]
        have := r2_pos q.2.1
        positivity

end HalfStrip.FreeTail.Outer
