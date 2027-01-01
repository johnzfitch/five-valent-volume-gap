/-
The left end, part 4: the equation `u + A I u = g` on the strip for `A = O(e^{-s})`, `I` the double primitive, in the space with the
bounded weight `exp (-M e^{-s})`; and the same equation up to a function of `s`, for `u` with the mean zero over the angle.
-/
import PrescribedMean.LeftMean

namespace PrescribedMean.LeftVolt

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology
open scoped ENNReal

/-- The strip is the union of the boxes. -/
theorem ae_strip_iff {P : ℝ × ℝ → Prop} : (∀ᵐ p ∂volume.restrict strip, P p) ↔ ∀ k : ℕ, ∀ᵐ p ∂volume.restrict (box k Real.pi), P p := by
  constructor
  · exact fun h k => ae_mono (restrict_box_le _) h
  · intro h
    rw [ae_restrict_iff' measurableSet_strip]
    have h1 : ∀ᵐ p, ∀ k : ℕ, p ∈ box k Real.pi → P p := ae_all_iff.2 fun k => (ae_restrict_iff' (measurableSet_box _ _)).1 (h k)
    filter_upwards [h1] with p h2 hp
    obtain ⟨k, hk⟩ := exists_nat_ge p.1
    exact h2 k ⟨⟨hp.1, hk⟩, hp.2.1, hp.2.2.le⟩

theorem aesm_strip {f : ℝ × ℝ → ℝ} (h : ∀ k : ℕ, AEStronglyMeasurable f (volume.restrict (box k Real.pi))) :
    AEStronglyMeasurable f (volume.restrict strip) := by
  refine (AEStronglyMeasurable.iUnion h).mono_measure (Measure.restrict_mono (fun p hp => ?_) le_rfl)
  obtain ⟨k, hk⟩ := exists_nat_ge p.1
  exact mem_iUnion.2 ⟨k, ⟨hp.1, hk⟩, hp.2.1, hp.2.2.le⟩

theorem box_ae_strip {p : ℝ × ℝ} (hp : p ∈ strip) : box p.1 p.2 ⊆ strip := fun _ hq =>
  ⟨hq.1.1, hq.2.1, hq.2.2.trans_lt hp.2.2⟩

/-- The quotient `ρ(a) / ρ(s)` of the weight `ρ(s) = exp (-M e^{-s})`. -/
noncomputable def rq (M s a : ℝ) : ℝ := Real.exp (M * (Real.exp (-s) - Real.exp (-a)))

theorem rq_pos (M s a : ℝ) : 0 < rq M s a := Real.exp_pos _

/-- The integral of the kernel over the past of a point. -/
theorem past_int {M : ℝ} (hM : 0 < M) {p : ℝ × ℝ} (hp : p ∈ strip) :
    ∫⁻ q in box p.1 p.2, ENNReal.ofReal (rq M p.1 q.1 * Real.exp (-q.1)) ≤ ENNReal.ofReal (Real.pi / M) := by
  have hs : (0 : ℝ) ≤ p.1 := le_of_lt hp.1
  have hd : ∀ x, HasDerivAt (fun a => 1 / M * rq M p.1 a) (rq M p.1 x * Real.exp (-x)) x := fun x => by
    have h1 := ((((hasDerivAt_neg x).exp.const_sub (Real.exp (-p.1))).const_mul M).exp).const_mul (1 / M)
    refine h1.congr_deriv ?_
    rw [rq]; field_simp
  have hc : Continuous fun x => rq M p.1 x * Real.exp (-x) := by unfold rq; fun_prop
  have h2 : ∫ x in Ioc 0 p.1, rq M p.1 x * Real.exp (-x) ≤ 1 / M := by
    rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
    have h3 : rq M p.1 p.1 = 1 := by simp [rq]
    rw [h3, mul_one]
    have := rq_pos M p.1 0
    have : 0 < 1 / M * rq M p.1 0 := by positivity
    linarith
  rw [box, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by unfold rq; fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero]
  rw [lintegral_mul_const _ (by unfold rq; fun_prop), div_eq_mul_inv, mul_comm Real.pi, ENNReal.ofReal_mul (by positivity)]
  gcongr
  · rw [← ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (.of_forall fun x => mul_nonneg (rq_pos _ _ _).le (Real.exp_pos _).le), ← one_div]
    exact ENNReal.ofReal_le_ofReal h2
  · exact hp.2.2.le

theorem fut_int {M : ℝ} (hM : 0 < M) (q : ℝ × ℝ) :
    ∫⁻ p in strip, {p : ℝ × ℝ | q ∈ box p.1 p.2}.indicator (fun p => ENNReal.ofReal (Real.exp (-p.1) * rq M p.1 q.1)) p ≤
      ENNReal.ofReal (Real.pi / M) := by
  have hd : ∀ x, HasDerivAt (fun s => -(1 / M) * rq M s q.1) (Real.exp (-x) * rq M x q.1) x := fun x => by
    have h1 := ((((hasDerivAt_neg x).exp.sub_const (Real.exp (-q.1))).const_mul M).exp).const_mul (-(1 / M))
    refine h1.congr_deriv ?_
    rw [rq]; field_simp
  have hl : Tendsto (fun s => -(1 / M) * rq M s q.1) atTop (𝓝 (-(1 / M) * Real.exp (M * (0 - Real.exp (-q.1))))) := by
    refine Tendsto.const_mul _ ((Real.continuous_exp.tendsto _).comp (Tendsto.const_mul _ (Tendsto.sub_const ?_ _)))
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  have h0 : ∀ x ∈ Ioi q.1, 0 ≤ Real.exp (-x) * rq M x q.1 := fun x _ => mul_nonneg (Real.exp_pos _).le (rq_pos _ _ _).le
  have h1 := integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) h0 hl
  have h2 : ∫ x in Ioi q.1, Real.exp (-x) * rq M x q.1 ≤ 1 / M := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x) h0 hl]
    have h3 : rq M q.1 q.1 = 1 := by simp [rq]
    rw [h3]
    have : 0 < 1 / M * Real.exp (M * (0 - Real.exp (-q.1))) := by positivity
    linarith
  have h3 : ∫⁻ p in strip, {p : ℝ × ℝ | q ∈ box p.1 p.2}.indicator (fun p => ENNReal.ofReal (Real.exp (-p.1) * rq M p.1 q.1)) p ≤
      ∫⁻ p in Ici q.1 ×ˢ Ioo 0 Real.pi, ENNReal.ofReal (Real.exp (-p.1) * rq M p.1 q.1) := by
    rw [lintegral_indicator measurableSet_box_past, Measure.restrict_restrict measurableSet_box_past]
    exact lintegral_mono_set fun p hp => ⟨hp.1.1.2, hp.2.2⟩
  refine h3.trans ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by unfold rq; fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero]
  rw [lintegral_mul_const _ (by unfold rq; fun_prop), div_eq_mul_inv, mul_comm Real.pi, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal h1
    ((ae_restrict_mem measurableSet_Ioi).mono h0), ← one_div]
  exact ENNReal.ofReal_le_ofReal h2

/-- The weight. -/
noncomputable def rh (M s : ℝ) : ℝ := Real.exp (-M * Real.exp (-s))

theorem rh_pos (M s : ℝ) : 0 < rh M s := Real.exp_pos _

theorem rh_cont (M : ℝ) : Continuous (rh M) := by unfold rh; fun_prop

theorem rh_bd {M : ℝ} (hM : 0 < M) {s : ℝ} (hs : 0 < s) : Real.exp (-M) ≤ rh M s ∧ rh M s ≤ 1 := by
  have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (-s)
  exact ⟨Real.exp_le_exp.2 (by nlinarith), Real.exp_le_one_iff.2 (by nlinarith)⟩

/-- The weighted double primitive. -/
noncomputable def wprim (M : ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (-p.1) * ((rh M p.1)⁻¹ * dprim (fun q => rh M q.1 * w q) p)

theorem wprim_bound {M : ℝ} (hM : 0 < M) {w : ℝ × ℝ → ℝ} (hw : AEStronglyMeasurable w (volume.restrict strip)) :
    ∫⁻ p in strip, ENNReal.ofReal (wprim M w p ^ 2) ≤ ENNReal.ofReal ((Real.pi / M) ^ 2) * ∫⁻ q in strip, ENNReal.ofReal (w q ^ 2) := by
  set μ := (volume : Measure (ℝ × ℝ)).restrict strip with hμ
  set e : ℝ × ℝ → ℝ × ℝ → ℝ≥0∞ := fun p q => ENNReal.ofReal (Real.exp (-p.1) * rq M p.1 q.1) with he
  set k : ℝ × ℝ → ℝ × ℝ → ℝ≥0∞ := fun p q => {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ∈ box x.1.1 x.1.2}.indicator
    (fun x => e x.1 x.2 * ENNReal.ofReal (w x.2 ^ 2)) (p, q) with hk
  have hwm : AEMeasurable (fun q => ENNReal.ofReal (w q ^ 2)) μ := (hw.aemeasurable.pow_const 2).ennreal_ofReal
  have hem : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => e x.1 x.2 := by simp only [he, rq]; fun_prop
  have hkm : AEMeasurable (Function.uncurry k) (μ.prod μ) :=
    (hem.aemeasurable.mul (hwm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).indicator measurableSet_past
  have hle : ∀ p ∈ strip, ENNReal.ofReal (wprim M w p ^ 2) ≤ ENNReal.ofReal (Real.pi / M) * ∫⁻ q, k p q ∂μ := fun p hp => by
    have hr : μ.restrict (box p.1 p.2) = volume.restrict (box p.1 p.2) := by
      rw [hμ, Measure.restrict_restrict (measurableSet_box _ _), inter_eq_self_of_subset_left (box_ae_strip hp)]
    have hw' : AEStronglyMeasurable w (volume.restrict (box p.1 p.2)) := hw.mono_measure (Measure.restrict_mono (box_ae_strip hp) le_rfl)
    have h1 : wprim M w p = ∫ q in box p.1 p.2, Real.exp (-p.1) * rq M p.1 q.1 * w q := by
      rw [wprim, dprim, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun q => ?_)
      have : rq M p.1 q.1 = (rh M p.1)⁻¹ * rh M q.1 := by rw [rq, rh, rh, ← Real.exp_neg, ← Real.exp_add]; ring_nf
      simp only
      rw [this]; ring
    have h2 : ENNReal.ofReal (wprim M w p ^ 2) ≤ (∫⁻ q in box p.1 p.2, e p q * ‖w q‖ₑ) ^ 2 := by
      rw [LeftMean.ofReal_sq, h1]
      refine pow_le_pow_left' ((enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun q => ?_))) 2
      rw [enorm_mul, Real.enorm_eq_ofReal_abs (_ * rq _ _ _), abs_of_pos (mul_pos (Real.exp_pos _) (rq_pos _ _ _))]
    have h3 := sq_lintegral_le (ν := volume.restrict (box p.1 p.2)) (f := fun q => e p q * ‖w q‖ₑ)
      (w := fun q => ENNReal.ofReal (rq M p.1 q.1 * Real.exp (-q.1)))
      ((by simp only [he, rq]; fun_prop : Measurable (e p)).aemeasurable.mul hw'.enorm) (by unfold rq; fun_prop)
      (.of_forall fun q => ⟨by simpa using mul_pos (rq_pos _ _ _) (Real.exp_pos _), ENNReal.ofReal_ne_top⟩)
    refine h2.trans (h3.trans (mul_le_mul' (past_int hM hp) ?_))
    have h4 : ∀ q, k p q = (box p.1 p.2).indicator (fun q => e p q * ENNReal.ofReal (w q ^ 2)) q := fun q => rfl
    simp_rw [h4]
    rw [lintegral_indicator (measurableSet_box _ _), hr]
    refine setLIntegral_mono_ae' (measurableSet_box _ _) (.of_forall fun q hq => ?_)
    have h5 : 0 < rq M p.1 q.1 := rq_pos _ _ _
    rw [LeftMean.ofReal_sq, mul_pow]
    simp only [he]
    rw [← ENNReal.ofReal_pow (by positivity), ENNReal.mul_div_right_comm, ← ENNReal.ofReal_div_of_pos (by positivity)]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    have h6 : Real.exp (-p.1) ≤ Real.exp (-q.1) := Real.exp_le_exp.2 (neg_le_neg hq.1.2)
    calc (Real.exp (-p.1) * rq M p.1 q.1) ^ 2 = Real.exp (-p.1) * rq M p.1 q.1 * (rq M p.1 q.1 * Real.exp (-p.1)) := by ring
      _ ≤ _ := by gcongr
  calc ∫⁻ p, ENNReal.ofReal (wprim M w p ^ 2) ∂μ ≤ ∫⁻ p, ENNReal.ofReal (Real.pi / M) * ∫⁻ q, k p q ∂μ ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_strip).mono hle)
    _ = ENNReal.ofReal (Real.pi / M) * ∫⁻ q, ∫⁻ p, k p q ∂μ ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hkm]
    _ ≤ ENNReal.ofReal (Real.pi / M) * ∫⁻ q, ENNReal.ofReal (Real.pi / M) * ENNReal.ofReal (w q ^ 2) ∂μ := by
        refine mul_le_mul' le_rfl ?_
        refine lintegral_mono fun q => ?_
        have h4 : ∀ p, k p q = {p : ℝ × ℝ | q ∈ box p.1 p.2}.indicator (fun p => e p q) p * ENNReal.ofReal (w q ^ 2) := fun p => by
          by_cases h5 : q ∈ box p.1 p.2
          · exact (indicator_of_mem (show ((p, q) : (ℝ × ℝ) × (ℝ × ℝ)) ∈ {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ∈ box x.1.1 x.1.2} from h5) _).trans
              (by rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | q ∈ box p.1 p.2} from h5)])
          · exact (indicator_of_notMem (show ((p, q) : (ℝ × ℝ) × (ℝ × ℝ)) ∉ {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ∈ box x.1.1 x.1.2} from h5) _).trans
              (by rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | q ∈ box p.1 p.2} from h5), zero_mul])
        simp_rw [h4]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact fut_int hM q
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by have := Real.pi_pos; positivity), pow_two]

theorem memLp_rh {w : ℝ × ℝ → ℝ} (hw : MemLp w 2 (volume.restrict strip)) (M : ℝ) (S : ℝ) :
    MemLp (fun q => rh M q.1 * w q) 2 (volume.restrict (box S Real.pi)) :=
  memLp_fst_mul (rh_cont M) (hw.mono_measure (restrict_box_le S))

/-- The operator `w ↦ A · ρ⁻¹ I (ρ w)`. -/
theorem exists_volt {A : ℝ × ℝ → ℝ} (hA : Measurable A) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (hb : ∀ p ∈ strip, |A p| ≤ C * Real.exp (-p.1)) :
    ∃ K : H →L[ℝ] H, (∀ w : H, K w =ᵐ[volume.restrict strip] fun p => A p * ((rh M p.1)⁻¹ * dprim (fun q => rh M q.1 * w q) p)) ∧
      ‖K‖ ≤ C * (Real.pi / M) := by
  have hpi := Real.pi_pos
  refine exists_clm (fun w p => A p * ((rh M p.1)⁻¹ * dprim (fun q => rh M q.1 * w q) p)) (by positivity) (fun h hh => ?_) (fun h h' hh hh' => ?_)
    (fun a h hh => ?_) (fun h h' hh => ?_) fun h hh => ?_
  · refine hA.aestronglyMeasurable.mul (aesm_strip fun k => ?_)
    exact ((rh_cont M).inv₀ (fun x => (rh_pos M x).ne') |>.comp continuous_fst).aestronglyMeasurable.mul
      (aestronglyMeasurable_dprim ((memLp_rh hh M k).integrable one_le_two))
  · refine (ae_restrict_mem measurableSet_strip).mono fun p hp => ?_
    have h1 := dprim_add (p := p) ((memLp_rh hh M p.1).integrable one_le_two) ((memLp_rh hh' M p.1).integrable one_le_two) le_rfl hp.2.2.le
    simp only [mul_add]
    rw [h1]; ring
  · refine .of_forall fun p => ?_
    simp only
    rw [show (fun q : ℝ × ℝ => rh M q.1 * (a * h q)) = fun q => a * (rh M q.1 * h q) from funext fun q => by ring, dprim_const_mul]
    ring
  · refine (ae_restrict_mem measurableSet_strip).mono fun p hp => ?_
    simp only
    congr 2
    refine dprim_congr (S := p.1) (T := Real.pi) ?_ le_rfl hp.2.2.le
    filter_upwards [ae_mono (restrict_box_le p.1) hh] with q hq
    rw [hq]
  · calc ∫⁻ p in strip, ENNReal.ofReal ((A p * ((rh M p.1)⁻¹ * dprim (fun q => rh M q.1 * h q) p)) ^ 2) ≤
          ∫⁻ p in strip, ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (wprim M h p ^ 2) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_strip).mono fun p hp => ?_)
          rw [← ENNReal.ofReal_mul (by positivity), wprim, mul_pow, mul_pow (Real.exp (-p.1)), ← mul_assoc]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          rw [← sq_abs (A p), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb p hp) 2
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_pow C, ENNReal.ofReal_mul (by positivity), mul_assoc]
          exact mul_le_mul' le_rfl (wprim_bound hM hh.aestronglyMeasurable)

/-- The equation `v + B v = g` for an operator of norm less than one. -/
theorem neumann {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {B : E →L[ℝ] E} (hB : ‖B‖ < 1) (g : E) :
    ∃ v, v + B v = g := by
  obtain ⟨U, hU⟩ := isUnit_one_sub_of_norm_lt_one (x := -B) (by rwa [norm_neg])
  refine ⟨(↑U⁻¹ : E →L[ℝ] E) g, ?_⟩
  have : ((U : E →L[ℝ] E) * ↑U⁻¹) g = g := by rw [Units.mul_inv]; rfl
  rw [hU] at this
  simpa using this

theorem exists_rate {C : ℝ} (hC : 0 ≤ C) : ∃ M : ℝ, 0 < M ∧ C * (Real.pi / M) < 1 := by
  refine ⟨C * Real.pi + 1, by have := Real.pi_pos; positivity, ?_⟩
  rw [← mul_div_assoc, div_lt_one (by have := Real.pi_pos; positivity)]; linarith

theorem memLp_mul {g : ℝ × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict strip)) {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (h : ∀ s, 0 < s → |f s| ≤ B) :
    MemLp (fun p => f p.1 * g p) 2 (volume.restrict strip) := by
  refine (hg.const_mul B).of_le ((hf.comp continuous_fst).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_strip).mono fun p hp => ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((h p.1 hp.1).trans (le_abs_self _)) (abs_nonneg _)

theorem inv_bd {M : ℝ} (hM : 0 < M) {s : ℝ} (hs : 0 < s) : |(rh M s)⁻¹| ≤ Real.exp M := by
  rw [abs_of_pos (inv_pos.2 (rh_pos _ _)), inv_le_comm₀ (rh_pos _ _) (Real.exp_pos _), ← Real.exp_neg]
  exact (rh_bd hM hs).1

theorem rh_bd' {M : ℝ} (hM : 0 < M) {s : ℝ} (hs : 0 < s) : |rh M s| ≤ 1 := by
  rw [abs_of_pos (rh_pos _ _)]; exact (rh_bd hM hs).2

/-- The equation `u + A I u = g` on the strip. -/
theorem volt_free {A : ℝ × ℝ → ℝ} (hA : Measurable A) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p ∈ strip, |A p| ≤ C * Real.exp (-p.1)) {g : ℝ × ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict strip)) : ∃ u : ℝ × ℝ → ℝ, MemLp u 2 (volume.restrict strip) ∧
      ∀ᵐ p ∂volume.restrict strip, u p = g p - A p * dprim u p := by
  obtain ⟨M, hM, hM1⟩ := exists_rate hC
  obtain ⟨K, h1, h2⟩ := exists_volt hA hC hM hb
  have hg' := memLp_mul (f := fun s => (rh M s)⁻¹) hg ((rh_cont M).inv₀ fun x => (rh_pos M x).ne') (fun s hs => inv_bd hM hs)
  obtain ⟨v, hv⟩ := neumann (h2.trans_lt hM1) (hg'.toLp _)
  refine ⟨fun q => rh M q.1 * v q, memLp_mul (Lp.memLp v) (rh_cont M) (fun s hs => rh_bd' hM hs), ?_⟩
  filter_upwards [h1 v, hg'.coeFn_toLp, Lp.coeFn_add v (K v)] with p a1 a2 a3
  rw [hv, a2, Pi.add_apply, a1] at a3
  have h3 := (rh_pos M p.1).ne'
  have : v p = (rh M p.1)⁻¹ * (g p - A p * dprim (fun q => rh M q.1 * v q) p) := by linear_combination -a3
  calc rh M p.1 * v p = rh M p.1 * (rh M p.1)⁻¹ * (g p - A p * dprim (fun q => rh M q.1 * v q) p) := by nth_rw 1 [this]; ring
    _ = _ := by rw [mul_inv_cancel₀ h3, one_mul]

/-- The equation `u + A I u = g - h(s)` on the strip, with `∫ u dt = 0`. -/
theorem volt_mean {A : ℝ × ℝ → ℝ} (hA : Measurable A) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p ∈ strip, |A p| ≤ C * Real.exp (-p.1)) {g : ℝ × ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict strip)) : ∃ (u : ℝ × ℝ → ℝ) (h : ℝ → ℝ), MemLp u 2 (volume.restrict strip) ∧ MemLp h 2 (volume.restrict (Ioi 0)) ∧
      (∀ᵐ s ∂volume.restrict (Ioi 0), ∫ t in Ioo 0 Real.pi, u (s, t) = 0) ∧ ∀ᵐ p ∂volume.restrict strip, u p = g p - A p * dprim u p - h p.1 := by
  obtain ⟨M, hM, hM1⟩ := exists_rate hC
  obtain ⟨K, h1, h2⟩ := exists_volt hA hC hM hb
  set P : H →L[ℝ] H := 1 - LeftMean.jm ∘L LeftMean.tm with hP
  have hPn : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have h3 : inner ℝ (LeftMean.jm (LeftMean.tm x)) x = ‖LeftMean.jm (LeftMean.tm x)‖ ^ 2 := by
      rw [LeftMean.inner_jm, real_inner_self_eq_norm_sq, LeftMean.norm_jm_eq]
    have h4 : ‖x - LeftMean.jm (LeftMean.tm x)‖ ^ 2 = ‖x‖ ^ 2 - ‖LeftMean.jm (LeftMean.tm x)‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm, h3]; ring
    rw [one_mul]
    exact le_of_sq_le_sq (by change ‖x - LeftMean.jm (LeftMean.tm x)‖ ^ 2 ≤ _; nlinarith [sq_nonneg ‖LeftMean.jm (LeftMean.tm x)‖]) (norm_nonneg _)
  have hPT : ∀ x, LeftMean.tm (P x) = 0 := fun x => by
    change LeftMean.tm (x - LeftMean.jm (LeftMean.tm x)) = 0
    rw [map_sub, LeftMean.tm_jm, sub_self]
  have hg1 := memLp_mul (f := fun s => (rh M s)⁻¹) hg ((rh_cont M).inv₀ fun x => (rh_pos M x).ne') (fun s hs => inv_bd hM hs)
  set g' := hg1.toLp _ with hg'
  obtain ⟨v, hv⟩ := neumann (B := P ∘L K) (((ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hPn le_rfl (norm_nonneg _) zero_le_one).trans (one_mul _).le)).trans_lt (h2.trans_lt hM1)) (P g')
  have hv1 : v = g' - K v - LeftMean.jm (LeftMean.tm (g' - K v)) := by
    have : v = P (g' - K v) := by rw [map_sub, ← hv]; exact (add_sub_cancel_right _ _).symm
    exact this
  have hv2 : LeftMean.tm v = 0 := by
    have : v = P (g' - K v) := hv1
    rw [this, hPT]
  set y := LeftMean.tm (g' - K v) with hy
  refine ⟨fun q => rh M q.1 * v q, fun s => rh M s * (y s / √Real.pi), memLp_mul (Lp.memLp v) (rh_cont M) (fun s hs => rh_bd' hM hs), ?_, ?_, ?_⟩
  · have h5 : MemLp (fun s => y s * (√Real.pi)⁻¹) 2 (volume.restrict (Ioi (0 : ℝ))) := (Lp.memLp y).mul_const _
    simp only [div_eq_mul_inv]
    exact memLp_two_of_bound h5 (rh_cont M).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => rh_bd' hM hs)
  · filter_upwards [LeftMean.tm_ae v, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioi (0 : ℝ)))] with s a1 a2
    rw [hv2, a2] at a1
    have h5 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [integral_const_mul, (div_eq_zero_iff.1 a1.symm).resolve_right h5, mul_zero]
  · filter_upwards [h1 v, hg1.coeFn_toLp, Lp.coeFn_sub (g' - K v) (LeftMean.jm y), Lp.coeFn_sub g' (K v), LeftMean.jm_ae y]
      with p a1 a2 a3 a4 a5
    rw [← hv1, Pi.sub_apply, a4, Pi.sub_apply, a1, a2, a5] at a3
    have h3 := (rh_pos M p.1).ne'
    calc rh M p.1 * v p = rh M p.1 * (rh M p.1)⁻¹ * (g p - A p * dprim (fun q => rh M q.1 * v q) p) - rh M p.1 * (y p.1 / √Real.pi) := by
          nth_rw 1 [a3]; ring
      _ = _ := by rw [mul_inv_cancel₀ h3, one_mul]

end PrescribedMean.LeftVolt
