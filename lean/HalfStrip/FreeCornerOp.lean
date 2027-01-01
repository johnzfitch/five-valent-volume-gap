/-
The solution of the model equation at the free corner as a bounded operator on `L²` of a box, and the bounded operator that gives the
singular part of its `t` derivative (the estimates in Lemma 4.1 of `patterns.tex`).
-/
import HalfStrip.FreeCornerSchur

namespace HalfStrip.FreeCorner

open MeasureTheory Set HalfStrip.Corner
open scoped ENNReal

/-- A property that holds almost everywhere below each height `T < π` holds almost everywhere up to the height `π`. -/
theorem ae_box_of_lt {S : ℝ} {P : ℝ × ℝ → Prop} (h : ∀ T < Real.pi, ∀ᵐ p ∂volume.restrict (box S T), P p) :
    ∀ᵐ p ∂volume.restrict (box S Real.pi), P p := by
  have h1 : ∀ᵐ p : ℝ × ℝ, ∀ n : ℕ, p ∈ box S (Real.pi - 1 / (n + 1)) → P p :=
    ae_all_iff.2 fun n => (ae_restrict_iff' (measurableSet_box _ _)).1 (h _ (sub_lt_self _ (by positivity)))
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae (ae_snd_ne Real.pi), ae_restrict_mem (measurableSet_box _ _)] with p h2 h3 h4
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (lt_of_le_of_ne h4.2.2 h3))
  exact h2 n ⟨h4.1, h4.2.1, by linarith⟩

section Rop

variable (h : ℕ) {S : ℝ}

theorem box_pi_le {p : ℝ × ℝ} (hp : p ∈ box S Real.pi) : p.2 ≤ Real.pi := hp.2.2

theorem rop_congr {T : ℝ} {u u' : ℝ × ℝ → ℝ} (hu : u =ᵐ[volume.restrict (box S T)] u') {p : ℝ × ℝ} (h1 : p.1 ≤ S) (h2 : p.2 ≤ T) :
    rop h u p = rop h u' p :=
  integral_congr_ae (Filter.Eventually.mono (ae_mono (Measure.restrict_mono (box_mono h1 h2) le_rfl) hu) fun q hq => by simp only [hq])

theorem rop_const_mul (a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : rop h (fun q => a * u q) p = a * rop h u p := by
  rw [rop, rop, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun q => mul_left_comm _ _ _)

theorem rop_add {u u' : ℝ × ℝ → ℝ} (hu : IntegrableOn u (box S Real.pi)) (hu' : IntegrableOn u' (box S Real.pi)) {p : ℝ × ℝ}
    (hp : p ∈ box S Real.pi) : rop h (fun q => u q + u' q) p = rop h u p + rop h u' p := by
  rw [rop, rop, rop, ← integral_add (integrableOn_ker_mul h hp.2.2 (hu.mono_set (box_subset hp)))
    (integrableOn_ker_mul h hp.2.2 (hu'.mono_set (box_subset hp)))]
  exact integral_congr_ae (.of_forall fun q => mul_add _ _ _)

theorem aestronglyMeasurable_rop {u : ℝ × ℝ → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (box S Real.pi))) :
    AEStronglyMeasurable (rop h u) (volume.restrict (box S Real.pi)) := by
  have h1 : AEStronglyMeasurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ∈ box x.1.1 x.1.2}.indicator
      (fun x => ker h x.1 x.2 * u x.2) x) ((volume.restrict (box S Real.pi)).prod (volume.restrict (box S Real.pi))) :=
    ((measurable_ker h).aestronglyMeasurable.mul hu.comp_snd).indicator measurableSet_past
  refine h1.integral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_box S Real.pi)] with p hp
  have : ∀ q, {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ∈ box x.1.1 x.1.2}.indicator (fun x => ker h x.1 x.2 * u x.2) (p, q) =
      (box p.1 p.2).indicator (fun q => ker h p q * u q) q := fun q => rfl
  simp_rw [this]
  rw [setIntegral_indicator (measurableSet_box _ _), inter_eq_self_of_subset_right (box_subset hp), rop]

theorem ofReal_abs_rop_le {C : ℝ} (hC : ∀ p q : ℝ × ℝ, q ∈ box p.1 p.2 → p.2 ≤ Real.pi → |ker h p q| ≤ C) (u : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p.2 ≤ Real.pi) : ENNReal.ofReal |rop h u p| ≤ ENNReal.ofReal C * ∫⁻ q in box p.1 p.2, ENNReal.ofReal |u q| := by
  have h1 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (box p.1 p.2)) fun q => ker h p q * u q
  simp only [Real.enorm_eq_ofReal_abs] at h1
  refine h1.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_box _ _) fun q hq => ?_
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  gcongr
  exact hC p q hq hp

theorem exists_rop_op (hS : 0 ≤ S) : ∃ A : Lp ℝ 2 (volume.restrict (box S Real.pi)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S Real.pi)),
    ∀ u : Lp ℝ 2 (volume.restrict (box S Real.pi)), A u =ᵐ[volume.restrict (box S Real.pi)] rop h u := by
  obtain ⟨C, hC0, hC⟩ := exists_ker_bound h
  have hmem : ∀ᵐ p ∂volume.restrict (box S Real.pi), p ∈ box S Real.pi := ae_restrict_mem (measurableSet_box _ _)
  have hi : ∀ u : ℝ × ℝ → ℝ, MemLp u 2 (volume.restrict (box S Real.pi)) → IntegrableOn u (box S Real.pi) := fun u hu => hu.integrable one_le_two
  have hpi := Real.pi_pos.le
  obtain ⟨A, h1, -⟩ := exists_clm (μ := volume.restrict (box S Real.pi)) (ν := volume.restrict (box S Real.pi)) (rop h)
    (C := C * (S * Real.pi)) (by positivity) (fun u hu => aestronglyMeasurable_rop h hu.aestronglyMeasurable)
    (fun u u' hu hu' => hmem.mono fun p hp => rop_add h (hi u hu) (hi u' hu') hp)
    (fun a u _ => .of_forall fun p => rop_const_mul h a u p) (fun u u' hu => hmem.mono fun p hp => rop_congr h hu hp.1.2 hp.2.2)
    (fun u hu => by
      have h2 := lintegral_dprim_le hS hpi (h := fun q => |u q|) (continuous_abs.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      simp only [sq_abs] at h2
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      refine le_trans ?_ (mul_le_mul_right h2 _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_box _ _) fun p hp => ?_
      have h3 := ofReal_abs_rop_le h hC u hp.2.2
      rw [← ofReal_integral_eq_lintegral_ofReal (IntegrableOn.mono_set (hi u hu).abs (box_subset hp)) (.of_forall fun _ => abs_nonneg _)] at h3
      rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow hC0,
        ENNReal.ofReal_pow (show 0 ≤ dprim (fun q => |u q|) p from integral_nonneg fun _ => abs_nonneg _), ← mul_pow]
      exact pow_le_pow_left' h3 2)
  exact ⟨A, h1⟩

/-- The singular part of the `t` derivative of the solution. -/
noncomputable def dop (h : ℕ) (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := sprim fun q => fw h q * rop h u q

theorem dop_le {C : ℝ} (hC : ∀ p q : ℝ × ℝ, q ∈ box p.1 p.2 → p.2 ≤ Real.pi → |ker h p q| ≤ C) {u : ℝ × ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (box S Real.pi))) {p : ℝ × ℝ} (hp : p ∈ box S Real.pi) (ht : p.2 < Real.pi) :
    ENNReal.ofReal |dop h u p| ≤ ENNReal.ofReal (4 * (h * (h + 1)) * C) *
      ∫⁻ q in box S Real.pi, ENNReal.ofReal |u q| * hk q.1 (Real.pi - p.2) := by
  set y := Real.pi - p.2 with hy
  have hy0 : 0 < y := by linarith
  set μ := volume.restrict (box S Real.pi) with hμ
  have hκ : (0 : ℝ) ≤ 4 * (h * (h + 1)) := by positivity
  have h1 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc 0 p.1)) fun x => fw h (x, p.2) * rop h u (x, p.2)
  simp only [Real.enorm_eq_ofReal_abs] at h1
  refine h1.trans ?_
  have h2 : ∀ x ∈ Ioc 0 p.1, ENNReal.ofReal |fw h (x, p.2) * rop h u (x, p.2)| ≤ ENNReal.ofReal (4 * (h * (h + 1)) * C) *
      ∫⁻ q, {z : ℝ × (ℝ × ℝ) | z.2.1 ≤ z.1}.indicator (fun z => ENNReal.ofReal (cw (z.1, y)) * ENNReal.ofReal |u z.2|) (x, q) ∂μ := fun x hx => by
    have hw : 0 ≤ cw (x, y) := cw_nonneg hx.1.le hy0.le
    have h3 := ofReal_abs_rop_le h hC u (p := (x, p.2)) ht.le
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), fw, abs_of_nonneg (mul_nonneg hκ hw), ENNReal.ofReal_mul hκ, ENNReal.ofReal_mul hκ]
    calc _ ≤ ENNReal.ofReal (4 * (h * (h + 1))) * ENNReal.ofReal (cw (x, y)) * (ENNReal.ofReal C * ∫⁻ q in box x p.2, ENNReal.ofReal |u q|) := by
          gcongr
      _ = ENNReal.ofReal (4 * (h * (h + 1))) * ENNReal.ofReal C * ∫⁻ q in box x p.2, ENNReal.ofReal (cw (x, y)) * ENNReal.ofReal |u q| := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
      _ ≤ _ := by
          refine mul_le_mul' le_rfl ?_
          have e : box x p.2 ⊆ box S Real.pi := box_mono (hx.2.trans hp.1.2) ht.le
          rw [← lintegral_indicator (measurableSet_box _ _), hμ, ← lintegral_indicator (measurableSet_box _ _)]
          refine lintegral_mono fun q => ?_
          by_cases hq : q ∈ box x p.2
          · rw [indicator_of_mem hq, indicator_of_mem (e hq), indicator_of_mem (show (x, q) ∈ {z : ℝ × (ℝ × ℝ) | z.2.1 ≤ z.1} from hq.1.2)]
          · rw [indicator_of_notMem hq]; exact zero_le
  refine (setLIntegral_mono' measurableSet_Ioc h2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl ?_
  have hm : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.2.1 ≤ z.1} := measurableSet_le (by fun_prop) (by fun_prop)
  have hum : AEMeasurable (fun z : ℝ × (ℝ × ℝ) => ENNReal.ofReal |u z.2|) ((volume.restrict (Ioc 0 p.1)).prod μ) :=
    (continuous_abs.comp_aestronglyMeasurable (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).aemeasurable.ennreal_ofReal
  have hcm : Measurable fun z : ℝ × (ℝ × ℝ) => ENNReal.ofReal (cw (z.1, y)) :=
    (measurable_cw.comp (by fun_prop : Measurable fun z : ℝ × (ℝ × ℝ) => (z.1, y))).ennreal_ofReal
  have hsw := (hcm.aemeasurable.mul hum).indicator hm
  rw [lintegral_lintegral_swap (f := fun x q => {z : ℝ × (ℝ × ℝ) | z.2.1 ≤ z.1}.indicator
    (fun z => ENNReal.ofReal (cw (z.1, y)) * ENNReal.ofReal |u z.2|) (x, q)) hsw]
  refine lintegral_mono_ae ((ae_restrict_mem (measurableSet_box _ _)).mono fun q hq => ?_)
  calc _ ≤ ∫⁻ x in Ici q.1, ENNReal.ofReal |u q| * ENNReal.ofReal (cw (x, y)) := by
        rw [← lintegral_indicator measurableSet_Ici]
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x => ?_)
        by_cases hx : q.1 ≤ x
        · rw [indicator_of_mem (show (x, q) ∈ {z : ℝ × (ℝ × ℝ) | z.2.1 ≤ z.1} from hx), indicator_of_mem (show x ∈ Ici q.1 from hx), mul_comm]
        · rw [indicator_of_notMem (show (x, q) ∉ {z : ℝ × (ℝ × ℝ) | z.2.1 ≤ z.1} from hx)]; exact zero_le
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_congr Ioi_ae_eq_Ici.symm]
        gcongr
        exact lintegral_cw_le hq.1.1 hy0

theorem lintegral_dop_le (hS : 0 ≤ S) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ p q : ℝ × ℝ, q ∈ box p.1 p.2 → p.2 ≤ Real.pi → |ker h p q| ≤ C)
    {u : ℝ × ℝ → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (box S Real.pi))) :
    ∫⁻ p in box S Real.pi, ENNReal.ofReal (dop h u p ^ 2) ≤
      ENNReal.ofReal ((4 * (h * (h + 1)) * C * Real.sqrt (16 * Real.pi * S)) ^ 2) * ∫⁻ p in box S Real.pi, ENNReal.ofReal (u p ^ 2) := by
  have hpi := Real.pi_pos
  have hκ : (0 : ℝ) ≤ 4 * (h * (h + 1)) * C := by positivity
  set μ := volume.restrict (box S Real.pi) with hμ
  set N : ℝ → ℝ≥0∞ := fun y => (∫⁻ q, ENNReal.ofReal |u q| * hk q.1 y ∂μ) ^ 2 with hN
  have hum : AEMeasurable (fun q => ENNReal.ofReal |u q|) μ := (continuous_abs.comp_aestronglyMeasurable hu).aemeasurable.ennreal_ofReal
  have hNm : Measurable N := by
    refine Measurable.pow_const ?_ 2
    have h1 : ∀ y, ∫⁻ q, ENNReal.ofReal |u q| * hk q.1 y ∂μ = ∫⁻ q, hum.mk _ q * hk q.1 y ∂μ := fun y =>
      lintegral_congr_ae (hum.ae_eq_mk.mono fun q hq => by simp only [hq])
    simp_rw [h1]
    exact Measurable.lintegral_prod_right' (f := fun z : ℝ × (ℝ × ℝ) => hum.mk _ z.2 * hk z.2.1 z.1)
      ((hum.measurable_mk.comp measurable_snd).mul (by fun_prop))
  have h1 : ∫⁻ p, ENNReal.ofReal (dop h u p ^ 2) ∂μ ≤ ∫⁻ p, ENNReal.ofReal ((4 * (h * (h + 1)) * C) ^ 2) * N (Real.pi - p.2) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_box _ _), ae_restrict_of_ae (ae_snd_ne Real.pi)] with p hp h2
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow hκ, ← mul_pow]
    exact pow_le_pow_left' (dop_le h hC hu hp (lt_of_le_of_ne hp.2.2 h2)) 2
  have h2 : ∫⁻ t in Ioc 0 Real.pi, N (Real.pi - t) ≤ ∫⁻ y in Ioi 0, N y := by
    have h3 := (Measure.measurePreserving_sub_left volume Real.pi).setLIntegral_comp_preimage measurableSet_Ioi (s := Ioi 0) hNm
    rw [← h3, ← setLIntegral_congr (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := Real.pi))]
    exact lintegral_mono_set fun t ht => sub_pos.2 ht.2
  have h3 : ∫⁻ p, N (Real.pi - p.2) ∂μ ≤ ENNReal.ofReal S * ∫⁻ y in Ioi 0, N y := by
    have := lintegral_prod_mul (μ := volume.restrict (Ioc 0 S)) (ν := volume.restrict (Ioc 0 Real.pi)) (f := fun _ => 1)
      (g := fun t => N (Real.pi - t)) (by fun_prop) (hNm.comp (by fun_prop)).aemeasurable
    simp only [one_mul] at this
    rw [hμ, restrict_box_eq, this, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    gcongr
  have h4 := lintegral_hilbert hum
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_pow (4 * _ * C), ENNReal.ofReal_mul (sq_nonneg _), Real.sq_sqrt (by positivity),
    mul_assoc (ENNReal.ofReal _)]
  refine mul_le_mul' le_rfl ?_
  refine h3.trans ((mul_le_mul_right h4 _).trans_eq ?_)
  simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 16 = 16 by simp]
  ring

/-- The product `κ W₀ F` is integrable below each height `T < π`, and almost all its slices are integrable. -/
theorem slice_fw_rop {u : ℝ × ℝ → ℝ} (hu : IntegrableOn u (box S Real.pi)) :
    ∀ᵐ p ∂volume.restrict (box S Real.pi), IntegrableOn (fun x => fw h (x, p.2) * rop h u (x, p.2)) (Ioc 0 S) :=
  ae_box_of_lt fun _ hT => ae_snd (S := S) (slice_integrable (dprim_rop h hT (hu.mono_set (box_mono le_rfl hT.le))).1)

theorem exists_dop_op (hS : 0 ≤ S) : ∃ A : Lp ℝ 2 (volume.restrict (box S Real.pi)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S Real.pi)),
    ∀ u : Lp ℝ 2 (volume.restrict (box S Real.pi)), A u =ᵐ[volume.restrict (box S Real.pi)] dop h u := by
  obtain ⟨C, hC0, hC⟩ := exists_ker_bound h
  have hmem : ∀ᵐ p ∂volume.restrict (box S Real.pi), p ∈ box S Real.pi := ae_restrict_mem (measurableSet_box _ _)
  have hi : ∀ u : ℝ × ℝ → ℝ, MemLp u 2 (volume.restrict (box S Real.pi)) → IntegrableOn u (box S Real.pi) := fun u hu => hu.integrable one_le_two
  obtain ⟨A, h1, -⟩ := exists_clm (μ := volume.restrict (box S Real.pi)) (ν := volume.restrict (box S Real.pi)) (dop h)
    (C := 4 * (h * (h + 1)) * C * Real.sqrt (16 * Real.pi * S)) (by positivity)
    (fun u hu => aestronglyMeasurable_sprim ((measurable_fw h).aestronglyMeasurable.mul (aestronglyMeasurable_rop h hu.aestronglyMeasurable)))
    (fun u u' hu hu' => by
      filter_upwards [hmem, slice_fw_rop h (hi u hu), slice_fw_rop h (hi u' hu')] with p hp h2 h3
      rw [dop, dop, dop, sprim, sprim, sprim, ← integral_add (h2.mono_set (Ioc_subset_Ioc_right hp.1.2)) (h3.mono_set (Ioc_subset_Ioc_right hp.1.2))]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [rop_add h (hi u hu) (hi u' hu') (p := (x, p.2)) ⟨⟨hx.1, hx.2.trans hp.1.2⟩, hp.2⟩, mul_add])
    (fun a u _ => .of_forall fun p => by
      simp only [dop]; rw [← sprim_const_mul]; congr 1; funext q; rw [rop_const_mul]; ring)
    (fun u u' hu => sprim_congr (hmem.mono fun p hp => by simp only [rop_congr h hu hp.1.2 hp.2.2]))
    (fun u hu => lintegral_dop_le h hS hC0 hC hu.aestronglyMeasurable)
  exact ⟨A, h1⟩

end Rop

end HalfStrip.FreeCorner
