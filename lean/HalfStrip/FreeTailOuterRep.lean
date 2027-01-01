/-
The outer part of a tail, 28: the representatives of `g` and `e`.
-/
import HalfStrip.FreeTailOuterStrip

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c lam : ℝ} {g e l : ℝ × ℝ → ℝ}

/-- From almost every line to the band. -/
theorem ae_band {F G : ℝ × ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) (h : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), (fun U => F (U, v)) =ᵐ[volume] fun U => G (U, v)) :
    F =ᵐ[volume.restrict (band c)] G := by
  rw [band_measure]
  have hs : MeasurableSet {p : ℝ × ℝ | F p = G p} := measurableSet_eq_fun hF hG
  have h1 : ∀ᵐ q ∂(volume.restrict (Ioo (-c) c)).prod (volume : Measure ℝ), F q.swap = G q.swap :=
    (Measure.ae_prod_iff_ae_ae (measurable_swap hs)).mpr h
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1

/-- The primitive in `U`. -/
noncomputable def JJ (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ t in (0 : ℝ)..p.1, h (t, p.2)

theorem JJ_meas {h : ℝ × ℝ → ℝ} (hh : Measurable h) : Measurable (JJ h) := by
  have key : ∀ S : Set ((ℝ × ℝ) × ℝ), MeasurableSet S → Measurable fun p : ℝ × ℝ => ∫ t, S.indicator (fun q => h (q.2, q.1.2)) (p, t) := fun S hS =>
    (StronglyMeasurable.integral_prod_right' (f := S.indicator fun q : (ℝ × ℝ) × ℝ => h (q.2, q.1.2))
      ((Measurable.indicator (by fun_prop) hS).stronglyMeasurable)).measurable
  have m1 := key {q | 0 < q.2 ∧ q.2 ≤ q.1.1} ((measurableSet_lt (f := fun _ => (0 : ℝ)) (g := fun q : (ℝ × ℝ) × ℝ => q.2) (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (f := fun q : (ℝ × ℝ) × ℝ => q.2) (g := fun q => q.1.1) (by fun_prop) (by fun_prop)))
  have m2 := key {q | q.1.1 < q.2 ∧ q.2 ≤ 0} ((measurableSet_lt (f := fun q : (ℝ × ℝ) × ℝ => q.1.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (f := fun q : (ℝ × ℝ) × ℝ => q.2) (g := fun _ => (0 : ℝ)) (by fun_prop) (by fun_prop)))
  have e : JJ h = fun p => (∫ t, ({q : (ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.1}).indicator (fun q => h (q.2, q.1.2)) (p, t)) -
      ∫ t, ({q : (ℝ × ℝ) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ 0}).indicator (fun q => h (q.2, q.1.2)) (p, t) := by
    ext p
    rw [JJ, intervalIntegral, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    rfl
  rw [e]; exact m1.sub m2

theorem JJ_bound {h : ℝ × ℝ → ℝ} {v : ℝ} (hh : LocallyIntegrable fun U => h (U, v)) {U R : ℝ} (hU : |U| ≤ R) : |JJ h (U, v)| ≤ kk h R v := by
  have hR := (abs_nonneg U).trans hU
  have i1 : IntegrableOn (fun U => |h (U, v)|) (Icc (-R) R) := (hh.integrableOn_isCompact isCompact_Icc).abs
  have := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun t => h (t, v)) (a := 0) (b := U) (μ := volume)
  rw [JJ, ← Real.norm_eq_abs]
  refine this.trans (setIntegral_mono_set i1 (ae_of_all _ fun x => abs_nonneg _) (ae_of_all _ ?_))
  refine uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨by linarith, hR⟩ (abs_le.mp hU))

theorem rep (mg : Measurable g) (me : Measurable e) (ml : Measurable l) (h : Weak c lam g e l) (sg : Str c g) (se : Str c e) (sl : Str c l)
    (jg : ∀ q, Integrable (fun p => g p * fam q p.1) (volume.restrict (band c))) (je : ∀ q, Integrable (fun p => e p * fam q p.1) (volume.restrict (band c))) :
    ∃ G E : ℝ × ℝ → ℝ, Measurable E ∧ Continuous G ∧ (∀ U, IntegrableOn (fun x => E (U, x)) (Ioo (-c) c)) ∧
      (∀ U, ∀ v ∈ Icc (-c) c, G (U, v) = ∫ x in Ioo (-c) v, E (U, x)) ∧
      ∀ᵐ v ∂volume.restrict (Ioo (-c) c), LocallyIntegrable (fun U => l (U, v)) ∧ LocallyIntegrable (fun U => g (U, v)) ∧
        ((fun U => E (U, v)) =ᵐ[volume] fun U => e (U, v)) ∧ ((fun U => G (U, v)) =ᵐ[volume] fun U => g (U, v)) ∧
        ∀ U₁ U₂, E (U₂, v) - E (U₁, v) = ∫ U in U₁..U₂, rh lam g l (U, v) := by
  set r := rh lam g l with hr
  have mr : Measurable r := rh_meas mg ml
  have sr : Str c r := rh_str sg sl
  obtain ⟨ρ, X, cρ, sρ, iρ, hX⟩ := exists_ch
  have mJ := JJ_meas mr
  have mρ := cρ.continuous.measurable
  set C : ℝ → ℝ := fun v => ∫ U, (e (U, v) - JJ r (U, v)) * ρ U with hC
  have mC : Measurable C := (StronglyMeasurable.integral_prod_left' (f := fun p : ℝ × ℝ => (e p - JJ r p) * ρ p.1) (by
    exact Measurable.stronglyMeasurable (by fun_prop))).measurable
  set E : ℝ × ℝ → ℝ := fun p => JJ r p + C p.2 with hE
  have mE : Measurable E := by fun_prop
  -- the equation on almost every line
  have eE : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), (fun U => E (U, v)) =ᵐ[volume] fun U => e (U, v) := by
    have w : ∀ q, ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∫ U, (e (U, v) * (fam q U - (∫ t, fam q t) * ρ U) + r (U, v) * X q U) = 0 := by
      intro q
      obtain ⟨cX, a, b, hab, z1, z2, hd⟩ := hX q
      exact h.line_e cX (HasCompactSupport.intro isCompact_Icc z1) ((fam_smooth q).sub (contDiff_const.mul cρ)) (HasCompactSupport.intro isCompact_Icc z2) hd
    filter_upwards [ae_all_iff.mpr w, se.loc, sr.loc] with v h1 h2 h3
    exact (weak_line cρ sρ hX h2 h3 h1).symm
  have eE' : E =ᵐ[volume.restrict (band c)] e := ae_band mE me eE
  have bC : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), |C v| ≤ kk e 1 v + kk r 1 v := by
    filter_upwards [eE, se.loc, sr.loc] with v h1 h2 h3
    have i1 : IntegrableOn (fun U => |e (U, v)|) (Icc (-1) 1) := (h2.integrableOn_isCompact isCompact_Icc).abs
    have k0 : 0 ≤ kk e 1 v + kk r 1 v := add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
    have hle : ∀ᵐ U ∂volume.restrict (Ioo (0 : ℝ) 1), |C v| ≤ |e (U, v)| + kk r 1 v := by
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioo] with U hU hm
      have e1 : C v = e (U, v) - JJ r (U, v) := by rw [← hU]; simp [hE]
      rw [e1]
      exact (abs_sub _ _).trans (by gcongr; exact JJ_bound h3 (by rw [abs_of_pos hm.1]; exact hm.2.le))
    have i2 : IntegrableOn (fun U => |e (U, v)|) (Ioo 0 1) := i1.mono_set fun x hx => ⟨by linarith [hx.1], hx.2.le⟩
    have ig2 : ∀ v, IntegrableOn (fun U => |e (U, v)|) (Ioo 0 1) → Integrable (fun U => |e (U, v)| + kk r 1 v) (volume.restrict (Ioo (0 : ℝ) 1)) := fun v h => h.add (integrable_const _)
    have := integral_mono_ae (integrable_const _) (ig2 v i2) hle
    have e2 : ∫ U in Ioo (0 : ℝ) 1, |C v| = |C v| := by simp
    have e3 : ∫ U in Ioo (0 : ℝ) 1, (|e (U, v)| + kk r 1 v) = (∫ U in Ioo (0 : ℝ) 1, |e (U, v)|) + kk r 1 v := by
      rw [integral_add i2 (integrable_const _)]; simp
    rw [e2, e3] at this
    refine this.trans (by gcongr; exact setIntegral_mono_set i1 (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun x (hx : x ∈ Ioo (0 : ℝ) 1) => ⟨by linarith [hx.1], hx.2.le⟩))
  set K : ℝ → ℝ → ℝ := fun R v => kk r R v + (kk e 1 v + kk r 1 v) with hK
  have iK : ∀ R, IntegrableOn (K R) (Ioo (-c) c) := fun R => (sr.kk R).add ((se.kk 1).add (sr.kk 1))
  have bE : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∀ R U, |U| ≤ R → ‖E (U, v)‖ ≤ K R v := by
    filter_upwards [bC, sr.loc] with v h1 h2 R U hU
    exact (norm_add_le _ _).trans (add_le_add (JJ_bound h2 hU) h1)
  have iE : ∀ U, IntegrableOn (fun x => E (U, x)) (Ioo (-c) c) := by
    intro U
    refine (iK |U|).mono' (mE.comp (by fun_prop : Measurable fun x : ℝ => (U, x))).aestronglyMeasurable ?_
    filter_upwards [bE] with v hv using hv _ U le_rfl
  set G : ℝ × ℝ → ℝ := fun p => ∫ x in Ioo (-c) c, if x < p.2 then E (p.1, x) else 0 with hG
  have mif : ∀ p : ℝ × ℝ, Measurable fun x => if x < p.2 then E (p.1, x) else 0 := fun p =>
    Measurable.ite (measurableSet_lt measurable_id measurable_const) (mE.comp (by fun_prop)) measurable_const
  have cG : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun p₀ => ?_
    refine continuousAt_of_dominated (bound := K (|p₀.1| + 1)) (Eventually.of_forall fun p => (mif p).aestronglyMeasurable) ?_ (iK _) ?_
    · have : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, |p.1| < |p₀.1| + 1 := (by fun_prop : Continuous fun p : ℝ × ℝ => |p.1|).continuousAt.eventually_lt_const (by linarith)
      filter_upwards [this] with p hp
      filter_upwards [bE] with v hv
      have := hv _ _ hp.le
      split_ifs
      · exact this
      · rw [norm_zero]; exact (norm_nonneg _).trans this
    · have : ∀ᵐ x ∂volume.restrict (Ioo (-c) c), x ≠ p₀.2 := ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [this, sr.loc] with x hx hl
      have cE : Continuous fun p : ℝ × ℝ => E (p.1, x) := by
        have c1 : Continuous fun U => JJ r (U, x) := intervalIntegral.continuous_primitive (locInt_ii hl) 0
        exact (c1.comp continuous_fst).add (continuous_const (y := C x))
      rcases lt_or_gt_of_ne hx with h1 | h1
      · refine cE.continuousAt.congr ?_
        filter_upwards [continuous_snd.continuousAt.eventually_const_lt h1] with p hp
        rw [ite_eq_left hp]
      · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
        filter_upwards [continuous_snd.continuousAt.eventually_lt_const h1] with p hp
        rw [ite_eq_right (not_lt.mpr (le_of_lt hp))]
  refine ⟨G, E, mE, cG, iE, fun U v hv => ?_, ?_⟩
  · rw [hG]; simp only
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1; ext x
    by_cases h1 : x < v
    · by_cases h2 : -c < x
      · have a1 : x ∈ Ioo (-c) c := ⟨h2, h1.trans_le hv.2⟩
        have a2 : x ∈ Ioo (-c) v := ⟨h2, h1⟩
        rw [indicator_of_mem a1, indicator_of_mem a2, ite_eq_left h1]
      · rw [indicator_of_notMem fun hh => h2 hh.1, indicator_of_notMem fun hh => h2 hh.1]
    · rw [indicator_of_notMem (s := Ioo (-c) v) fun hh => h1 hh.2]
      by_cases h2 : x ∈ Ioo (-c) c
      · rw [indicator_of_mem h2, ite_eq_right h1]
      · rw [indicator_of_notMem h2]
  · have w : ∀ q, ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∫ U, g (U, v) * fam q U = ∫ U, G (U, v) * fam q U := by
      intro q
      have mf := (fam_smooth q).continuous.measurable
      have i1 : Integrable (fun p => E p * fam q p.1) ((volume : Measure ℝ).prod (volume.restrict (Ioo (-c) c))) := by
        rw [← band_measure]
        refine (je q).congr ?_
        filter_upwards [eE'] with p hp; rw [hp]
      have a1 : ∀ᵐ x ∂volume.restrict (Ioo (-c) c), ∫ U, e (U, x) * fam q U = ∫ U, E (U, x) * fam q U := by
        filter_upwards [eE] with x hx
        refine integral_congr_ae ?_
        filter_upwards [hx] with U hU; rw [hU]
      filter_upwards [h.line_g (fam_smooth q) (fam_supp q) (je q) (jg q)] with v hv
      rw [hv]
      have i2 : Integrable (Function.uncurry fun U x : ℝ => (if x < v then E (U, x) else 0) * fam q U) ((volume : Measure ℝ).prod (volume.restrict (Ioo (-c) c))) := by
        refine (i1.indicator (s := {p : ℝ × ℝ | p.2 < v}) (measurableSet_lt (by fun_prop) (by fun_prop))).congr (ae_of_all _ fun p => ?_)
        by_cases hp : p.2 < v <;> simp [Function.uncurry, indicator, hp]
      calc _ = ∫ x in Ioo (-c) c, ∫ U, (if x < v then E (U, x) else 0) * fam q U := by
            refine integral_congr_ae ?_
            filter_upwards [a1] with x hx
            split_ifs
            · exact hx
            · simp
        _ = ∫ U, ∫ x in Ioo (-c) c, (if x < v then E (U, x) else 0) * fam q U := (integral_integral_swap i2).symm
        _ = _ := by congr 1; ext U; rw [integral_mul_const]
    filter_upwards [ae_all_iff.mpr w, sg.loc, sl.loc, sr.loc, eE] with v h1 h2 h3 h4 h5
    refine ⟨h3, h2, h5, ?_, fun U₁ U₂ => ?_⟩
    · have cv : Continuous fun U => G (U, v) := by fun_prop
      have i3 := h2.sub cv.locallyIntegrable
      have im : ∀ {F : ℝ → ℝ} (q), LocallyIntegrable F → Integrable fun U => F U * fam q U := by
        intro F q hF
        simpa only [smul_eq_mul, mul_comm] using hF.integrable_smul_left_of_hasCompactSupport (fam_smooth q).continuous (fam_supp q)
      have := fam_zero i3 fun q => by
        have : ∀ U, fam q U * ((fun U => g (U, v)) - fun U => G (U, v)) U = g (U, v) * fam q U - G (U, v) * fam q U := fun U => by simp only [Pi.sub_apply]; ring
        simp only [this]
        rw [integral_sub (im q h2) (im q cv.locallyIntegrable), h1 q, sub_self]
      filter_upwards [this] with U hU
      simp only [Pi.sub_apply, Pi.zero_apply] at hU
      linarith
    · simp only [hE, JJ]
      rw [add_sub_add_right_eq_sub, intervalIntegral.integral_interval_sub_left (locInt_ii h4 _ _) (locInt_ii h4 _ _)]

end HalfStrip.FreeTail.Outer
