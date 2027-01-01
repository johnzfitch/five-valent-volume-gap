/-
The left end, part 4: the slices of `F_t` near the corner `(0, π)` for a free wall `t = π`, `n = h + 1/2`. After a cutoff in `t` the function is
the solution of the model equation with a square integrable right side `u`, and `HalfStrip/FreeCorner*.lean` bounds its `t` derivative.
-/
import FreeEnd.LeftEndSmall
import HalfStrip.FreeCornerOp
import HalfStrip.FreeCornerPot

namespace FreeEnd.LeftEnd

open MeasureTheory Set HalfStrip HalfStrip.Corner HalfStrip.FreeCorner
open scoped ENNReal ContDiff

/-- The cutoff: zero for `t ≤ 1` and one for `t ≥ 2`. -/
noncomputable def cu (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

theorem cu_smooth : ContDiff ℝ ∞ cu := Real.smoothTransition.contDiff.comp (by fun_prop)

theorem cu_zero {t : ℝ} (h : t ≤ 1) : cu t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cu_one {t : ℝ} (h : 2 ≤ t) : cu t = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem dcu_zero {t : ℝ} (h : t < 1 ∨ 2 < t) : deriv cu t = 0 := by
  rcases h with h | h
  · have : cu =ᶠ[nhds t] fun _ => 0 := Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy => cu_zero (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  · have : cu =ᶠ[nhds t] fun _ => 1 := Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy => cu_one (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]

theorem dcu_two {t : ℝ} (h : 2 ≤ t) : deriv cu t = 0 := by
  have hc : Continuous (deriv cu) := cu_smooth.continuous_deriv (by simp)
  have h2 : closure (Ioi 2) ⊆ {x | deriv cu x = 0} := closure_minimal (fun x hx => dcu_zero (.inr hx)) (isClosed_eq hc continuous_const)
  rw [closure_Ioi] at h2
  exact h2 h

theorem exists_dcu_bound : ∃ D, 0 ≤ D ∧ ∀ t ∈ Icc 0 Real.pi, |deriv cu t| ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).exists_bound_of_continuousOn (cu_smooth.continuous_deriv (by simp)).continuousOn
  exact ⟨|D|, abs_nonneg _, fun t ht => (hD t ht).trans (le_abs_self _)⟩

/-- The potential is bounded away from the corners. -/
theorem exists_pot_bound (m n : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K, 0 ≤ K ∧ ∀ p ∈ Icc 0 2 ×ˢ Icc 0 Real.pi, (ε ≤ p.1 ∨ ε ≤ p.2 ∧ p.2 ≤ Real.pi - ε) →
    |potential m n 0 0 p| ≤ K := by
  have hc : IsClosed {p : ℝ × ℝ | ε ≤ p.1 ∨ ε ≤ p.2 ∧ p.2 ≤ Real.pi - ε} :=
    (isClosed_le continuous_const continuous_fst).union ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have hK : IsCompact ((Icc 0 2 ×ˢ Icc 0 Real.pi) ∩ {p : ℝ × ℝ | ε ≤ p.1 ∨ ε ≤ p.2 ∧ p.2 ≤ Real.pi - ε}) := (isCompact_Icc.prod isCompact_Icc).inter_right hc
  obtain ⟨K, h⟩ := hK.exists_bound_of_continuousOn (f := potential m n 0 0) (by
    intro p hp
    have hp1 := closed_box_sub 2 hp.1
    have h1 : 0 < Real.cosh p.1 - Real.cos p.2 := ch_sub_pos hp1 fun e => by
      have := hp.2; rw [e] at this; rcases this with h | h
      · exact absurd h (not_le.2 hε)
      · exact absurd h.1 (not_le.2 hε)
    have h2 : 0 < Real.cosh p.1 + Real.cos p.2 := ch_add_pos hp1 fun e => by
      have := hp.2; rw [e] at this; rcases this with h | h
      · exact absurd h (not_le.2 hε)
      · have := h.2; simp only at this; linarith
    refine ContinuousAt.continuousWithinAt ?_
    unfold potential
    exact ContinuousAt.mul (by fun_prop) (ContinuousAt.add (ContinuousAt.add (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 h1.ne')))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 h2.ne'))))
  exact ⟨|K|, abs_nonneg _, fun p hp h' => (h p ⟨hp, h'⟩).trans (le_abs_self _)⟩

/-- The slice in `t` of the singular part of the derivative. -/
theorem lintegral_dop_slice (h : ℕ) : ∃ C, 0 ≤ C ∧ ∀ u : ℝ × ℝ → ℝ, AEStronglyMeasurable u (volume.restrict (box 1 Real.pi)) → ∀ s ∈ Ioc (0 : ℝ) 1,
    ∫⁻ t in Ioo 0 Real.pi, ENNReal.ofReal (dop h u (s, t) ^ 2) ≤ ENNReal.ofReal C * ∫⁻ p in box 1 Real.pi, ENNReal.ofReal (u p ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_ker_bound h
  have hpi := Real.pi_pos
  have hκ : (0 : ℝ) ≤ 4 * (h * (h + 1)) * C := by positivity
  refine ⟨(4 * (h * (h + 1)) * C) ^ 2 * (16 * Real.pi), by positivity, fun u hu s hs => ?_⟩
  set μ := volume.restrict (box 1 Real.pi) with hμ
  set N : ℝ → ℝ≥0∞ := fun y => (∫⁻ q, ENNReal.ofReal |u q| * hk q.1 y ∂μ) ^ 2 with hN
  have hum : AEMeasurable (fun q => ENNReal.ofReal |u q|) μ := (continuous_abs.comp_aestronglyMeasurable hu).aemeasurable.ennreal_ofReal
  have hNm : Measurable N := by
    refine Measurable.pow_const ?_ 2
    have h1 : ∀ y, ∫⁻ q, ENNReal.ofReal |u q| * hk q.1 y ∂μ = ∫⁻ q, hum.mk _ q * hk q.1 y ∂μ := fun y =>
      lintegral_congr_ae (hum.ae_eq_mk.mono fun q hq => by simp only [hq])
    simp_rw [h1]
    exact Measurable.lintegral_prod_right' (f := fun z : ℝ × (ℝ × ℝ) => hum.mk _ z.2 * hk z.2.1 z.1)
      ((hum.measurable_mk.comp measurable_snd).mul (by fun_prop))
  have h1 : ∫⁻ t in Ioo 0 Real.pi, ENNReal.ofReal (dop h u (s, t) ^ 2) ≤
      ∫⁻ t in Ioo 0 Real.pi, ENNReal.ofReal ((4 * (h * (h + 1)) * C) ^ 2) * N (Real.pi - t) := by
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow hκ, ← mul_pow]
    exact pow_le_pow_left' (dop_le h hC hu (p := (s, t)) ⟨hs, ht.1, ht.2.le⟩ ht.2) 2
  have h2 : ∫⁻ t in Ioo 0 Real.pi, N (Real.pi - t) ≤ ∫⁻ y in Ioi 0, N y := by
    rw [← (Measure.measurePreserving_sub_left volume Real.pi).setLIntegral_comp_preimage measurableSet_Ioi (s := Ioi 0) hNm]
    exact lintegral_mono_set fun t ht => sub_pos.2 ht.2
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc (ENNReal.ofReal _)]
  refine mul_le_mul' le_rfl (h2.trans ((lintegral_hilbert hum).trans_eq ?_))
  simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 16 = 16 by simp]

/-- The slices at the free corner in terms of the right side of the model equation. -/
theorem free_slice (h : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (closed : Prop) (m n : ℝ) (F : ℝ × ℝ → ℝ) (M N : ℝ), Bd m n closed F M N → ∀ (u : ℝ × ℝ → ℝ) (A : ℝ),
    (∀ q ∈ box 1 Real.pi, u q = cu q.2 * mx F q + deriv cu q.2 * tprimC (mx F) q + fw h q * (cu q.2 * F q)) →
    AEStronglyMeasurable u (volume.restrict (box 1 Real.pi)) → IntegrableOn (fun q => u q ^ 2) (box 1 Real.pi) →
    ∫ q in box 1 Real.pi, u q ^ 2 ≤ A → ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (Real.pi - 1)..Real.pi, ft F (s, t) ^ 2 ≤ C * A := by
  obtain ⟨C, hC0, hC⟩ := lintegral_dop_slice h
  refine ⟨2 + 2 * C, by positivity, fun closed m n F M N hB u A hu um ui hA s hs => ?_⟩
  have hpi := Real.pi_gt_three
  have hA0 : 0 ≤ A := (integral_nonneg fun _ => sq_nonneg _).trans hA
  have hmc : Continuous (mx F) := (mx_smooth hB.core.1).continuous
  have hfc : Continuous (ft F) := (ft_smooth hB.core.1).continuous
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_, intervalIntegral.integral_zero]
    · positivity
    · rw [uIcc_of_le (by linarith)] at ht
      simp only
      rw [ft_zero hB.core.1 hB.core.2.2.2.1 ⟨by linarith [ht.1], ht.2⟩]; ring
  have uL : MemLp u 2 (volume.restrict (box 1 Real.pi)) := (memLp_two_iff_integrable_sq um).2 ui
  have u1 : IntegrableOn u (box 1 Real.pi) := uL.integrable one_le_two
  have hmi : ∀ S T, IntegrableOn (mx F) (box S T) := fun S T =>
    (hmc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  set v : ℝ × ℝ → ℝ := fun q => cu q.2 * mx F q + deriv cu q.2 * tprimC (mx F) q with hv
  have hdv : ∀ q ∈ box 1 Real.pi, dprim v q = cu q.2 * F q := fun q hq => by
    rw [hv, dprim_cut_snd (cu_smooth.of_le (by simp)) (hmi _ _), hB.dprim hq.1.1.le ⟨hq.2.1.le, hq.2.2⟩]
  have vi : ∀ T, IntegrableOn v (box 1 T) := fun T =>
    (integrableOn_swap (integrableOn_fst_mul cu_smooth.continuous (integrableOn_swap (hmi 1 T)))).add
      (integrableOn_swap (integrableOn_fst_mul (cu_smooth.continuous_deriv (by simp)) (integrableOn_swap (integrableOn_tprimC (hmi 1 T)))))
  have huv : ∀ q ∈ box 1 Real.pi, u q = v q + fw h q * dprim v q := fun q hq => by rw [hu q hq, hdv q hq]
  -- the function is the solution of the model equation
  have hr : ∀ q ∈ box 1 Real.pi, q.2 < Real.pi → rop h u q = cu q.2 * F q := fun q hq hq2 => by
    rw [← hdv q hq, ← rop_repr h hq2 ((vi q.2).mono_set (box_mono hq.1.2 le_rfl))]
    refine setIntegral_congr_fun (measurableSet_box _ _) fun r hr => ?_
    simp only
    rw [huv r (box_subset hq hr)]
  have key : ∀ t ∈ Ioo (Real.pi - 1) Real.pi, ft F (s, t) = sprim u (s, t) - dop h u (s, t) := fun t ht => by
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have hq : ∀ x ∈ Ioc 0 s, ((x, t) : ℝ × ℝ) ∈ box 1 Real.pi := fun x hx => ⟨⟨hx.1, hx.2.trans hs.2⟩, by linarith, ht.2.le⟩
    have e1 : ∀ x ∈ Ioc 0 s, u (x, t) = mx F (x, t) + fw h (x, t) * F (x, t) := fun x hx => by
      rw [hu _ (hq x hx)]; simp only [cu_one ht2, dcu_two ht2]; ring
    have e2 : ∀ x ∈ Ioc 0 s, fw h (x, t) * rop h u (x, t) = fw h (x, t) * F (x, t) := fun x hx => by
      rw [hr _ (hq x hx) ht.2]; simp only [cu_one ht2]; ring
    have i1 : IntegrableOn (fun x => mx F (x, t)) (Ioc 0 s) :=
      (Continuous.integrableOn_Icc (by fun_prop : Continuous fun x => mx F (x, t))).mono_set Ioc_subset_Icc_self
    have i2 : IntegrableOn (fun x => fw h (x, t) * F (x, t)) (Ioc 0 s) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      have h1 : Continuous fun x : ℝ => ((x, t) : ℝ × ℝ) := by fun_prop
      exact ((continuousOn_fw h).comp h1.continuousOn fun x _ => ht.2).mul (hB.core.1.continuous.comp h1).continuousOn
    rw [dop, sprim, sprim]
    simp only
    rw [setIntegral_congr_fun measurableSet_Ioc e1, setIntegral_congr_fun measurableSet_Ioc e2, integral_add i1 i2, add_sub_cancel_right,
      ← intervalIntegral.integral_of_le hs.1, ft_eq hB.core.1 hB.core.2.2.2.1 ⟨by linarith, ht.2.le⟩]
  -- the regular part
  set J : ℝ → ℝ := fun t => ∫ x in Ioc 0 1, u (x, t) ^ 2 with hJ
  have u1' := u1; have ui' := ui
  rw [IntegrableOn, restrict_box_eq] at u1' ui'
  have Ji : IntegrableOn J (Ioc 0 Real.pi) := ui'.integral_prod_right
  have J0 : ∀ t, 0 ≤ J t := fun t => integral_nonneg fun _ => sq_nonneg _
  have JA : ∫ t in Ioc 0 Real.pi, J t ≤ A := by
    refine le_trans (le_of_eq ?_) hA
    rw [restrict_box_eq, integral_prod_symm _ ui']
  have hJs : ∀ᵐ t ∂volume.restrict (Ioc 0 Real.pi), sprim u (s, t) ^ 2 ≤ J t := by
    filter_upwards [u1'.prod_left_ae, ui'.prod_left_ae] with t h3 h4
    have hsub : Ioc 0 s ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hs.2
    replace h3 : IntegrableOn (fun x => u (x, t)) (Ioc 0 1) := h3
    replace h4 : IntegrableOn (fun x => u (x, t) ^ 2) (Ioc 0 1) := h4
    have c1 := sq_integral_le hs.1 (h3.mono_set hsub) (h4.mono_set hsub)
    have c2 : ∫ x in Ioc 0 s, u (x, t) ^ 2 ≤ J t := setIntegral_mono_set h4 (.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
    have c0 : 0 ≤ ∫ x in Ioc 0 s, u (x, t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    change (∫ x in Ioc 0 s, u (x, t)) ^ 2 ≤ _
    nlinarith [hs.2]
  have hsub : Ioo (Real.pi - 1) Real.pi ⊆ Ioc 0 Real.pi := fun t ht => ⟨by linarith [ht.1], ht.2.le⟩
  have hsub' : Ioo (Real.pi - 1) Real.pi ⊆ Ioo 0 Real.pi := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hfs : Continuous fun t => ft F (s, t) ^ 2 := by fun_prop
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
    (hfs.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (.of_forall fun _ => sq_nonneg _)]
  have Jm : AEMeasurable (fun t => ENNReal.ofReal (2 * J t)) (volume.restrict (Ioo (Real.pi - 1) Real.pi)) :=
    ((Ji.mono_set hsub).aestronglyMeasurable.aemeasurable.const_mul 2).ennreal_ofReal
  calc _ ≤ ∫⁻ t in Ioo (Real.pi - 1) Real.pi, (ENNReal.ofReal (2 * J t) + ENNReal.ofReal 2 * ENNReal.ofReal (dop h u (s, t) ^ 2)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono (Measure.restrict_mono hsub le_rfl) hJs] with t ht h1
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by linarith [J0 t]) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [key t ht]
        nlinarith [sq_nonneg (sprim u (s, t) + dop h u (s, t))]
    _ = (∫⁻ t in Ioo (Real.pi - 1) Real.pi, ENNReal.ofReal (2 * J t)) + ENNReal.ofReal 2 * ∫⁻ t in Ioo (Real.pi - 1) Real.pi, ENNReal.ofReal (dop h u (s, t) ^ 2) := by
        rw [lintegral_add_left' Jm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * A) + ENNReal.ofReal 2 * (ENNReal.ofReal C * ENNReal.ofReal A) := by
        refine add_le_add ?_ (mul_le_mul' le_rfl ?_)
        · refine (lintegral_mono_set hsub).trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (Ji.const_mul 2) (.of_forall fun t => by have := J0 t; positivity), integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · refine (lintegral_mono_set hsub').trans ((hC u um s ⟨hs0, hs.2⟩).trans ?_)
          gcongr
          rw [← ofReal_integral_eq_lintegral_ofReal ui (.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hA
    _ = _ := by
        rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end FreeEnd.LeftEnd
