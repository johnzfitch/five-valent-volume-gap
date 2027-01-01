/-
The corner bound of Lemma 3.1 of `strip.tex`: with `W₀ = s t / (s² + t²)²` the operator `h ↦ W₀ I h` has norm at most `1/√3` on `L²` of
each box. The weight is `1/r`: its double primitive is at most `2 r`, and `W₀² 2 r ≤ s t / r⁵`, which is a third of the mixed derivative
of `1/r`.
-/
import HalfStrip.LocalSchur

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The model of half of the potential at the corner. -/
noncomputable def cw (p : ℝ × ℝ) : ℝ := p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2

theorem cw_nonneg {p : ℝ × ℝ} (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2) : 0 ≤ cw p := by unfold cw; positivity

@[fun_prop]
theorem measurable_cw : Measurable cw := by unfold cw; fun_prop

theorem lintegral_Ioi_model {x b a : ℝ} (hx : 0 < x) (hb : 0 ≤ b) (ha : 0 < a) :
    ∫⁻ u in Ioi x, ENNReal.ofReal (u * (u ^ 2 + b) ^ (-a - 1)) = ENNReal.ofReal ((x ^ 2 + b) ^ (-a) / (2 * a)) := by
  have hd : ∀ u ∈ Ici x, HasDerivAt (fun u : ℝ => -((u ^ 2 + b) ^ (-a) / (2 * a))) (u * (u ^ 2 + b) ^ (-a - 1)) u := fun u hu => by
    have hu0 : 0 < u := hx.trans_le hu
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 + b) (2 * u) u := by simpa using (hasDerivAt_pow 2 u).add_const b
    have h2 := ((h1.rpow_const (p := -a) (.inl (by positivity))).div_const (2 * a)).neg
    convert h2 using 1
    field_simp
  have h0 : ∀ u ∈ Ioi x, 0 ≤ u * (u ^ 2 + b) ^ (-a - 1) := fun u hu => by
    have hu0 : 0 < u := hx.trans hu
    positivity
  have ht : Tendsto (fun u : ℝ => -((u ^ 2 + b) ^ (-a) / (2 * a))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ 2 + b) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
    simpa using (((tendsto_rpow_neg_atTop ha).comp h1).div_const (2 * a)).neg
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hd h0 ht) ((ae_restrict_mem measurableSet_Ioi).mono h0),
    integral_Ioi_of_hasDerivAt_of_nonneg' hd h0 ht]
  simp

theorem lintegral_Ioc_inv_sqrt {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ x in Ioc 0 s, ENNReal.ofReal (x ^ (-(1 / 2) : ℝ)) = ENNReal.ofReal (2 * s ^ (1 / 2 : ℝ)) := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 s := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).1 h1)
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => Real.rpow_nonneg hx.1.le _), ← intervalIntegral.integral_of_le hs,
    integral_rpow (.inl (by norm_num))]
  congr 1
  norm_num
  ring

/-- The double primitive of `1/r` is at most `2 r`. -/
theorem lintegral_box_inv {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2) :
    ∫⁻ q in box p.1 p.2, ENNReal.ofReal ((q.1 ^ 2 + q.2 ^ 2) ^ (-(1 / 2) : ℝ)) ≤
      ENNReal.ofReal (2 * (p.1 ^ 2 + p.2 ^ 2) ^ (1 / 2 : ℝ)) := by
  have hle : ∀ q ∈ box p.1 p.2, ENNReal.ofReal ((q.1 ^ 2 + q.2 ^ 2) ^ (-(1 / 2) : ℝ)) ≤
      ENNReal.ofReal (2 ^ (-(1 / 2) : ℝ)) * (ENNReal.ofReal (q.1 ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (q.2 ^ (-(1 / 2) : ℝ))) := by
    intro q hq
    have hx : 0 < q.1 := hq.1.1
    have hy : 0 < q.2 := hq.2.1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hx.le hy.le,
      ← Real.mul_rpow (by norm_num) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num))
    nlinarith [sq_nonneg (q.1 - q.2)]
  calc _ ≤ ∫⁻ q in box p.1 p.2, ENNReal.ofReal (2 ^ (-(1 / 2) : ℝ)) *
        (ENNReal.ofReal (q.1 ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (q.2 ^ (-(1 / 2) : ℝ))) :=
        setLIntegral_mono' (measurableSet_box _ _) hle
    _ = ENNReal.ofReal (2 ^ (-(1 / 2) : ℝ)) * (ENNReal.ofReal (2 * p.1 ^ (1 / 2 : ℝ)) * ENNReal.ofReal (2 * p.2 ^ (1 / 2 : ℝ))) := by
        rw [lintegral_const_mul _ (by fun_prop), box, Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod_mul (f := fun x => ENNReal.ofReal (x ^ (-(1 / 2) : ℝ)))
            (g := fun x => ENNReal.ofReal (x ^ (-(1 / 2) : ℝ))) (by fun_prop) (by fun_prop), lintegral_Ioc_inv_sqrt h1.le, lintegral_Ioc_inv_sqrt h2.le]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (2 : ℝ) ^ (-(1 / 2) : ℝ) * (2 * p.1 ^ (1 / 2 : ℝ) * (2 * p.2 ^ (1 / 2 : ℝ))) = 2 * (2 * (p.1 * p.2)) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow h1.le h2.le]
          have : (2 : ℝ) ^ (-(1 / 2) : ℝ) * 2 = 2 ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add_one (by norm_num)]; norm_num
          linear_combination 2 * p.1 ^ (1 / 2 : ℝ) * p.2 ^ (1 / 2 : ℝ) * this
        rw [e]
        gcongr
        nlinarith [sq_nonneg (p.1 - p.2)]

/-- The integral of `s t / r⁵` over the future of a point. -/
theorem lintegral_future {q : ℝ × ℝ} (h1 : 0 < q.1) (h2 : 0 < q.2) :
    ∫⁻ p in Ioi q.1 ×ˢ Ioi q.2, ENNReal.ofReal (p.1 * p.2 * (p.1 ^ 2 + p.2 ^ 2) ^ (-(5 / 2) : ℝ)) =
      ENNReal.ofReal (1 / 3) * ENNReal.ofReal ((q.1 ^ 2 + q.2 ^ 2) ^ (-(1 / 2) : ℝ)) := by
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ (by fun_prop)]
  have e1 : ∀ t ∈ Ioi q.2, ∫⁻ s in Ioi q.1, ENNReal.ofReal (s * t * (s ^ 2 + t ^ 2) ^ (-(5 / 2) : ℝ)) =
      ENNReal.ofReal (1 / 3) * ENNReal.ofReal (t * (t ^ 2 + q.1 ^ 2) ^ (-(1 / 2) - 1 : ℝ)) := fun t ht => by
    have ht0 : 0 < t := h2.trans ht
    have := lintegral_Ioi_model (a := 3 / 2) h1 (sq_nonneg t) (by norm_num)
    have e : ∀ s : ℝ, ENNReal.ofReal (s * t * (s ^ 2 + t ^ 2) ^ (-(5 / 2) : ℝ)) =
        ENNReal.ofReal t * ENNReal.ofReal (s * (s ^ 2 + t ^ 2) ^ (-(3 / 2) - 1 : ℝ)) := fun s => by
      rw [← ENNReal.ofReal_mul ht0.le]; norm_num; ring_nf
    simp_rw [e]
    rw [lintegral_const_mul _ (by fun_prop), this, ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num
    ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ioi e1, lintegral_const_mul _ (by fun_prop),
    lintegral_Ioi_model (a := 1 / 2) h2 (sq_nonneg _) (by norm_num)]
  norm_num
  rw [add_comm]

/-- **The corner bound**: `‖W₀ I h‖² ≤ ‖h‖² / 3` on each box. -/
theorem lintegral_cw_dprim_le {S T : ℝ} {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict (box S T))) :
    ∫⁻ p in box S T, ENNReal.ofReal ((cw p * dprim h p) ^ 2) ≤ ENNReal.ofReal (1 / 3) * ∫⁻ q in box S T, ENNReal.ofReal (h q ^ 2) := by
  have key := schur_past (S := S) (T := T) (A := fun p => ENNReal.ofReal (cw p ^ 2))
    (w := fun q => ENNReal.ofReal ((q.1 ^ 2 + q.2 ^ 2) ^ (-(1 / 2) : ℝ)))
    (W := fun p => ENNReal.ofReal (2 * (p.1 ^ 2 + p.2 ^ 2) ^ (1 / 2 : ℝ))) (C := ENNReal.ofReal (1 / 3))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun q hq => ⟨?_, ENNReal.ofReal_ne_top⟩) (fun p hp => lintegral_box_inv hp.1.1 hp.2.1)
    (fun q hq => ?_) (f := fun q => ENNReal.ofReal |h q|) (by fun_prop)
  · refine (lintegral_mono fun p => ?_).trans (key.trans_eq ?_)
    · rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ← sq_abs (dprim h p), ENNReal.ofReal_pow (abs_nonneg _)]
      gcongr
      exact ofReal_abs_dprim_le h p
    · simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  · have := hq.1.1; have := hq.2.1
    simpa using by positivity
  · have hx := hq.1.1; have hy := hq.2.1
    rw [← lintegral_future hx hy, ← lintegral_indicator (measurableSet_box _ _), ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_fst_ne q.1, ae_snd_ne q.2] with p h1 h2
    by_cases hp : p ∈ box S T ∧ q ∈ box p.1 p.2
    · rw [indicator_of_mem hp.1, indicator_of_mem (show p ∈ {p : ℝ × ℝ | q ∈ box p.1 p.2} from hp.2),
        indicator_of_mem (show p ∈ Ioi q.1 ×ˢ Ioi q.2 from ⟨lt_of_le_of_ne hp.2.1.2 h1.symm, lt_of_le_of_ne hp.2.2.2 h2.symm⟩), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hs : 0 < p.1 := hp.1.1.1
      have ht : 0 < p.2 := hp.1.2.1
      set R := p.1 ^ 2 + p.2 ^ 2 with hR
      have hR0 : 0 < R := by positivity
      have e1 : (1 / (R ^ 2)) ^ 2 * R ^ (1 / 2 : ℝ) = R ^ (-(5 / 2) : ℝ) * (1 / R) := by
        have a1 : (1 / (R ^ 2)) ^ 2 = R ^ (-4 : ℝ) := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR0.le, Real.rpow_natCast]; field_simp
        have a2 : 1 / R = R ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
        rw [a1, a2, ← Real.rpow_add hR0, ← Real.rpow_add hR0]; norm_num
      have e2 : 2 * (p.1 * p.2) * (1 / R) ≤ 1 := by
        rw [mul_one_div, div_le_one hR0]; nlinarith [sq_nonneg (p.1 - p.2)]
      calc cw p ^ 2 * (2 * R ^ (1 / 2 : ℝ)) = 2 * (p.1 * p.2) ^ 2 * ((1 / (R ^ 2)) ^ 2 * R ^ (1 / 2 : ℝ)) := by
            rw [cw]; ring
        _ = p.1 * p.2 * R ^ (-(5 / 2) : ℝ) * (2 * (p.1 * p.2) * (1 / R)) := by rw [e1]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) e2
    · by_cases h3 : p ∈ box S T
      · rw [indicator_of_mem h3, indicator_of_notMem (show p ∉ {p : ℝ × ℝ | q ∈ box p.1 p.2} from fun h => hp ⟨h3, h⟩)]
        exact zero_le
      · rw [indicator_of_notMem h3]; exact zero_le

end HalfStrip.Corner
