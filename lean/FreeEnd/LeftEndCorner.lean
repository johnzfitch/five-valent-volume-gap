/-
The left end, part 1: the corner with two zero traces, uniformly. Let `F = I h` be the double primitive of a continuous function on `(0, 1]²`
with `|F| ≤ M` and let `h - κ W₀ F` have the `L²` norm `N`. Then `|F| ≤ C (N + M) (s t)^{3/8}`, and the slices of `∫₀ˢ h` in `t` have the
`L²` norm at most `C (N + M)`. This is the a priori estimate of `HalfStrip/CornerDense.lean`: outside the box the double primitive of the
truncated function has values that `F` takes on the box.
-/
import HalfStrip.CornerCut

namespace FreeEnd.LeftEnd

open MeasureTheory Set HalfStrip.Corner
open scoped ENNReal

/-- The Cauchy-Schwarz inequality on an interval. -/
theorem sq_integral_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (h1 : IntegrableOn g (Ioc a b)) (h2 : IntegrableOn (fun x => g x ^ 2) (Ioc a b)) :
    (∫ x in Ioc a b, g x) ^ 2 ≤ (b - a) * ∫ x in Ioc a b, g x ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  set J := ∫ x in Ioc a b, g x with hJ
  have hd : 0 < b - a := sub_pos.2 hab'
  have c3 : 0 ≤ ∫ x in Ioc a b, (g x - J / (b - a)) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have c4 : ∫ x in Ioc a b, (g x - J / (b - a)) ^ 2 = (∫ x in Ioc a b, g x ^ 2) - J ^ 2 / (b - a) := by
    have e : ∀ x, (g x - J / (b - a)) ^ 2 = g x ^ 2 - 2 * (J / (b - a)) * g x + (J / (b - a)) ^ 2 := fun x => by ring
    simp_rw [e]
    have i1 := h1.const_mul (2 * (J / (b - a)))
    have i2 : IntegrableOn (fun x => g x ^ 2 - 2 * (J / (b - a)) * g x) (Ioc a b) := h2.sub i1
    rw [integral_add i2 (integrable_const _), integral_sub h2 i1, integral_const_mul, ← hJ]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
    field_simp; ring
  rw [c4, sub_nonneg, div_le_iff₀ hd] at c3
  linarith

theorem dprim_indicator (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : dprim ((box 1 1).indicator h) p = dprim h (min p.1 1, min p.2 1) := by
  rw [dprim, setIntegral_indicator (measurableSet_box _ _), dprim]
  congr 2
  ext q; simp only [box, mem_inter_iff, mem_prod, mem_Ioc, le_min_iff]; tauto

/-- The function decays at the corner. -/
theorem corner_point (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ h : ℝ × ℝ → ℝ, Continuous h → ∀ M N : ℝ, 0 ≤ M → 0 ≤ N → (∀ p ∈ box 1 1, |dprim h p| ≤ M) →
    IntegrableOn (fun p => (h p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * dprim h p)) ^ 2) (box 1 1) →
    ∫ p in box 1 1, (h p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * dprim h p)) ^ 2 ≤ N ^ 2 →
    ∀ p ∈ box 1 1, |dprim h p| ≤ C * (N + M) * (p.1 * p.2) ^ (3 / 8 : ℝ) := by
  set κ : ℝ := 4 * (m : ℝ) ^ 2 - 1 with hκ
  set L : ℝ≥0∞ := ∫⁻ p in quad, ENNReal.ofReal (((1 + p.1) * (1 + p.2)) ^ (-(3 / 2) : ℝ)) with hL
  have hL' : L < ⊤ := lintegral_tail_lt_top
  set A := aC m (3 / 8) (3 / 8) with hA
  have hA0 : 0 ≤ A := by rw [hA, aC]; positivity
  set D := 2 * A * (1 + κ ^ 2 * (2 / 1) ^ 4 * L.toReal) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨4 / 3 * √D, by positivity, fun h hh M N hM hN hb hgi hg => ?_⟩
  set B := box 1 1 with hB
  have hBm : MeasurableSet B := measurableSet_box _ _
  have hBq : B ⊆ quad := box_subset_quad _ _
  have hp1 : ∀ p ∈ B, p.1 * p.2 ≤ 1 := fun p hp => by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hBK : B ⊆ Icc 0 1 ×ˢ Icc 0 1 := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hKc : IsCompact (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn h B := (hh.continuousOn.integrableOn_compact hKc).mono_set hBK
  have hi2 : IntegrableOn (fun p => h p ^ 2) B := ((hh.pow 2).continuousOn.integrableOn_compact hKc).mono_set hBK
  set k := B.indicator h with hk
  have mk : AEStronglyMeasurable k (volume.restrict quad) := (hh.measurable.indicator hBm).aestronglyMeasurable
  have hkM : ∀ p ∈ quad, |dprim k p| ≤ M := fun p hp => by
    rw [hk, dprim_indicator]
    exact hb _ ⟨⟨lt_min hp.1 one_pos, min_le_right _ _⟩, lt_min hp.2 one_pos, min_le_right _ _⟩
  have hkF : ∀ p ∈ B, dprim k p = dprim h p := fun p hp => by
    rw [hk, dprim_indicator, min_eq_left hp.1.2, min_eq_left hp.2.2]
  -- the weight
  have hden : ∀ p ∈ quad, den (wt 1 (3 / 8) (3 / 8)) p = 1 / 2 * (p.1 * p.2) ^ (1 / 4 : ℝ) := fun p hp => by
    have h12 : 0 < p.1 * p.2 := mul_pos hp.1 hp.2
    have e : (p.1 * p.2) ^ (1 / 4 : ℝ) = p.1 * p.2 / (p.1 * p.2) ^ (2 * (3 / 8) : ℝ) := by
      rw [← Real.rpow_one_sub' h12.le (by norm_num)]; norm_num
    rw [den, wt, e]
    have : 0 < (p.1 * p.2) ^ (2 * (3 / 8) : ℝ) := by positivity
    field_simp; norm_num
  have hleft : ∫⁻ p in quad, ENNReal.ofReal (den (wt 1 (3 / 8) (3 / 8)) p * k p ^ 2) < ⊤ := by
    refine lt_of_le_of_lt ?_ hi2.lintegral_lt_top
    rw [← lintegral_indicator hBm]
    refine (setLIntegral_mono' measurableSet_quad fun p hp => ?_).trans (setLIntegral_le_lintegral _ _)
    by_cases h1 : p ∈ B
    · rw [indicator_of_mem h1, hden p hp, hk, indicator_of_mem h1]
      have h12 : 0 < p.1 * p.2 := mul_pos hp.1 hp.2
      have := Real.rpow_le_one h12.le (hp1 p h1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) (by linarith))
    · rw [indicator_of_notMem h1, hk, indicator_of_notMem h1]; simp
  have key := apriori m one_pos (by norm_num) (le_refl (3 / 8 : ℝ)) (by norm_num) mk hleft
  have hright : ∫⁻ p in quad, ENNReal.ofReal (den (wt 1 (3 / 8) (3 / 8)) p * (k p - κ * (cw p * dprim k p)) ^ 2) ≤
      ENNReal.ofReal (N ^ 2) + ENNReal.ofReal (κ ^ 2 * M ^ 2 * (2 / 1) ^ 4) * L := by
    rw [← lintegral_inter_add_sdiff _ quad hBm, inter_eq_self_of_subset_right hBq]
    refine add_le_add ?_ ?_
    · refine le_trans ?_ (ENNReal.ofReal_le_ofReal hg)
      rw [ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun p => sq_nonneg _)]
      refine setLIntegral_mono' hBm fun p hp => ENNReal.ofReal_le_ofReal ?_
      have h12 : 0 < p.1 * p.2 := mul_pos (hBq hp).1 (hBq hp).2
      have := Real.rpow_le_one h12.le (hp1 p hp) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [hden p (hBq hp), hkF p hp, hk, indicator_of_mem hp]
      exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' (measurableSet_quad.diff hBm) fun p hp => ?_).trans (lintegral_mono_set sdiff_subset)
      have h12 : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.1.2
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hk, indicator_of_notMem hp.2, zero_sub, neg_sq, mul_pow, mul_pow, ← hk, hden p hp.1]
      have h4 := tail_point one_pos le_rfl (e := 1 / 4) (by norm_num) (by norm_num) hp.1 hp.2
      have h5 : dprim k p ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hkM p hp.1) 2
      have h6 : 0 ≤ (p.1 * p.2) ^ (1 / 4 : ℝ) := by positivity
      calc _ ≤ (p.1 * p.2) ^ (1 / 4 : ℝ) * (κ ^ 2 * (cw p ^ 2 * M ^ 2)) := by gcongr; linarith
        _ = κ ^ 2 * M ^ 2 * ((p.1 * p.2) ^ (1 / 4 : ℝ) * cw p ^ 2) := by ring
        _ ≤ κ ^ 2 * M ^ 2 * ((2 / 1) ^ 4 * ((1 + p.1) * (1 + p.2)) ^ (-(3 / 2) : ℝ)) := by gcongr
        _ = _ := by ring
  have hfin : ∫⁻ p in B, ENNReal.ofReal ((p.1 * p.2) ^ (1 / 4 : ℝ) * h p ^ 2) ≤ ENNReal.ofReal (D * (N + M) ^ 2) := by
    calc _ = 2 * ∫⁻ p in B, ENNReal.ofReal (den (wt 1 (3 / 8) (3 / 8)) p * k p ^ 2) := by
          rw [← lintegral_const_mul' _ _ (by simp)]
          refine setLIntegral_congr_fun hBm fun p hp => ?_
          rw [hden p (hBq hp), hk, indicator_of_mem hp, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ ≤ 2 * (ENNReal.ofReal A * (ENNReal.ofReal (N ^ 2) + ENNReal.ofReal (κ ^ 2 * M ^ 2 * (2 / 1) ^ 4) * L)) := by
          gcongr
          exact (lintegral_mono_set hBq).trans (key.trans (by gcongr))
      _ = ENNReal.ofReal (2 * (A * (N ^ 2 + κ ^ 2 * M ^ 2 * (2 / 1) ^ 4 * L.toReal))) := by
          have hQ : 0 ≤ κ ^ 2 * M ^ 2 * (2 / 1) ^ 4 := by positivity
          generalize κ ^ 2 * M ^ 2 * (2 / 1) ^ 4 = Q at hQ
          rw [ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := A) hA0, ENNReal.ofReal_add (sq_nonneg _) (by positivity),
            ENNReal.ofReal_mul (p := Q) hQ, ENNReal.ofReal_toReal hL'.ne, ENNReal.ofReal_ofNat]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : N ^ 2 ≤ (N + M) ^ 2 := by nlinarith
          have h2 : M ^ 2 ≤ (N + M) ^ 2 := by nlinarith
          have h3 : 0 ≤ L.toReal := ENNReal.toReal_nonneg
          calc _ ≤ 2 * (A * ((N + M) ^ 2 + κ ^ 2 * (N + M) ^ 2 * (2 / 1) ^ 4 * L.toReal)) := by gcongr
            _ = _ := by rw [hD]; ring
  intro p hp
  refine (dprim_bound (by positivity) hi hfin hp).trans_eq ?_
  rw [Real.sqrt_mul hD0, Real.sqrt_sq (by positivity)]; ring

/-- The slices of the primitive in `s`. -/
theorem corner_slice (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ h : ℝ × ℝ → ℝ, Continuous h → ∀ M N : ℝ, 0 ≤ M → 0 ≤ N → (∀ p ∈ box 1 1, |dprim h p| ≤ M) →
    IntegrableOn (fun p => (h p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * dprim h p)) ^ 2) (box 1 1) →
    ∫ p in box 1 1, (h p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * dprim h p)) ^ 2 ≤ N ^ 2 →
    ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1, (∫ a in (0 : ℝ)..s, h (a, t)) ^ 2 ≤ C * (N + M) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := corner_point m
  set κ : ℝ := 4 * (m : ℝ) ^ 2 - 1 with hκ
  refine ⟨2 + 2 * (8 * (|κ| * C)) ^ 2 * 4, by positivity, fun h hh M N hM hN hb hgi hg s hs => ?_⟩
  have hP := hC h hh M N hM hN hb hgi hg
  set g : ℝ × ℝ → ℝ := fun p => h p - κ * (cw p * dprim h p) with hgd
  have hNM : 0 ≤ N + M := by positivity
  have mg : AEStronglyMeasurable g (volume.restrict (box 1 1)) := by
    have : IntegrableOn h (box 1 1) := (hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact hh.aestronglyMeasurable.sub ((measurable_cw.aestronglyMeasurable.mul (aestronglyMeasurable_dprim this)).const_mul _)
  have gL : MemLp g 2 (volume.restrict (box 1 1)) := (memLp_two_iff_integrable_sq mg).2 hgi
  have gi : IntegrableOn g (box 1 1) := gL.integrable one_le_two
  -- the slices of `g`
  have s1 : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), IntegrableOn (fun x => g (x, t)) (Ioc 0 1) := slice_integrable gi
  have s2 : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), IntegrableOn (fun x => g (x, t) ^ 2) (Ioc 0 1) := slice_integrable (h := fun p => g p ^ 2) hgi
  have e1 : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), (∫ a in (0 : ℝ)..s, h (a, t)) ^ 2 ≤
      2 * (∫ x in Ioc 0 1, g (x, t) ^ 2) + 2 * (8 * (|κ| * C) * (N + M)) ^ 2 * t ^ (-(3 / 4) : ℝ) := by
    filter_upwards [s1, s2, ae_restrict_mem measurableSet_Ioc] with t h1 h2 ht
    have ht0 : 0 < t := ht.1
    have hsub : Ioc 0 s ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hs.2
    have i1 : IntegrableOn (fun x => g (x, t)) (Ioc 0 s) := h1.mono_set hsub
    have i0 : IntegrableOn (fun x => h (x, t)) (Ioc 0 s) :=
      (Continuous.integrableOn_Icc (by fun_prop : Continuous fun x => h (x, t))).mono_set Ioc_subset_Icc_self
    have i2 : IntegrableOn (fun x => κ * (cw (x, t) * dprim h (x, t))) (Ioc 0 s) :=
      (i0.sub i1).congr (.of_forall fun x => by simp only [Pi.sub_apply, hgd]; ring)
    have e2 : ∫ a in (0 : ℝ)..s, h (a, t) = (∫ x in Ioc 0 s, g (x, t)) + ∫ x in Ioc 0 s, κ * (cw (x, t) * dprim h (x, t)) := by
      rw [← integral_add i1 i2, intervalIntegral.integral_of_le hs.1]
      exact integral_congr_ae (.of_forall fun x => by simp only [hgd]; ring)
    have b1 : (∫ x in Ioc 0 s, g (x, t)) ^ 2 ≤ ∫ x in Ioc 0 1, g (x, t) ^ 2 := by
      have c1 := sq_integral_le hs.1 i1 (h2.mono_set hsub)
      have c2 : ∫ x in Ioc 0 s, g (x, t) ^ 2 ≤ ∫ x in Ioc 0 1, g (x, t) ^ 2 :=
        setIntegral_mono_set h2 (.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
      have c0 : 0 ≤ ∫ x in Ioc 0 s, g (x, t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      nlinarith [hs.2]
    have b2 : |∫ x in Ioc 0 s, κ * (cw (x, t) * dprim h (x, t))| ≤ 8 * (|κ| * C) * (N + M) * t ^ (-(3 / 8) : ℝ) := by
      have i3 : IntegrableOn (fun x : ℝ => x ^ (-(7 / 8) : ℝ)) (Ioc 0 s) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      have c1 : ‖∫ x in Ioc 0 s, κ * (cw (x, t) * dprim h (x, t))‖ ≤ ∫ x in Ioc 0 s, |κ| * (C * (N + M)) * t ^ (-(3 / 8) : ℝ) * x ^ (-(7 / 8) : ℝ) := by
        refine norm_integral_le_of_norm_le (i3.const_mul _) ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_)
        have hp : ((x, t) : ℝ × ℝ) ∈ box 1 1 := ⟨hsub hx, ht⟩
        have := (cw_mul_bound (C := C * (N + M)) (by positivity) (box_subset_quad _ _ hp) (hP _ hp)).1
        rw [Real.norm_eq_abs, abs_mul]
        calc _ ≤ |κ| * (C * (N + M) * (x ^ (-(7 / 8) : ℝ) * t ^ (-(3 / 8) : ℝ))) := by gcongr
          _ = _ := by ring
      have c2 : ∫ x in Ioc 0 s, x ^ (-(7 / 8) : ℝ) = (s ^ (-(7 / 8) + 1 : ℝ) - 0) / (-(7 / 8) + 1) := by
        rw [← intervalIntegral.integral_of_le hs.1, integral_rpow (.inl (by norm_num)), Real.zero_rpow (by norm_num)]
      rw [Real.norm_eq_abs, integral_const_mul (|κ| * (C * (N + M)) * t ^ (-(3 / 8) : ℝ)), c2] at c1
      refine c1.trans ?_
      have h4 : s ^ (-(7 / 8) + 1 : ℝ) ≤ 1 := Real.rpow_le_one hs.1 hs.2 (by norm_num)
      have h5 : 0 ≤ |κ| * (C * (N + M)) * t ^ (-(3 / 8) : ℝ) := by positivity
      calc _ = |κ| * (C * (N + M)) * t ^ (-(3 / 8) : ℝ) * (8 * s ^ (-(7 / 8) + 1 : ℝ)) := by
            rw [show (-(7 / 8) + 1 : ℝ) = 1 / 8 by norm_num]; ring
        _ ≤ |κ| * (C * (N + M)) * t ^ (-(3 / 8) : ℝ) * (8 * 1) := by gcongr
        _ = _ := by ring
    have b3 : (∫ x in Ioc 0 s, κ * (cw (x, t) * dprim h (x, t))) ^ 2 ≤ (8 * (|κ| * C) * (N + M)) ^ 2 * t ^ (-(3 / 4) : ℝ) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) b2 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (t ^ (-(3 / 8) : ℝ)), ← Real.rpow_mul ht0.le]; norm_num
    rw [e2]
    nlinarith [sq_nonneg ((∫ x in Ioc 0 s, g (x, t)) - ∫ x in Ioc 0 s, κ * (cw (x, t) * dprim h (x, t)))]
  have j1 : IntegrableOn (fun t => ∫ x in Ioc 0 1, g (x, t) ^ 2) (Ioc (0 : ℝ) 1) := by
    have := hgi; rw [IntegrableOn, restrict_box_eq] at this; exact this.integral_prod_right
  have j2 : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 4) : ℝ)) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have j2' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 j2
  have j3 : ∫ t in Ioc (0 : ℝ) 1, (∫ x in Ioc 0 1, g (x, t) ^ 2) = ∫ p in box 1 1, g p ^ 2 := by
    have := hgi; rw [IntegrableOn, restrict_box_eq] at this
    rw [restrict_box_eq, integral_prod_symm _ this]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have j4 := integral_mono_of_nonneg (.of_forall fun t => sq_nonneg _) ((j1.const_mul 2).add (j2'.const_mul (2 * (8 * (|κ| * C) * (N + M)) ^ 2))) e1
  refine j4.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (j1.const_mul 2) (j2'.const_mul _), integral_const_mul, integral_const_mul, j3, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (.inl (by norm_num)), Real.zero_rpow (by norm_num), Real.one_rpow]
  have h1 : N ^ 2 ≤ (N + M) ^ 2 := by nlinarith
  norm_num
  nlinarith [hg]

end FreeEnd.LeftEnd
