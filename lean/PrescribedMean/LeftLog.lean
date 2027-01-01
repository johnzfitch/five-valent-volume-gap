/-
The left end, part 48: the lower bound of the cost on short intervals for `n > 0`.
-/
import PrescribedMean.LeftCut

namespace PrescribedMean.LeftLog

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner LeftDom LeftSmooth LeftHomog LeftCut LeftSol LeftSeq LeftCost LeftTrialZero
open scoped ENNReal ContDiff

variable {η : ℝ → ℝ} {D : ℝ} {j : ℕ}

theorem log_int {ε : ℝ} (hε : 0 < ε) : IntegrableOn (fun p : ℝ × ℝ => 4 / (p.2 ^ 2 + (p.1 + ε) ^ 2)) (box 1 1) ∧
    ∫ p in box 1 1, 4 / (p.2 ^ 2 + (p.1 + ε) ^ 2) ≤ 8 * (Real.log (1 + ε) - Real.log ε) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => 4 / (p.2 ^ 2 + (p.1 + ε) ^ 2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => by
      have : 0 < p.1 + ε := by linarith [hp.1.1]
      positivity
  have hi : IntegrableOn (fun p : ℝ × ℝ => 4 / (p.2 ^ 2 + (p.1 + ε) ^ 2)) (box 1 1) :=
    (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨hi, ?_⟩
  have inner : ∀ a : ℝ, 0 < a → ∫ t in Ioc (0 : ℝ) 1, 4 / (t ^ 2 + a ^ 2) ≤ 8 * a⁻¹ := fun a ha => by
    have hd : ∀ t, HasDerivAt (fun t : ℝ => 4 * a⁻¹ * Real.arctan (t / a)) (4 / (t ^ 2 + a ^ 2)) t := fun t => by
      refine ((((hasDerivAt_id t).div_const a).arctan).const_mul (4 * a⁻¹)).congr_deriv ?_
      have : t ^ 2 + a ^ 2 ≠ 0 := by positivity
      have : 1 + (t / a) ^ 2 ≠ 0 := by positivity
      simp only [id]
      field_simp
      ring
    have hc : Continuous fun t : ℝ => 4 / (t ^ 2 + a ^ 2) := Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _), zero_div, Real.arctan_zero, mul_zero, sub_zero]
    have h1 : Real.arctan (1 / a) ≤ 2 := (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_le_four])
    calc _ ≤ 4 * a⁻¹ * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have outer : IntegrableOn (fun s : ℝ => 8 * (s + ε)⁻¹) (Ioc 0 1) := by
    have hc : ContinuousOn (fun s : ℝ => 8 * (s + ε)⁻¹) (Icc 0 1) := ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun s hs => by linarith [hs.1])
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [box, Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  have hi2 : IntegrableOn (fun s : ℝ => ∫ t in Ioc (0 : ℝ) 1, 4 / (t ^ 2 + (s + ε) ^ 2)) (Ioc 0 1) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hi; exact hi.integral_prod_left
  refine (setIntegral_mono_on hi2 outer measurableSet_Ioc fun s hs => inner (s + ε) (by linarith [hs.1])).trans (le_of_eq ?_)
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => 8 * Real.log (s + ε)) (8 * (s + ε)⁻¹) s := fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    exact (((hasDerivAt_id s).add_const ε).log (by simp only [id]; linarith [hs.1])).const_mul 8 |>.congr_deriv (by simp)
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 outer), zero_add]
  ring

theorem img_bound (h : Eta η D) (m : ℕ) : ∃ A, 1 ≤ A ∧ ∀ L, 1 ≤ L → ∀ p ∈ box 1 1, img (j + 1) m (Fc η j L) p ^ 2 ≤ A / L ^ 2 * (4 / (p.2 ^ 2 + (p.1 + Real.exp (-(5 / 4) * L)) ^ 2)) := by
  obtain ⟨P, hP, hpot⟩ := Corner.potential_bound (j + 1 : ℕ) m 0 0
  have hD := h.dn
  set A₀ := 2 * ((8 * j + 9) * D) + 16 * P + 1 with hA₀
  have hA0 : 1 ≤ A₀ := by rw [hA₀]; linarith [show 0 ≤ 2 * ((8 * (j : ℝ) + 9) * D) + 16 * P by positivity]
  refine ⟨A₀ ^ 2, by nlinarith, fun L hL p hp => ?_⟩
  have hL0 : 0 < L := by linarith
  set ε := Real.exp (-(5 / 4) * L) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hp1 := hp.1.1
  have hp2 := hp.2.1
  have hp0 : p ≠ 0 := fun h' => by rw [h'] at hp1; exact lt_irrefl _ hp1
  have hr := rr_pos hp0
  rcases lt_or_ge (rr p) ε with h1 | h1
  · have h2 : Fc η j L =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_lt cont_rr continuous_const).mem_nhds h1] with q hq using fc_small h hL0 hq
    rw [img, fm_ev h2, fm_const, h2.eq_of_nhds]
    rw [mul_zero, mul_zero, add_zero, zero_pow two_ne_zero]; positivity
  have b1 := comm (j := j) h hL hp0
  have hr2 : rr p ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    nlinarith [hp.1.2, hp.2.2]
  have b2 : |Fc η j L p| ≤ 8 / (rr p * L) := by
    refine (fc_le h hL0 p).2.trans ?_
    have e1 : Real.exp (-(1 / 4) * L) ≤ 4 / L := by
      rw [show -(1 / 4) * L = -(L / 4) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      linarith [Real.add_one_le_exp (L / 4)]
    refine e1.trans ?_
    rw [div_le_div_iff₀ hL0 (by positivity)]
    nlinarith
  have b3 : |img (j + 1) m (Fc η j L) p| ≤ A₀ / (rr p * L) := by
    have e : img (j + 1) m (Fc η j L) p = 2 * (Fm (Fc η j L) p - (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) * (cw p * Fc η j L p)) +
        2 * ((V (j + 1 : ℕ) m p / 2 + (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) * cw p) * Fc η j L p) := by rw [img]; ring
    have b4 : |(V (j + 1 : ℕ) m p / 2 + (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) * cw p) * Fc η j L p| ≤ P * (8 / (rr p * L)) := by
      rw [abs_mul]; exact mul_le_mul (hpot p hp) b2 (abs_nonneg _) hP
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    have e2 : A₀ / (rr p * L) = 2 * ((8 * j + 9) * D / (rr p * L)) + 2 * (P * (8 / (rr p * L))) + 1 / (rr p * L) := by rw [hA₀]; ring
    have : 0 ≤ 1 / (rr p * L) := by positivity
    rw [e2]; linarith
  have b5 : 1 / rr p ^ 2 ≤ 4 / (p.2 ^ 2 + (p.1 + ε) ^ 2) := by
    have h3 : ε ^ 2 ≤ rr p ^ 2 := pow_le_pow_left₀ hε0.le h1 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 := rr_sq p
    nlinarith [sq_nonneg (p.1 - ε), sq_nonneg p.2]
  rw [← sq_abs]
  calc _ ≤ (A₀ / (rr p * L)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) b3 2
    _ = A₀ ^ 2 / L ^ 2 * (1 / rr p ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left b5 (by positivity)

/-- The mean of the potential part is not small. -/
theorem mean_far (h : Eta η D) (m : ℕ) : ∃ w₀ > 0, ∀ L, 1 ≤ L → Real.exp (-(1 / 4) * L) ≤ w₀ → ∀ s ∈ Ioo (Real.exp (-L)) (2 * Real.exp (-L)),
    1 ≤ |mn (fun p => V (j + 1 : ℕ) m p * Fc η j L p) s| := by
  obtain ⟨P, hP, hpot⟩ := Corner.potential_bound (j + 1 : ℕ) m 0 0
  obtain ⟨x₀, hx₀, hfar⟩ := S0_far j
  set κ : ℝ := 4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1 with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; push_cast; nlinarith [show (0 : ℝ) ≤ j by positivity]
  set w₀ := min (1 / 4) (min (x₀ / 4) (1 / (8 * κ + 2 * P + 1))) with hw₀
  refine ⟨w₀, by positivity, fun L hL hw s hs => ?_⟩
  have hL0 : 0 < L := by linarith
  set w := Real.exp (-(1 / 4) * L) with hwd
  have hw0 : 0 < w := Real.exp_pos _
  have w1 : w ≤ 1 / 4 := hw.trans (min_le_left _ _)
  have w2 : w ≤ x₀ / 4 := hw.trans ((min_le_right _ _).trans (min_le_left _ _))
  have w3 : w * (8 * κ + 2 * P + 1) ≤ 1 := by
    have := hw.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have e4 : Real.exp (-L) = w ^ 4 := by rw [hwd, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-(1 / 2) * L) = w ^ 2 := by rw [hwd, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e4] at hs
  have hs0 : 0 < s := lt_trans (by positivity) hs.1
  have hww : w ^ 2 ≤ w / 4 := by nlinarith
  have hw4 : w ^ 4 ≤ w ^ 2 / 16 := by nlinarith [sq_nonneg w, mul_self_nonneg (w ^ 2)]
  set T := w ^ 2 / 2 with hT
  have hT0 : 0 < T := by positivity
  have hT1 : T ≤ 1 := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith [hs.2]
  set F := Fc η j L with hF
  have hFc := fc_smooth (j := j) h hL0
  have hzz : ∀ p : ℝ × ℝ, 1 ≤ p.1 ∨ 1 ≤ p.2 → F p = 0 := fun p hp => fc_large h hL0 (by
    have : w ≤ 1 := by linarith
    refine this.trans ?_
    rcases hp with h' | h'
    · exact h'.trans ((le_abs_self _).trans (fst_le p))
    · exact h'.trans ((le_abs_self _).trans (snd_le p)))
  obtain ⟨i1, e1⟩ := mean_box ((j + 1 : ℕ) : ℝ) m hFc.continuous hzz hs0
  rw [e1]
  have cc : Continuous fun t : ℝ => cw (s, t) := by
    unfold cw; exact Continuous.div (by fun_prop) (by fun_prop) fun t => (by positivity : 0 < (s ^ 2 + t ^ 2) ^ 2).ne'
  have cF : Continuous fun t : ℝ => F (s, t) := hFc.continuous.comp (by fun_prop)
  have i2 : IntegrableOn (fun t => κ * (cw (s, t) * F (s, t))) (Ioc 0 1) := ((cc.mul cF).const_mul κ).integrableOn_Ioc
  have i3 : IntegrableOn (fun t => (V (j + 1 : ℕ) m (s, t) / 2 + κ * cw (s, t)) * F (s, t)) (Ioc 0 1) := by
    refine ((i1.const_mul (1 / 2)).add i2).congr (.of_forall fun t => ?_)
    simp only [Pi.add_apply]; ring
  have f1 : ∫ t in Ioc (0 : ℝ) 1, V (j + 1 : ℕ) m (s, t) * F (s, t) = 2 * (∫ t in Ioc (0 : ℝ) 1, (V (j + 1 : ℕ) m (s, t) / 2 + κ * cw (s, t)) * F (s, t)) - 2 * ∫ t in Ioc (0 : ℝ) 1, κ * (cw (s, t) * F (s, t)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i3.const_mul 2) (i2.const_mul 2)]
    exact integral_congr_ae (.of_forall fun t => by simp only; ring)
  have f2 : |∫ t in Ioc (0 : ℝ) 1, (V (j + 1 : ℕ) m (s, t) / 2 + κ * cw (s, t)) * F (s, t)| ≤ P * w := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1) (f := fun t => (V (j + 1 : ℕ) m (s, t) / 2 + κ * cw (s, t)) * F (s, t)) (C := P * w) (by simp) fun t ht => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hpot (s, t) ⟨⟨hs0, hs1⟩, ht⟩) (fc_le h hL0 _).2 (abs_nonneg _) hP
    simpa [measureReal_def] using this
  have hrp : ∀ t, 0 < rr (s, t) := fun t => rr_pos fun h' => hs0.ne' (congrArg Prod.fst h')
  have f3 : ∫ t in Ioc (0 : ℝ) 1, κ * (cw (s, t) * F (s, t)) = S0 j (s, T) + ∫ t in Ioc T 1, κ * (cw (s, t) * F (s, t)) := by
    rw [← Ioc_union_Ioc_eq_Ioc hT0.le hT1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (i2.mono_set (Ioc_subset_Ioc_right hT1)) (i2.mono_set (Ioc_subset_Ioc_left hT0.le))]
    congr 1
    have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun x => S0 j (s, x)) (κ * (cw (s, t) * F (s, t))) t := fun t ht => by
      rw [uIcc_of_le hT0.le] at ht
      refine (S0_dt j (hrp t)).congr_deriv ?_
      have g1 : F (s, t) = F0 j (s, t) := by
        rw [hF, Fc, h.one _ ⟨?_, ?_⟩, mul_one]
        · rw [le_div_iff₀ hL0, show -1 * L = Real.log (Real.exp (-L)) by rw [Real.log_exp]; ring, e4]
          exact Real.log_le_log (by positivity) (hs.1.le.trans ((le_abs_self _).trans (fst_le (s, t))))
        · rw [div_le_iff₀ hL0, ← Real.log_exp (-(1 / 2) * L), e2]
          refine Real.log_le_log (hrp t) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
          simp only
          have q1 : s ^ 2 ≤ (2 * (w ^ 2 / 16)) ^ 2 := pow_le_pow_left₀ hs0.le (by linarith [hs.2]) 2
          have q2 : t ^ 2 ≤ (w ^ 2 / 2) ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
          nlinarith [sq_nonneg (w ^ 2)]
      rw [g1]
    rw [← intervalIntegral.integral_of_le hT0.le, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (((cc.mul cF).const_mul κ).intervalIntegrable _ _), S0_axis, sub_zero]
  have f4 : |∫ t in Ioc T 1, κ * (cw (s, t) * F (s, t))| ≤ 4 * κ * w := by
    have hi : IntegrableOn (fun t : ℝ => κ * s * (t ^ 2)⁻¹) (Ioc T 1) := by
      have : ContinuousOn (fun t : ℝ => κ * s * (t ^ 2)⁻¹) (Icc T 1) := ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun t ht => (pow_pos (hT0.trans_le ht.1) 2).ne')
      exact this.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have g1 := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc T 1)) (f := fun t => κ * (cw (s, t) * F (s, t))) (g := fun t : ℝ => κ * s * (t ^ 2)⁻¹) hi ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      have ht0 : 0 < t := hT0.trans ht.1
      have hcw : 0 ≤ cw (s, t) := cw_nonneg (p := (s, t)) hs0.le ht0.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hκ0, abs_of_nonneg hcw, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hκ0
      have hr := hrp t
      have hr1 : t ≤ rr (s, t) := (le_abs_self _).trans (snd_le (s, t))
      have g2 : cw (s, t) = s * t / rr (s, t) ^ 4 := by rw [cw, show rr (s, t) ^ 4 = (rr (s, t) ^ 2) ^ 2 by ring, rr_sq]
      calc _ ≤ s * t / rr (s, t) ^ 4 * rr (s, t) := by rw [← g2]; exact mul_le_mul_of_nonneg_left (fc_le h hL0 _).1 hcw
        _ = s * t / rr (s, t) ^ 3 := by field_simp
        _ ≤ s * t / t ^ 3 := by gcongr
        _ = _ := by field_simp)
    refine g1.trans ?_
    have hd : ∀ t ∈ uIcc T 1, HasDerivAt (fun x : ℝ => -(κ * s) * x⁻¹) (κ * s * (t ^ 2)⁻¹) t := fun t ht => by
      rw [uIcc_of_le hT1] at ht
      exact ((hasDerivAt_inv (hT0.trans_le ht.1).ne').const_mul (-(κ * s))).congr_deriv (by ring)
    rw [← intervalIntegral.integral_of_le hT1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT1).2 hi)]
    have g3 : s * T⁻¹ ≤ 4 * w := by
      rw [← div_eq_mul_inv, div_le_iff₀ hT0, hT]
      have : w ^ 4 ≤ w * w ^ 2 := by nlinarith [sq_nonneg w, mul_pos hw0 (sq_pos_of_pos hw0)]
      linarith [hs.2]
    have g4 := mul_le_mul_of_nonneg_left g3 hκ0
    have g5 : 0 ≤ κ * s := by positivity
    rw [inv_one]; linarith
  have f5 : 1 ≤ |S0 j (s, T)| := hfar s T hs0 hT0 (by
    rw [hT]; nlinarith [hs.2, mul_le_mul_of_nonneg_right w2 (sq_nonneg w), sq_nonneg w])
  rw [f1, f3]
  set a := ∫ t in Ioc (0 : ℝ) 1, (V (j + 1 : ℕ) m (s, t) / 2 + κ * cw (s, t)) * F (s, t)
  set b := ∫ t in Ioc T 1, κ * (cw (s, t) * F (s, t))
  have f6 : 2 * |S0 j (s, T)| ≤ |2 * a - 2 * (S0 j (s, T) + b)| + 2 * |a| + 2 * |b| := by
    have : 2 * S0 j (s, T) = -(2 * a - 2 * (S0 j (s, T) + b)) + 2 * a - 2 * b := by ring
    calc 2 * |S0 j (s, T)| = |2 * S0 j (s, T)| := by rw [abs_mul, abs_two]
      _ ≤ _ := by
        rw [this]
        refine (abs_sub _ _).trans ?_
        have := abs_add_le (-(2 * a - 2 * (S0 j (s, T) + b))) (2 * a)
        rw [abs_neg, abs_mul, abs_two] at this
        rw [abs_mul 2 b, abs_two]; linarith
  nlinarith

theorem low_pos (m j : ℕ) : ∃ a > 0, ∀ᶠ Y in 𝓝[>] (0 : ℝ), ENNReal.ofReal (1 + a * (Y * |Real.log Y|)) ≤ cost (leftGraph m (2 * (j + 1))) (Ioo 0 Y) := by
  obtain ⟨η, D, h⟩ := exists_eta
  obtain ⟨A, hA, himg⟩ := img_bound (j := j) h m
  obtain ⟨w₀, hw₀, hmean⟩ := mean_far (j := j) h m
  have hpi := Real.pi_gt_three
  refine ⟨1 / (72 * Real.pi * A), by positivity, ?_⟩
  have hlog : Tendsto (fun Y : ℝ => -Real.log (Y / 2)) (𝓝[>] 0) atTop := by
    refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun Y : ℝ => Y / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Y hY using half_pos (show 0 < Y from hY)
  have hexp : Tendsto (fun L : ℝ => Real.exp (-(1 / 4) * L)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_id.const_mul_atTop_of_neg (by norm_num)
  filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_ge_atTop 1), (hexp.comp hlog).eventually (ge_mem_nhds hw₀), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with Y hY hL hw hY1
  have hY : 0 < Y := hY
  have hY1 : Y < 1 := hY1
  set L := -Real.log (Y / 2) with hLd
  have hL0 : 0 < L := by linarith
  have eY : Real.exp (-L) = Y / 2 := by rw [hLd, neg_neg, Real.exp_log (by positivity)]
  have hlogY : |Real.log Y| ≤ L := by
    rw [abs_of_neg (Real.log_neg hY hY1), hLd, Real.log_div hY.ne' two_ne_zero]
    linarith [Real.log_pos one_lt_two]
  set ε := Real.exp (-(5 / 4) * L) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := by rw [hε, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨li, lb⟩ := log_int hε0
  have hB : ∫ p in box 1 1, img (j + 1) m (Fc η j L) p ^ 2 ≤ 18 * A / L := by
    have h1 : ∫ p in box 1 1, img (j + 1) m (Fc η j L) p ^ 2 ≤ ∫ p in box 1 1, A / L ^ 2 * (4 / (p.2 ^ 2 + (p.1 + ε) ^ 2)) :=
      integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (li.const_mul _) ((ae_restrict_mem (measurableSet_box _ _)).mono fun p hp => himg L hL p hp)
    refine h1.trans ?_
    rw [integral_const_mul]
    have h2 : Real.log (1 + ε) ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h3 : Real.log ε = -(5 / 4) * L := by rw [hε, Real.log_exp]
    rw [h3] at lb
    calc _ ≤ A / L ^ 2 * (18 * L) := mul_le_mul_of_nonneg_left (lb.trans (by linarith)) (by positivity)
      _ = _ := by field_simp
  have key := low_smooth m (j + 1) (fc_smooth (j := j) h hL0) (fun s => by rw [Fc, F0_axis, zero_mul]) (fun t => by rw [Fc, F0_axis', zero_mul]) (fun p hp => fc_large h hL0 (by
      have : Real.exp (-(1 / 4) * L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      refine this.trans ?_
      rcases hp with h' | h'
      · exact h'.trans ((le_abs_self _).trans (fst_le p))
      · exact h'.trans ((le_abs_self _).trans (snd_le p)))) (ε := ε ^ 2) (by positivity)
    (fun p hp => fc_small h hL0 (by rw [← rr_sq] at hp; exact lt_of_pow_lt_pow_left₀ 2 hε0.le hp)) (Y := Y) (u := Real.exp (-L)) (v := 2 * Real.exp (-L)) (c := 1) (B := 18 * A / L)
    (Real.exp_pos _).le (by linarith [Real.exp_pos (-L)]) (by rw [eY]; linarith) one_pos (by positivity) (hmean L hL hw) hB ?_
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
    rw [eY]
    have e : (1 : ℝ) ^ 2 * (2 * (Y / 2) - Y / 2) / (2 * Real.pi * (18 * A / L)) = 1 / (72 * Real.pi * A) * (Y * L) := by field_simp; ring
    rw [e]
    gcongr
  · have h1 : L * Real.exp (-L) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith [Real.add_one_le_exp L]
    have e : (1 : ℝ) ^ 2 * (2 * Real.exp (-L) - Real.exp (-L)) / (Real.pi * (18 * A / L)) = L * Real.exp (-L) / (Real.pi * (18 * A)) := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hpi.le hA zero_le_one (by linarith)]

/-- **The cost on short intervals.** -/
theorem short {m n : ℕ} (hmn : m ≤ n) : ∃ a b Y₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < Y₀ ∧ ∀ Y ∈ Ioo 0 Y₀,
    ENNReal.ofReal (1 + a * (if n = 0 then Y else Y * |Real.log Y|)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) ∧
      cost (leftGraph m (2 * n)) (Ioo 0 Y) ≤ ENNReal.ofReal (1 + b * (if n = 0 then Y else Y * |Real.log Y|)) := by
  obtain ⟨b, hb, h1⟩ := LeftShortUp.upper hmn
  have h2 : ∃ a > 0, ∀ᶠ Y in 𝓝[>] (0 : ℝ), ENNReal.ofReal (1 + a * (if n = 0 then Y else Y * |Real.log Y|)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) := by
    rcases n with _ | j
    · simpa using low_zero m
    · simpa using low_pos m j
  obtain ⟨a, ha, h2⟩ := h2
  obtain ⟨Y₀, hY, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h2.and h1)
  exact ⟨a, b, Y₀, ha, hb, hY, fun Y hY' => h3 hY'⟩

end PrescribedMean.LeftLog
