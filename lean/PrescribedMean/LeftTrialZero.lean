/-
The left end, part 45: the lower bound of the cost from a smooth function, and the function for `n = 0`.
-/
import PrescribedMean.LeftSmooth

namespace PrescribedMean.LeftTrialZero

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner LeftDom LeftSol LeftFlip LeftTrial LeftSmooth LeftSeq LeftCost
open scoped ENNReal ContDiff

/-- The lower bound from a smooth function near the lower corner of the reflected problem. -/
theorem low_smooth (m n : ℕ) {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ 2 F) (h0 : ∀ s, F (s, 0) = 0) (h1 : ∀ t, F (0, t) = 0) (hz : ∀ p : ℝ × ℝ, 1 ≤ p.1 ∨ 1 ≤ p.2 → F p = 0)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < ε → F p = 0)
    {Y u v c B : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ Y) (hc : 0 < c) (hB : 0 < B)
    (hmean : ∀ s ∈ Ioo u v, c ≤ |mn (fun p => V n m p * F p) s|) (hg : ∫ p in box 1 1, img n m F p ^ 2 ≤ B) (hsm : c ^ 2 * (v - u) / (Real.pi * B) ≤ 1 / 2) :
    ENNReal.ofReal (1 + c ^ 2 * (v - u) / (2 * Real.pi * B)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) := by
  have hpi := Real.pi_pos
  refine trial_low (sol_flip (sol_smooth n m h h0 h1 hz hε he)) hu huv hv hc hB (fun s hs => ?_) ?_ hsm
  · refine (hmean s hs).trans (le_of_eq ?_)
    have hrefl : ∀ u : ℝ → ℝ, ∫ t in Ioo 0 Real.pi, u (Real.pi - t) = ∫ t in Ioo 0 Real.pi, u t := fun u => by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le, ← intervalIntegral.integral_of_le hpi.le,
        intervalIntegral.integral_comp_sub_left]; simp
    rw [← abs_neg, mn, mn, ← integral_neg, ← hrefl]
    congr 1
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [Corner.flip]
    rw [LeftExt.pot_flip m n (s, Real.pi - t)]
    simp only [sub_sub_cancel]; ring
  · have e1 : ∫ p in strip, (-img n m F (Corner.flip p)) ^ 2 = ∫ p in strip, img n m F p ^ 2 := by
      simp only [neg_sq]
      exact measurePreserving_flip.integral_comp (MeasurableEquiv.ofInvolutive Corner.flip (fun p => Corner.flip_flip p) measurePreserving_flip.measurable).measurableEmbedding fun p => img n m F p ^ 2
    rw [e1]
    refine le_trans (le_of_eq ?_) hg
    refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_strip (fun p hp => ⟨hp.1.1, hp.2.1, by linarith [hp.2.2, Real.pi_gt_three]⟩) fun p hp => ?_)
    rw [img_zero n m hz ?_]; · norm_num
    by_contra h3
    rw [not_or, not_lt, not_lt] at h3
    exact hp.2 ⟨⟨hp.1.1, h3.1⟩, ⟨hp.1.2.1, h3.2⟩⟩

theorem exists_bump {a b c d : ℝ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : b - a = d - c) : ∃ β : ℝ → ℝ, ContDiff ℝ 2 β ∧ (∀ x, 0 ≤ β x) ∧ (∀ x, β x ≤ 1) ∧
    (∀ x ∈ Icc b c, β x = 1) ∧ (∀ x, x ≤ a ∨ d ≤ x → β x = 0) ∧ ∃ D, 0 ≤ D ∧ (∀ x, |deriv β x| ≤ D) ∧ ∀ x, |deriv (deriv β) x| ≤ D := by
  let f : ContDiffBump ((b + c) / 2) := ⟨(c - b) / 2, (d - a) / 2, by linarith, by linarith⟩
  have hf : ContDiff ℝ 2 f := f.contDiff
  have hc := f.hasCompactSupport
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  obtain ⟨D1, hD1⟩ := hd.continuous.bounded_above_of_compact_support hc.deriv
  obtain ⟨D2, hD2⟩ := (hd.continuous_deriv le_rfl).bounded_above_of_compact_support hc.deriv.deriv
  refine ⟨f, hf, fun x => f.nonneg, fun x => f.le_one, fun x hx => f.one_of_mem_closedBall ?_, fun x hx => f.zero_of_le_dist ?_, max D1 D2,
    (norm_nonneg _).trans ((hD1 0).trans (le_max_left _ _)), fun x => (hD1 x).trans (le_max_left _ _), fun x => (hD2 x).trans (le_max_right _ _)⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> simp only [f] <;> linarith [hx.1, hx.2]
  · rw [Real.dist_eq, le_abs]; simp only [f]
    rcases hx with h | h
    · right; linarith
    · left; linarith

theorem box_vol {f : ℝ × ℝ → ℝ} {Y M : ℝ} (hY : 0 ≤ Y) (hY1 : Y ≤ 1) (hf : IntegrableOn f (box 1 1)) (h0 : ∀ p ∈ box 1 1, p ∉ box Y Y → f p = 0) (hM : ∀ p ∈ box Y Y, f p ≤ M) :
    ∫ p in box 1 1, f p ≤ M * Y ^ 2 := by
  have hs : box Y Y ⊆ box 1 1 := box_mono hY1 hY1
  have hv : volume.real (box Y Y) = Y ^ 2 := by
    rw [measureReal_def, box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hY, ENNReal.toReal_ofReal (by positivity)]; ring
  have hv' : volume (box Y Y) ≠ ⊤ := by
    rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, ← ENNReal.ofReal_mul (by simpa using hY)]; exact ENNReal.ofReal_ne_top
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_box _ _) hs fun p hp => h0 p hp.1 hp.2]
  refine (setIntegral_mono_on (hf.mono_set hs) (integrableOn_const hv') (measurableSet_box _ _) hM).trans ?_
  rw [setIntegral_const, hv, smul_eq_mul, mul_comm]

/-- The mean of the potential part for a function near the corner. -/
theorem mean_box (m n : ℝ) {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hz : ∀ p : ℝ × ℝ, 1 ≤ p.1 ∨ 1 ≤ p.2 → F p = 0) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => V m n (s, t) * F (s, t)) (Ioc 0 1) ∧ mn (fun p => V m n p * F p) s = ∫ t in Ioc (0 : ℝ) 1, V m n (s, t) * F (s, t) := by
  have hc : Continuous fun t => V m n (s, t) * F (s, t) := (FreeEnd.Lower.Pot.continuous_pot m n 0 0 hs).mul (hF.comp (by fun_prop))
  refine ⟨hc.integrableOn_Ioc, ?_⟩
  exact setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioo (fun t ht => ⟨ht.1, by linarith [ht.2, Real.pi_gt_three]⟩) fun t ht => by
    have : 1 < t := by by_contra h; exact ht.2 ⟨ht.1.1, not_lt.1 h⟩
    simp only [hz (s, t) (Or.inr this.le), mul_zero]

theorem cw_low {Y s t : ℝ} (hY : 0 < Y) (h1 : 3 * Y / 8 ≤ s) (h2 : s ≤ 5 * Y / 8) (h3 : 3 * Y / 8 ≤ t) (h4 : t ≤ 5 * Y / 8) : 1 / (5 * Y ^ 2) ≤ cw (s, t) := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) h1
  have ht : 0 < t := lt_of_lt_of_le (by positivity) h3
  have q1 : s ^ 2 ≤ (5 * Y / 8) ^ 2 := pow_le_pow_left₀ hs.le h2 2
  have q2 : t ^ 2 ≤ (5 * Y / 8) ^ 2 := pow_le_pow_left₀ ht.le h4 2
  have q3 : 3 * Y / 8 * (3 * Y / 8) ≤ s * t := mul_le_mul h1 h3 (by positivity) hs.le
  have q4 : (s ^ 2 + t ^ 2) ^ 2 ≤ (2 * (5 * Y / 8) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine le_trans ?_ (div_le_div₀ (mul_pos hs ht).le q3 (by positivity) q4)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < Y ^ 4 := by positivity
  nlinarith

theorem low_zero (m : ℕ) : ∃ a > 0, ∀ᶠ Y in 𝓝[>] (0 : ℝ), ENNReal.ofReal (1 + a * Y) ≤ cost (leftGraph m (2 * 0)) (Ioo 0 Y) := by
  obtain ⟨β, b1, b2, b3, b4, b5, D₁, hD₁, b6, -⟩ := exists_bump (a := 1 / 4) (b := 3 / 8) (c := 5 / 8) (d := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D, hD, hpot⟩ := Corner.potential_bound (0 : ℕ) m 0 0
  set B := (2 * (D₁ ^ 2 + 8) + 2 * D) ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have hpi := Real.pi_pos
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith [sq_nonneg D₁]
  refine ⟨(1 / 80) ^ 2 * (1 / 4) / (2 * Real.pi * B), by positivity, ?_⟩
  have hd : (0 : ℝ) < 1 / (80 * (D + 1)) := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with Y hY hY1
  have hY : 0 < Y := hY
  have hY2 : Y * (80 * (D + 1)) < 1 := by rwa [mem_Iio, lt_div_iff₀ (by positivity)] at hY1
  have hY3 : Y ≤ 1 := by nlinarith
  have hDY : D * Y ≤ 1 / 80 := by nlinarith
  have hk : (4 * ((0 : ℕ) : ℝ) ^ 2 - 1) = -1 := by norm_num
  rw [hk] at hpot
  set F : ℝ × ℝ → ℝ := fun p => Y * (β (p.1 / Y) * β (p.2 / Y)) with hF
  have z1 : ∀ x : ℝ, x ≤ Y / 4 ∨ 3 * Y / 4 ≤ x → β (x / Y) = 0 := fun x hx => b5 _ (by
    rcases hx with h | h
    · left; rw [div_le_iff₀ hY]; linarith
    · right; rw [le_div_iff₀ hY]; linarith)
  have hFc : ContDiff ℝ 2 F := contDiff_const.mul ((b1.comp (contDiff_fst.div_const Y)).mul (b1.comp (contDiff_snd.div_const Y)))
  have hF0 : ∀ p, 0 ≤ F p := fun p => mul_nonneg hY.le (mul_nonneg (b2 _) (b2 _))
  have hFY : ∀ p, F p ≤ Y := fun p => mul_le_of_le_one_right hY.le ((mul_le_of_le_one_left (b2 _) (b3 _)).trans (b3 _))
  have hFz : ∀ p : ℝ × ℝ, (p.1 ≤ Y / 4 ∨ 3 * Y / 4 ≤ p.1) ∨ (p.2 ≤ Y / 4 ∨ 3 * Y / 4 ≤ p.2) → F p = 0 := fun p hp => by
    rcases hp with h | h
    · simp only [hF, z1 _ h]; ring
    · simp only [hF, z1 _ h]; ring
  have hzz : ∀ p : ℝ × ℝ, 1 ≤ p.1 ∨ 1 ≤ p.2 → F p = 0 := fun p hp => hFz p (hp.imp (fun h => Or.inr (by linarith)) fun h => Or.inr (by linarith))
  have hfm : ∀ p, Fm F p = deriv β (p.1 / Y) * deriv β (p.2 / Y) / Y := fun p => by
    have db : ∀ x, HasDerivAt (fun x => β (x / Y)) (deriv β (x / Y) / Y) x := fun x => by
      have := (b1.differentiable (by norm_num) (x / Y)).hasDerivAt.comp x ((hasDerivAt_id x).div_const Y)
      exact this.congr_deriv (by ring)
    refine fm_of hFc isOpen_univ (S := fun q => Y * (deriv β (q.1 / Y) / Y * β (q.2 / Y))) (fun q _ => ((db q.1).mul_const (β (q.2 / Y))).const_mul Y) (mem_univ p)
      ((((db p.2).const_mul (deriv β (p.1 / Y) / Y)).const_mul Y).congr_deriv ?_)
    field_simp
  have hcwF : ∀ p ∈ box 1 1, cw p * F p ≤ 8 / Y := fun p hp => by
    by_cases h2 : p.1 ≤ Y / 4
    · rw [hFz p (Or.inl (Or.inl h2)), mul_zero]; positivity
    have h2 := not_le.1 h2
    have h3 : cw p ≤ 8 / Y ^ 2 := by
      have hr : Y ^ 2 / 16 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.2]
      have hr0 : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_lt_of_le (by positivity) hr
      rw [cw, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (p.1 - p.2), mul_le_mul_of_nonneg_right hr hr0.le]
    calc _ ≤ 8 / Y ^ 2 * Y := mul_le_mul h3 (hFY p) (hF0 p) (by positivity)
      _ = _ := by field_simp
  have himg : ∀ p ∈ box 1 1, |img 0 m F p| ≤ (2 * (D₁ ^ 2 + 8) + 2 * D) / Y := fun p hp => by
    have e : img 0 m F p = 2 * (Fm F p + cw p * F p) + 2 * ((V (0 : ℕ) m p / 2 + (-1) * cw p) * F p) := by rw [img]; ring
    have a1 : |Fm F p| ≤ D₁ ^ 2 / Y := by
      rw [hfm, abs_div, abs_mul, abs_of_pos hY, pow_two]
      exact div_le_div_of_nonneg_right (mul_le_mul (b6 _) (b6 _) (abs_nonneg _) hD₁) hY.le
    have a2 : |cw p * F p| ≤ 8 / Y := by rw [abs_of_nonneg (mul_nonneg (cw_nonneg hp.1.1.le hp.2.1.le) (hF0 p))]; exact hcwF p hp
    have a3 : |(V (0 : ℕ) m p / 2 + (-1) * cw p) * F p| ≤ D / Y := by
      rw [abs_mul, abs_of_nonneg (hF0 p)]
      calc _ ≤ D * Y := mul_le_mul (hpot p hp) (hFY p) (hF0 p) hD
        _ ≤ D * 1 := mul_le_mul_of_nonneg_left hY3 hD
        _ ≤ _ := by rw [mul_one, le_div_iff₀ hY]; exact mul_le_of_le_one_right hD hY3
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    have a4 := abs_add_le (Fm F p) (cw p * F p)
    have : (2 * (D₁ ^ 2 + 8) + 2 * D) / Y = 2 * (D₁ ^ 2 / Y + 8 / Y) + 2 * (D / Y) := by ring
    rw [this]; linarith
  have hiz : ∀ p ∈ box 1 1, p ∉ box Y Y → img 0 m F p ^ 2 = 0 := fun p hp h => by
    have h3 : Y < p.1 ∨ Y < p.2 := by
      by_contra h3
      rw [not_or, not_lt, not_lt] at h3
      exact h ⟨⟨hp.1.1, h3.1⟩, ⟨hp.2.1, h3.2⟩⟩
    have dz : ∀ x : ℝ, Y < x → deriv β (x / Y) = 0 := fun x hx => by
      have : β =ᶠ[𝓝 (x / Y)] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds (show (3 / 4 : ℝ) < x / Y by rw [lt_div_iff₀ hY]; linarith)] with y hy using b5 y (Or.inr (le_of_lt hy))
      rw [this.deriv_eq, deriv_const]
    have h4 : F p = 0 := hFz p (h3.imp (fun h => Or.inr (by linarith)) fun h => Or.inr (by linarith))
    have h5 : Fm F p = 0 := by
      rw [hfm]; rcases h3 with h | h
      · rw [dz _ h]; ring
      · rw [dz _ h]; ring
    rw [img, h4, h5]; ring
  have hsol := sol_smooth 0 m hFc (fun s => hFz _ (Or.inr (Or.inl (by simp only; linarith)))) (fun s => hFz _ (Or.inl (Or.inl (by simp only; linarith)))) hzz
    (ε := (Y / 4) ^ 2) (by positivity) (fun p hp => hFz p (Or.inl (Or.inl (by nlinarith [sq_nonneg p.2]))))
  have hii : IntegrableOn (fun p => img 0 m F p ^ 2) (box 1 1) := hsol.1.img.integrable_sq.mono_measure (box_le_strip (ρ := 1) le_rfl)
  have hB2 : ∫ p in box 1 1, img 0 m F p ^ 2 ≤ B := by
    refine (box_vol hY.le hY3 hii hiz (M := B / Y ^ 2) fun p hp => ?_).trans (le_of_eq (by field_simp))
    rw [← sq_abs, hB, ← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (himg p (box_mono hY3 hY3 hp)) 2
  have := low_smooth m 0 hFc (fun s => hFz _ (Or.inr (Or.inl (by simp only; linarith)))) (fun s => hFz _ (Or.inl (Or.inl (by simp only; linarith)))) hzz
    (ε := (Y / 4) ^ 2) (by positivity) (fun p hp => hFz p (Or.inl (Or.inl (by nlinarith [sq_nonneg p.2])))) (Y := Y) (u := 3 * Y / 8) (v := 5 * Y / 8) (c := 1 / 80) (B := B)
    (by positivity) (by linarith) (by linarith) (by norm_num) hB0 (fun s hs => ?_) hB2 ?_
  · refine le_trans (le_of_eq ?_) this
    congr 2; ring
  · have hs0 : 0 < s := lt_trans (by positivity) hs.1
    obtain ⟨i1, e1⟩ := mean_box ((0 : ℕ) : ℝ) m hFc.continuous hzz hs0
    rw [e1]
    refine le_trans ?_ (le_abs_self _)
    have hs1 : Ioc (3 * Y / 8) (5 * Y / 8) ⊆ Ioc 0 1 := Ioc_subset_Ioc (by positivity) (by linarith)
    have hs2 : Ioc 0 Y ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hY3
    have j1 : IntegrableOn ((Ioc (3 * Y / 8) (5 * Y / 8)).indicator fun _ => 2 / (5 * Y)) (Ioc 0 1) := (integrableOn_const (by simp)).integrable.indicator measurableSet_Ioc
    have j2 : IntegrableOn ((Ioc 0 Y).indicator fun _ => 2 * D * Y) (Ioc 0 1) := (integrableOn_const (by simp)).integrable.indicator measurableSet_Ioc
    have e2 : ∫ t in Ioc (0 : ℝ) 1, ((Ioc (3 * Y / 8) (5 * Y / 8)).indicator (fun _ => 2 / (5 * Y)) t - (Ioc 0 Y).indicator (fun _ => 2 * D * Y) t) = 1 / 10 - 2 * (D * Y) * Y := by
      rw [integral_sub j1 j2, setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hs1, inter_eq_self_of_subset_right hs2,
        setIntegral_const, setIntegral_const, measureReal_def, measureReal_def, Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      simp only [smul_eq_mul]; field_simp; ring
    have e3 : (1 / 80 : ℝ) ≤ 1 / 10 - 2 * (D * Y) * Y := by nlinarith [mul_nonneg hD hY.le]
    refine (e3.trans_eq e2.symm).trans (setIntegral_mono_on (j1.sub j2) i1 measurableSet_Ioc fun t ht => ?_)
    have hp : (s, t) ∈ box 1 1 := ⟨⟨hs0, by linarith [hs.2]⟩, ht⟩
    have f1 : V (0 : ℕ) m (s, t) * F (s, t) = 2 * (V (0 : ℕ) m (s, t) / 2 + (-1) * cw (s, t)) * F (s, t) + 2 * (cw (s, t) * F (s, t)) := by ring
    have f2 := (abs_le.1 (hpot (s, t) hp)).1
    have f3 : 0 ≤ cw (s, t) := cw_nonneg hs0.le (show 0 ≤ (s, t).2 from ht.1.le)
    have f4 : -((Ioc 0 Y).indicator (fun _ => 2 * D * Y) t) ≤ 2 * (V (0 : ℕ) m (s, t) / 2 + (-1) * cw (s, t)) * F (s, t) := by
      by_cases h : t ∈ Ioc 0 Y
      · rw [indicator_of_mem h]
        have g1 : -D * F (s, t) ≤ (V (0 : ℕ) m (s, t) / 2 + (-1) * cw (s, t)) * F (s, t) := mul_le_mul_of_nonneg_right f2 (hF0 (s, t))
        have g2 := mul_le_mul_of_nonneg_left (hFY (s, t)) hD
        linarith
      · rw [indicator_of_notMem h, hFz (s, t) (Or.inr (Or.inr ?_))]; · simp
        have : Y < t := by by_contra h'; exact h ⟨ht.1, not_lt.1 h'⟩
        simp only; linarith
    have f5 : (Ioc (3 * Y / 8) (5 * Y / 8)).indicator (fun _ => 2 / (5 * Y)) t ≤ 2 * (cw (s, t) * F (s, t)) := by
      by_cases h : t ∈ Ioc (3 * Y / 8) (5 * Y / 8)
      · rw [indicator_of_mem h]
        have g1 : F (s, t) = Y := by
          simp only [hF]
          rw [b4 _ ⟨by rw [le_div_iff₀ hY]; linarith [hs.1], by rw [div_le_iff₀ hY]; linarith [hs.2]⟩, b4 _ ⟨by rw [le_div_iff₀ hY]; linarith [h.1], by rw [div_le_iff₀ hY]; linarith [h.2]⟩]; ring
        have g2 : 1 / (5 * Y ^ 2) ≤ cw (s, t) := by
          exact cw_low hY hs.1.le hs.2.le h.1.le h.2
        rw [g1]
        calc _ = 2 * (1 / (5 * Y ^ 2) * Y) := by field_simp
          _ ≤ _ := by gcongr
      · rw [indicator_of_notMem h]; exact mul_nonneg zero_le_two (mul_nonneg f3 (hF0 _))
    rw [f1]; linarith
  · rw [div_le_iff₀ (by positivity)]
    have : 1 * 1 ≤ Real.pi * B := mul_le_mul (by linarith [Real.pi_gt_three]) hB1 zero_le_one hpi.le
    linarith

end PrescribedMean.LeftTrialZero
