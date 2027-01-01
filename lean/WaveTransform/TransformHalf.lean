/-
The transform, part 14: for `g = c e^{iθ}` and `κ (σ - τ) = R sin (θ σ - θ τ)`: `∫_{y > 0} ‖ĝ(y / R)‖² + ∫∫ c(σ) c(τ) κ(σ, τ) = π R ∫ c²`.
-/
import WaveTransform.TransformFour

namespace WaveTransform.Four

open MeasureTheory Set Filter Topology

variable {c θ : ℝ → ℝ} {κ : ℝ × ℝ → ℝ} {B M R : ℝ}

/-- `c e^{iθ}`. -/
noncomputable def ph (c θ : ℝ → ℝ) (σ : ℝ) : ℂ := (c σ : ℂ) * Complex.exp ((θ σ : ℝ) * Complex.I)

/-- The double integral of `c(σ) c(τ)` against a bounded kernel. -/
theorem dbl_int (hc : Measurable c) (hB : ∀ x, |c x| ≤ B) (h0 : ∀ x, B < |x| → c x = 0) {k : ℝ × ℝ → ℝ} (hk : AEStronglyMeasurable k volume)
    (hM : ∀ p : ℝ × ℝ, |p.1| ≤ B → |p.2| ≤ B → |k p| ≤ M) : Integrable (fun p : ℝ × ℝ => c p.1 * c p.2 * k p) := by
  have hcc : Integrable c := by
    have := (show Bd (fun x => (c x : ℂ)) B from ⟨by fun_prop, fun x => by simpa using hB x, fun x hx => by simp [h0 x hx]⟩).int.re
    simpa using this
  have h2 : Integrable (fun p : ℝ × ℝ => c p.1 * c p.2) := hcc.mul_prod hcc
  refine (h2.norm.const_mul M).mono' (h2.aestronglyMeasurable.mul hk) (.of_forall fun p => ?_)
  rw [norm_mul, mul_comm]
  by_cases h : |p.1| ≤ B ∧ |p.2| ≤ B
  · exact mul_le_mul_of_nonneg_right (hM p h.1 h.2) (norm_nonneg _)
  · have : c p.1 * c p.2 = 0 := by
      rcases not_and_or.1 h with h | h
      · rw [h0 _ (not_le.1 h), zero_mul]
      · rw [h0 _ (not_le.1 h), mul_zero]
    simp [this]

theorem ph_bd (hc : Measurable c) (hθ : Measurable θ) (hB : ∀ x, |c x| ≤ B) (h0 : ∀ x, B < |x| → c x = 0) : Bd (ph c θ) B :=
  ⟨by unfold ph; fun_prop, fun x => by unfold ph; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; simpa using hB x, fun x hx => by simp [ph, h0 x hx]⟩

theorem wave_sq (hc : Measurable c) (hθ : Measurable θ) (hB : ∀ x, |c x| ≤ B) (h0 : ∀ x, B < |x| → c x = 0) (y : ℝ) :
    ‖wave (ph c θ) y‖ ^ 2 = ∫ p : ℝ × ℝ, c p.1 * c p.2 * Real.cos ((p.1 - p.2) * y + (θ p.1 - θ p.2)) := by
  have hi : Integrable fun σ => Complex.exp ((σ * y : ℝ) * Complex.I) * ph c θ σ :=
    (ph_bd hc hθ hB h0).int.bdd_mul (c := 1) (by fun_prop) (.of_forall fun s => by rw [Complex.norm_exp_ofReal_mul_I])
  have e : ((‖wave (ph c θ) y‖ ^ 2 : ℝ) : ℂ) = ∫ p : ℝ × ℝ, (Complex.exp ((p.1 * y : ℝ) * Complex.I) * ph c θ p.1) * starRingEnd ℂ (Complex.exp ((p.2 * y : ℝ) * Complex.I) * ph c θ p.2) := by
    have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (fun σ => Complex.exp ((σ * y : ℝ) * Complex.I) * ph c θ σ)
      (fun σ => starRingEnd ℂ (Complex.exp ((σ * y : ℝ) * Complex.I) * ph c θ σ))
    rw [integral_conj] at this
    refine Eq.trans ?_ this.symm
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' _).symm
  have hi2 : Integrable fun p : ℝ × ℝ => (Complex.exp ((p.1 * y : ℝ) * Complex.I) * ph c θ p.1) * starRingEnd ℂ (Complex.exp ((p.2 * y : ℝ) * Complex.I) * ph c θ p.2) :=
    hi.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hi)
  have e2 := congrArg Complex.re e
  rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hi2] at e2
  rw [e2]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [ph, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, Complex.reCLM_apply]
  rw [show Complex.exp ((p.1 * y : ℝ) * Complex.I) * ((c p.1 : ℂ) * Complex.exp ((θ p.1 : ℝ) * Complex.I)) *
      (Complex.exp ((p.2 * y : ℝ) * -Complex.I) * ((c p.2 : ℂ) * Complex.exp ((θ p.2 : ℝ) * -Complex.I))) =
      ((c p.1 * c p.2 : ℝ) : ℂ) * Complex.exp (((p.1 - p.2) * y + (θ p.1 - θ p.2) : ℝ) * Complex.I) by
    rw [show (((p.1 - p.2) * y + (θ p.1 - θ p.2) : ℝ) : ℂ) * Complex.I = (p.1 * y : ℝ) * Complex.I + (θ p.1 : ℝ) * Complex.I + ((p.2 * y : ℝ) * -Complex.I + (θ p.2 : ℝ) * -Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem half_line (hc : Measurable c) (hθ : Measurable θ) (hB : ∀ x, |c x| ≤ B) (h0 : ∀ x, B < |x| → c x = 0) (hR : 0 < R) (hκ : AEStronglyMeasurable κ volume)
    (hM : ∀ p : ℝ × ℝ, |p.1| ≤ B → |p.2| ≤ B → |κ p| ≤ M) (hk : ∀ p, κ p * (p.1 - p.2) = R * Real.sin (θ p.1 - θ p.2)) :
    Integrable (fun y => ‖wave (ph c θ) (y / R)‖ ^ 2) ∧
      (∫ y in Ioi 0, ‖wave (ph c θ) (y / R)‖ ^ 2) + ∫ p : ℝ × ℝ, c p.1 * c p.2 * κ p = Real.pi * R * ∫ σ, c σ ^ 2 := by
  obtain ⟨i, e⟩ := plancherel (ph_bd hc hθ hB h0)
  set H : ℝ → ℝ := fun y => ‖wave (ph c θ) (y / R)‖ ^ 2 with hH
  have iH : Integrable H := i.comp_div hR.ne'
  have eH : ∫ y, H y = 2 * Real.pi * R * ∫ σ, c σ ^ 2 := by
    rw [hH, Measure.integral_comp_div (fun y => ‖wave (ph c θ) y‖ ^ 2), e, abs_of_pos hR, smul_eq_mul]
    rw [show (fun σ => ‖ph c θ σ‖ ^ 2) = fun σ => c σ ^ 2 from funext fun σ => by simp [ph, Complex.norm_exp_ofReal_mul_I]]
    ring
  refine ⟨iH, ?_⟩
  set L := ∫ p : ℝ × ℝ, c p.1 * c p.2 * κ p
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have iL := dbl_int hc hB h0 hκ hM
  -- the odd part of `H`
  have o : ∀ y, H y - H (-y) = ∫ p : ℝ × ℝ, c p.1 * c p.2 * (-2 * (Real.sin ((p.1 - p.2) * (y / R)) * Real.sin (θ p.1 - θ p.2))) := fun y => by
    have a1 := dbl_int hc hB h0 (M := 1) (k := fun p => Real.cos ((p.1 - p.2) * (y / R) + (θ p.1 - θ p.2))) (by fun_prop) fun _ _ _ => Real.abs_cos_le_one _
    have a2 := dbl_int hc hB h0 (M := 1) (k := fun p => Real.cos ((p.1 - p.2) * (-y / R) + (θ p.1 - θ p.2))) (by fun_prop) fun _ _ _ => Real.abs_cos_le_one _
    simp only [hH]
    rw [wave_sq hc hθ hB h0, wave_sq hc hθ hB h0, ← integral_sub a1 a2]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only
    rw [show (p.1 - p.2) * (-y / R) + (θ p.1 - θ p.2) = -((p.1 - p.2) * (y / R)) + (θ p.1 - θ p.2) by ring, Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
    ring
  have ker : ∀ (p : ℝ × ℝ) (Y : ℝ), ∫ y in (0 : ℝ)..Y, Real.sin ((p.1 - p.2) * (y / R)) * Real.sin (θ p.1 - θ p.2) = κ p * (1 - Real.cos ((p.1 - p.2) * (1 / R * Y))) := by
    intro p Y
    have hs : Real.sin (θ p.1 - θ p.2) = κ p * (p.1 - p.2) / R := by rw [hk]; field_simp
    rw [intervalIntegral.integral_mul_const, hs]
    by_cases hp : p.1 - p.2 = 0
    · simp [hp]
    · have hd : ∀ y, HasDerivAt (fun y => -(R / (p.1 - p.2)) * Real.cos ((p.1 - p.2) * (y / R))) (Real.sin ((p.1 - p.2) * (y / R))) y := fun y => by
        have := (((hasDerivAt_id y).div_const R).const_mul (p.1 - p.2)).cos.const_mul (-(R / (p.1 - p.2)))
        refine this.congr_deriv ?_
        simp only [id]; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (by apply Continuous.intervalIntegrable; fun_prop)]
      simp only [zero_div, mul_zero, Real.cos_zero, one_div_mul_eq_div]
      field_simp; ring
  have D : ∀ Y ≥ 0, ∫ y in (0 : ℝ)..Y, (H y - H (-y)) = -2 * L + 2 * ∫ p : ℝ × ℝ, (c p.1 * c p.2 * κ p) * Real.cos ((p.1 - p.2) * (1 / R * Y)) := by
    intro Y hY
    have iC : Integrable fun p : ℝ × ℝ => (c p.1 * c p.2 * κ p) * Real.cos ((p.1 - p.2) * (1 / R * Y)) :=
      iL.mul_bdd (c := 1) (by fun_prop) (.of_forall fun p => by simpa using Real.abs_cos_le_one _)
    simp only [o]
    rw [intervalIntegral.integral_of_le hY, integral_integral_swap]
    · rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iL.const_mul _) (iC.const_mul _)]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only
      rw [integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le hY, ker]
      ring
    · have hcc : Integrable (fun p : ℝ × ℝ => c p.1 * c p.2) := by
        simpa using dbl_int hc hB h0 (M := 1) (k := fun _ => 1) (by fun_prop) (by simp)
      have hf : IsFiniteMeasure (volume.restrict (Ioc 0 Y)) := ⟨by simp⟩
      have h1 : Integrable (fun q : ℝ × ℝ × ℝ => (1 : ℝ) * (c q.2.1 * c q.2.2)) ((volume.restrict (Ioc 0 Y)).prod volume) := (integrable_const (1 : ℝ)).mul_prod hcc
      refine Integrable.mono' (h1.norm.const_mul 2) (by unfold Function.uncurry; fun_prop) (.of_forall fun q => ?_)
      simp only [Function.uncurry, norm_mul, one_mul, Real.norm_eq_abs, abs_neg]
      have g1 := Real.abs_sin_le_one ((q.2.1 - q.2.2) * (q.1 / R))
      have g2 := Real.abs_sin_le_one (θ q.2.1 - θ q.2.2)
      have g3 : |Real.sin ((q.2.1 - q.2.2) * (q.1 / R))| * |Real.sin (θ q.2.1 - θ q.2.2)| ≤ 1 := mul_le_one₀ g1 (abs_nonneg _) g2
      have g4 : 0 ≤ |c q.2.1| * |c q.2.2| := by positivity
      rw [show |(2 : ℝ)| = 2 by norm_num]
      nlinarith
  have rl := riemann_two (k := fun p => c p.1 * c p.2 * κ p) (B := max B (B * B * |M|)) iL.aestronglyMeasurable (fun p => ?_) (fun p hp => ?_) (one_div_pos.2 hR)
  · have t1 : Tendsto (fun Y => ∫ y in (0 : ℝ)..Y, (H y - H (-y))) atTop (𝓝 (-2 * L + 2 * 0)) :=
      ((rl.const_mul 2).const_add (-2 * L)).congr' (by filter_upwards [eventually_ge_atTop 0] with Y hY using (D Y hY).symm)
    have iN : Integrable fun y => H (-y) := iH.comp_neg
    have t2 := intervalIntegral_tendsto_integral_Ioi 0 (iH.sub iN).integrableOn tendsto_id
    have u := tendsto_nhds_unique t1 t2
    rw [integral_sub' iH.integrableOn iN.integrableOn, integral_comp_neg_Ioi, neg_zero] at u
    have v := intervalIntegral.integral_Iic_add_Ioi (b := 0) iH.integrableOn iH.integrableOn
    rw [eH] at v
    linarith
  · by_cases h : |p.1| ≤ B ∧ |p.2| ≤ B
    · refine le_max_of_le_right ?_
      rw [abs_mul, abs_mul]
      have := (hM p h.1 h.2).trans (le_abs_self M)
      gcongr <;> exact hB _
    · have : c p.1 * c p.2 = 0 := by
        rcases not_and_or.1 h with h | h
        · rw [h0 _ (not_le.1 h), zero_mul]
        · rw [h0 _ (not_le.1 h), mul_zero]
      rw [this, zero_mul, abs_zero]; positivity
  · rcases hp with h | h
    · simp only [h0 _ ((le_max_left _ _).trans_lt h), zero_mul]
    · simp only [h0 _ ((le_max_left _ _).trans_lt h), zero_mul, mul_zero]

end WaveTransform.Four
