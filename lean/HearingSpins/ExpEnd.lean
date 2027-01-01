/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): solutions of the forced equation at the two ends, and the end coefficients of
the first-order corrections.
-/
import HearingSpins.ExpMeanR

namespace HearingSpins.ExpEnd

open Filter Topology Set PhaseRule PhaseRule.Connection ExpForm

/-! ### The corner -/

theorem sinh_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : 0 ≤ Real.sinh x ∧ Real.sinh x ≤ 2 * x := by
  refine ⟨Real.sinh_nonneg_iff.2 h0.le, ?_⟩
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_pos h0]))).2
  have h3 := Real.add_one_le_exp (-x)
  rw [Real.sinh_eq]
  nlinarith

/-- The derivative in the variables of the system. -/
theorem deriv_left (m : ℕ) (f : ℂ → ℂ) (t : ℝ) : ((Real.exp (-t) : ℝ) : ℂ) * deriv f (Real.exp (-t) : ℝ) * (Real.exp ((1 / 2 + m) * t) : ℝ) =
    (1 / 2 + m) * fL m f t - (Real.exp (2 * m * t) : ℝ) * bL m f t := by
  unfold fL bL
  have e1 : Real.exp (2 * m * t) * Real.exp ((1 / 2 - m) * t) = Real.exp ((1 / 2 + m) * t) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (2 * m * t) * Real.exp (-((1 / 2 + m) * t)) = Real.exp (-t) * Real.exp ((1 / 2 + m) * t) * (Real.exp (-((1 / 2 + m) * t)) * Real.exp (-((1 / 2 + m) * t)) * Real.exp (2 * m * t) * Real.exp t) := by
    simp only [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-((1 / 2 + m) * t)) * Real.exp (-((1 / 2 + m) * t)) * Real.exp (2 * m * t) * Real.exp t = 1 := by
    simp only [← Real.exp_add]
    rw [show -((1 / 2 + (m : ℝ)) * t) + -((1 / 2 + m) * t) + 2 * m * t + t = 0 by ring, Real.exp_zero]
  rw [e3, mul_one] at e2
  have e1' := congrArg (fun r : ℝ => (r : ℂ)) e1
  have e2' := congrArg (fun r : ℝ => (r : ℂ)) e2
  simp only [Complex.ofReal_mul] at e1' e2'
  rw [Complex.ofReal_mul (1 / 2 + (m : ℝ))]
  generalize f _ = A
  generalize deriv f _ = B
  push_cast at e1' e2' ⊢
  linear_combination ((1 / 2 + (m : ℂ)) * A) * e1' - B * e2'

/-- **The forced equation at the corner.** -/
theorem left_end (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : ∃ a C : ℝ, 0 ≤ a ∧ 0 ≤ C ∧ ∀ (q h u : ℂ → ℂ) (A : ℝ), 0 ≤ A → LeftRest m M q → FSol q h u →
    (∀ t, a ≤ t → ‖h (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) ≤ A * (2 * Real.exp ((2 * m + 1) * t))) →
    (∀ t, a ≤ t → ‖u (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) ≤ C * (dat u (Real.exp (-a) : ℝ) + A) * (2 * Real.exp ((2 * m + 1) * t)) ∧
      ‖Complex.sinh (Real.exp (-t) : ℝ) * deriv u (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) ≤
        C * (dat u (Real.exp (-a) : ℝ) + A) * (2 * Real.exp ((2 * m + 1) * t))) ∧
    ∃ l, Tendsto (bL m u) atTop (𝓝 l) ∧ ‖l‖ ≤ C * (dat u (Real.exp (-a) : ℝ) + A) := by
  set a := Real.log (4 * (1 + M)) with ha
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  have hea : Real.exp (-a) = 1 / (4 * (1 + M)) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have h1 : 2 * Real.exp (-a) ≤ 1 / 2 := by
    rw [hea, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have h2 : M * (2 * Real.exp (-a)) ≤ 1 / 2 := by
    rw [hea, mul_one_div, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  set K := (3 + m) * Real.exp ((1 / 2 + m) * a) with hK
  have hK0 : 0 ≤ K := by positivity
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  refine ⟨a, 2 * (2 + m) * (3 * K + 1), ha0, by positivity, fun q h u A hA hq hu hh => ?_⟩
  have hx : ∀ t, a ≤ t → 0 < Real.exp (-t) ∧ Real.exp (-t) ≤ 1 := fun t ht => ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
  have hR : ∀ t, a ≤ t → ‖q (Real.exp (-t) : ℝ) - ((m : ℝ) ^ 2 - 1 / 4 : ℝ) * (Real.exp (2 * t) : ℝ)‖ ≤ M := by
    intro t ht
    have := hq _ (hx t ht).1 (hx t ht).2
    have e : ((m : ℝ) ^ 2 - 1 / 4) / Real.exp (-t) ^ 2 = ((m : ℝ) ^ 2 - 1 / 4) * Real.exp (2 * t) := by
      rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]; congr 2; push_cast; ring
    rwa [e, Complex.ofReal_mul] at this
  have hs := left_endSys m ha0
  obtain ⟨hb, l, hl, hl'⟩ := end_bound hs hM hA (by norm_num) (fun t _ => (left_sys m hu t).1) (fun t _ => (left_sys m hu t).2) hR
    (fun t ht => by rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]; exact hh t ht) h1 h2
  have h3 := left_dat m u ha0
  rw [← hK] at h3
  set D := dat u (Real.exp (-a) : ℝ)
  have hD : 0 ≤ D := dat_nonneg _ _
  set Ng := ‖fL m u a‖ + ‖bL m u a‖
  have hN0 : 0 ≤ Ng := by positivity
  have hKD : 0 ≤ K * D := by positivity
  have k1 : 3 * Ng + A ≤ (3 * K + 1) * (D + A) := by nlinarith [mul_nonneg hK0 hA]
  have k0 : 0 ≤ (3 * K + 1) * (D + A) := by positivity
  have k2 : (3 * K + 1) * (D + A) ≤ 2 * (2 + m) * (3 * K + 1) * (D + A) := by nlinarith [mul_nonneg hm k0]
  refine ⟨fun t ht => ?_, l, hl, by linarith⟩
  obtain ⟨b1, b2⟩ := hb t ht
  have hΦ := hs.one_le t ht
  set Φ := 2 * Real.exp ((2 * m + 1) * t) with hΦd
  have hE := Real.exp_pos ((1 / 2 + m) * t)
  have b3 : ‖fL m u t‖ ≤ (3 * K + 1) * (D + A) * Φ := b2.trans (by gcongr)
  constructor
  · have e : ‖u (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) = ‖fL m u t‖ := by rw [fL, norm_mul, Complex.norm_of_nonneg hE.le]
    rw [e]
    exact b3.trans (by gcongr)
  · obtain ⟨x0, x1⟩ := hx t ht
    have e := congrArg (‖·‖) (deriv_left m u t)
    simp only [norm_mul, Complex.norm_of_nonneg hE.le, Complex.norm_of_nonneg x0.le] at e
    rw [norm_mul, ← Complex.ofReal_sinh, Complex.norm_of_nonneg (sinh_le x0 x1).1]
    have e4 : Real.exp (2 * m * t) ≤ Φ := by
      have := Real.exp_le_exp.2 (show 2 * m * t ≤ (2 * m + 1) * t by nlinarith [ha0.trans ht])
      rw [hΦd]; linarith [Real.exp_pos ((2 * m + 1) * t)]
    have e5 : ‖(1 / 2 + m) * fL m u t - (Real.exp (2 * m * t) : ℝ) * bL m u t‖ ≤ (1 / 2 + m) * ((3 * K + 1) * (D + A) * Φ) + Φ * ((3 * K + 1) * (D + A)) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · have : ‖(1 / 2 + m : ℂ)‖ = 1 / 2 + m := by
          rw [show (1 / 2 + m : ℂ) = ((1 / 2 + m : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg (by positivity)]
        rw [norm_mul, this]; gcongr
      · rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul e4 (by linarith) (norm_nonneg _) (by linarith)
    rw [← e] at e5
    have := norm_nonneg (deriv u (Real.exp (-t) : ℝ))
    calc _ ≤ 2 * Real.exp (-t) * ‖deriv u (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) := by gcongr; exact (sinh_le x0 x1).2
      _ ≤ 2 * ((1 / 2 + m) * ((3 * K + 1) * (D + A) * Φ) + Φ * ((3 * K + 1) * (D + A))) := by linarith
      _ ≤ 2 * (2 + m) * (3 * K + 1) * (D + A) * Φ := by
        have : 0 ≤ (3 * K + 1) * (D + A) * Φ := by positivity
        nlinarith

/-- The singular coefficient of the correction. -/
theorem gL_sing (m : ℕ) {q F : ℂ → ℂ} (hF : Sol q F) {l β b : ℂ} (hl : Tendsto (bL m F) atTop (𝓝 l)) (hβ : SingularAt m F β) :
    SingularAt m (gL b F) (-(b * m) * β) := by
  have hβl : β = kapL m * l := singular_unique hβ (left_singular m hF.fsol hl)
  have hlog : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] 0) atTop := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h1 : Tendsto (fun x : ℝ => bL m F (-Real.log x) / ((if m = 0 then -Real.log x else 1 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (2 * m * β)) := by
    by_cases hm : m = 0
    · simp only [hm, ite_true, Nat.cast_zero, mul_zero, zero_mul]
      subst hm
      have h2 := (hl.comp hlog).mul ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hlog))
      rw [Complex.ofReal_zero, mul_zero] at h2
      refine h2.congr fun x => ?_
      simp only [Function.comp, div_eq_mul_inv, Complex.ofReal_inv]
    · simp only [ite_eq_right hm, Complex.ofReal_one, div_one]
      have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have : 2 * m * β = l := by rw [hβl, kapL, ite_eq_right hm]; field_simp
      rw [this]; exact hl.comp hlog
  have hS : Tendsto (fun x : ℝ => ((Real.sinh x / x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have a1 : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
    have a2 := (hasDerivAt_iff_tendsto_slope_zero.1 a1).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    refine ((Complex.continuous_ofReal.tendsto 1).comp a2).congr fun x => ?_
    simp [div_eq_inv_mul]
  have hC : Tendsto (fun x : ℝ => ((Real.cosh x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun x : ℝ => ((Real.cosh x : ℝ) : ℂ) := Complex.continuous_ofReal.comp Real.continuous_cosh
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hβ' := hβ
  unfold SingularAt at hβ'
  have h3 := (hβ'.const_mul (1 / 2 + (m : ℂ))).sub h1
  have h4 := (hC.mul hβ').const_mul (1 / 2 : ℂ)
  have key := ((hS.mul h3).sub h4).const_mul b
  unfold SingularAt
  refine (key.congr' ?_).trans_eq (by congr 1; ring)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  simp only [bL, neg_neg, Real.exp_log hx0]
  rw [Real.rpow_def_of_pos hx0]
  have e1 : Real.exp ((1 / 2 - m) * -Real.log x) = (Real.exp (Real.log x * (1 / 2 - m)))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  have e2 : Real.exp (-((1 / 2 + m) * -Real.log x)) = x * (Real.exp (Real.log x * (1 / 2 - m)))⁻¹ := by
    conv_rhs => rw [← Real.exp_log hx0]
    rw [Real.log_exp, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hP : ((Real.exp (Real.log x * (1 / 2 - m)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [e1, e2]
  simp only [gL, form, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  generalize Real.exp (Real.log x * (1 / 2 - m)) = P at *
  generalize (if m = 0 then -Real.log x else 1 : ℝ) = D
  generalize deriv F (x : ℂ) = F'
  generalize F (x : ℂ) = F₀
  generalize Real.sinh x = S
  generalize Real.cosh x = T
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]
  push_cast
  by_cases hD : (D : ℂ) = 0
  · simp [hD]
  · field_simp
    ring

/-! ### Infinity -/

theorem deriv_right (k : ℝ) (f : ℂ → ℂ) (t : ℝ) : ((Real.exp (-t) : ℝ) : ℂ) * deriv f t * (Real.exp (ph k t) : ℝ) =
    ((Real.exp (ps k t) / 4 : ℝ) : ℂ) * bR k f t - ((1 / 8 + (k + 1) / 2 * Real.exp (-t) : ℝ) : ℂ) * fR k f t := by
  unfold fR bR
  have e1 : Real.exp (ps k t) / 4 = Real.exp (-t) * (Real.exp (ph k t) * Real.exp (ph k t)) := by
    rw [← Real.exp_add (ph k t), ← two_mul, two_ph, Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num), Real.exp_neg]
    have := (Real.exp_pos t).ne'
    field_simp
  have hp : ((Real.exp (ph k t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hX : ((Real.exp t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [e1, Real.exp_neg, Real.exp_neg]
  generalize Real.exp (ph k t) = P at *
  generalize Real.exp t = X at *
  push_cast
  field_simp
  ring

/-- **The forced equation at infinity.** -/
theorem right_end (k : ℝ) {M : ℝ} (hM : 0 ≤ M) : ∃ a C : ℝ, 1 ≤ a ∧ 0 ≤ C ∧ ∀ (q h u : ℂ → ℂ) (A : ℝ), 0 ≤ A → RightRest k M q → FSol q h u →
    (∀ t : ℝ, a ≤ t → ‖h t‖ * Real.exp (ph k t) ≤ A * (2 * Real.exp (ps k t))) →
    (∀ t : ℝ, a ≤ t → ‖u t‖ * Real.exp (ph k t) ≤ C * (dat u a + A) * (2 * Real.exp (ps k t)) ∧
      ‖Complex.exp (-t) * deriv u t‖ * Real.exp (ph k t) ≤ C * (dat u a + A) * (2 * Real.exp (ps k t))) ∧
    ∃ l, Tendsto (bR k u) atTop (𝓝 l) ∧ ‖l‖ ≤ C * (dat u a + A) := by
  set M' := M + (k + 1) ^ 2 / 4 with hM'
  have hM'0 : 0 ≤ M' := by positivity
  have hev : ∀ᶠ t in atTop, (0 ≤ ps k t ∧ 0 ≤ Real.exp t / 8 + k) ∧ 1 ≤ t ∧ 16 * (1 + M') ≤ Real.exp t := by
    refine (((tendsto_ps k).eventually_ge_atTop 0).and ?_).and ((eventually_ge_atTop 1).and (Real.tendsto_exp_atTop.eventually_ge_atTop _))
    exact ((Real.tendsto_exp_atTop.atTop_div_const (show (0 : ℝ) < 8 by norm_num)).atTop_add tendsto_const_nhds).eventually_ge_atTop 0
  obtain ⟨a, ha⟩ := eventually_atTop.1 hev
  have ha1 : 1 ≤ a := (ha a le_rfl).2.1
  have hea := (ha a le_rfl).2.2
  have hE := Real.exp_pos a
  have h1 : 8 * Real.exp (-a) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hE]; linarith
  have h2 : M' * (8 * Real.exp (-a)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ hE]; linarith
  set K := Real.exp (ph k a) + Real.exp (-ph k a) * (1 + |Real.exp a / 8 + (k + 1) / 2|) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨a, (2 + |k + 1|) * (3 * K + 1), ha1, by positivity, fun q h u A hA hq hu hh => ?_⟩
  have hR : ∀ t, a ≤ t → ‖restR k q t‖ ≤ M' := by
    intro t ht
    have h3 : restR k q t = (q t - ((Real.exp t ^ 2 / 64 + k * Real.exp t / 8 : ℝ) : ℂ)) - (((k + 1) ^ 2 / 4 : ℝ) : ℂ) := by
      unfold restR; push_cast; ring
    rw [h3]
    refine (norm_sub_le _ _).trans (add_le_add (hq t (ha1.trans ht)) ?_)
    rw [Complex.norm_of_nonneg (by positivity)]
  have hp : ∀ t, a ≤ t → 0 < t := fun t ht => by linarith
  have hs := right_endSys k (a := a) fun t ht => (ha t ht).1
  obtain ⟨hb, l, hl, hl'⟩ := end_bound hs hM'0 hA (by norm_num) (fun t ht => (right_sys k hu (hp t ht)).1)
    (fun t ht => (right_sys k hu (hp t ht)).2) hR (fun t ht => by rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]; exact hh t ht) h1 h2
  have h3 := right_dat k u a
  rw [← hK] at h3
  set D := dat u a
  have hD : 0 ≤ D := dat_nonneg _ _
  set Ng := ‖fR k u a‖ + ‖bR k u a‖
  have hN0 : 0 ≤ Ng := by positivity
  have hKD : 0 ≤ K * D := by positivity
  have hk := abs_nonneg (k + 1)
  have k1 : 3 * Ng + A ≤ (3 * K + 1) * (D + A) := by nlinarith [mul_nonneg hK0 hA]
  have k0 : 0 ≤ (3 * K + 1) * (D + A) := by positivity
  have k2 : (3 * K + 1) * (D + A) ≤ (2 + |k + 1|) * (3 * K + 1) * (D + A) := by nlinarith [mul_nonneg hk k0]
  refine ⟨fun t ht => ?_, l, hl, by linarith⟩
  obtain ⟨b1, b2⟩ := hb t ht
  have hΦ := hs.one_le t ht
  set Φ := 2 * Real.exp (ps k t) with hΦd
  have hE := Real.exp_pos (ph k t)
  have b3 : ‖fR k u t‖ ≤ (3 * K + 1) * (D + A) * Φ := b2.trans (by gcongr)
  constructor
  · have e : ‖u t‖ * Real.exp (ph k t) = ‖fR k u t‖ := by rw [fR, norm_mul, Complex.norm_of_nonneg hE.le]
    rw [e]
    exact b3.trans (by gcongr)
  · have e := congrArg (‖·‖) (deriv_right k u t)
    rw [norm_mul _ ((Real.exp (ph k t) : ℝ) : ℂ), Complex.norm_of_nonneg hE.le] at e
    rw [show Complex.exp (-(t : ℂ)) = ((Real.exp (-t) : ℝ) : ℂ) by push_cast; rfl, e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs]
    have e5 : |1 / 8 + (k + 1) / 2 * Real.exp (-t)| ≤ 1 + |k + 1| := by
      have e6 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hp t ht])
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (show (0 : ℝ) < 1 / 8 by norm_num), abs_mul, abs_div, abs_of_pos (Real.exp_pos (-t)), abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have : |k + 1| / 2 * Real.exp (-t) ≤ |k + 1| / 2 * 1 := by gcongr
      linarith
    have e7 : Real.exp (ps k t) / 4 ≤ Φ := by rw [hΦd]; linarith [Real.exp_pos (ps k t)]
    calc _ ≤ Φ * ((3 * K + 1) * (D + A)) + (1 + |k + 1|) * ((3 * K + 1) * (D + A) * Φ) := by
          refine add_le_add (mul_le_mul e7 (by linarith) (norm_nonneg _) (by linarith)) (mul_le_mul e5 b3 (norm_nonneg _) (by positivity))
      _ = _ := by ring

/-- The growing coefficient of the correction. -/
theorem gR_grows (lam : ℝ) {q F : ℂ → ℂ} (hF : Sol q F) {γ b : ℂ} (hl : Tendsto (bR (lam / 2) F) atTop (𝓝 γ)) :
    GrowsLike lam 1 (gR b F) (b / 8 * γ) := by
  have hγ := right_growing lam hF.fsol hl
  set k := lam / 2 with hk
  have h0 : Tendsto (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) atTop (𝓝 0) := by
    exact ((Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero).trans_eq (by simp)
  unfold GrowsLike at hγ ⊢
  have key := ((hl.const_mul (1 / 4)).sub ((((h0.const_mul ((k + 1) / 2 : ℂ)).const_add (1 / 8)).sub (h0.const_mul (1 / 2))).mul hγ)).const_mul b
  refine (key.congr fun t => ?_).trans_eq (by congr 1; ring)
  have e1 : Real.exp (1 * Real.exp t / 8) * (1 * Real.exp t / 4) ^ ((k - 1) / 2) * Real.exp (ph k t) = Real.exp (ps k t) := by
    rw [Real.rpow_def_of_pos (by positivity), one_mul, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1; unfold ph ps; ring
  have h2 := deriv_right k F t
  rw [← e1, fR] at h2
  have hp : ((Real.exp (ph k t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hMo : ((Real.exp (1 * Real.exp t / 8) * (1 * Real.exp t / 4) ^ ((k - 1) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)).ne'
  simp only [gR, form]
  rw [show Complex.exp (-(t : ℂ)) = ((Real.exp (-t) : ℝ) : ℂ) by push_cast; rfl]
  rw [← hk]
  generalize Real.exp (1 * Real.exp t / 8) * (1 * Real.exp t / 4) ^ ((k - 1) / 2) = Mo at *
  generalize Real.exp (ph k t) = P at *
  generalize Real.exp (-t) = Y at *
  generalize bR k F t = B at *
  generalize deriv F t = F' at *
  generalize F t = F₀ at *
  have h3 : (Y : ℂ) * F' = Mo * B / 4 - (1 / 8 + (k + 1) / 2 * Y) * F₀ := by
    refine mul_right_cancel₀ hp ?_
    rw [h2]; push_cast; ring
  rw [show b * (Y : ℂ) * F' - -(b * Y) * F₀ / 2 = b * (Y * F' + Y * F₀ / 2) by ring, h3]
  field_simp
  ring

end HearingSpins.ExpEnd
