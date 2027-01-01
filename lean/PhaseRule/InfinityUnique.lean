/-
Uniqueness of the decaying solution. If the Wronskian `W` of two such solutions is not zero, then `U₂ / (W U₁)` has a limit and the
derivative `1 / U₁²`, whose real part is at least `1/2` for large real `w`.
-/
import PhaseRule.InfinityFactor

namespace PhaseRule.InfinityAux

open Complex Set Filter Topology

/-- The factor is real and at least one on the real axis for large `w`. -/
theorem fac_real (k : ℝ) {x : ℝ} (hx : 16 * |k + 1| + 2 ≤ x) : ∃ p : ℝ, 1 ≤ p ∧ fac k x = p := by
  refine ⟨Real.exp (Real.exp x / 8 + (k + 1) / 2 * (x - Real.log 4)), Real.one_le_exp ?_, by simp [fac]⟩
  have hk := abs_nonneg (k + 1)
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x by linarith)
  have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h3 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have h4 : -(|k + 1| * x) ≤ (k + 1) * (x - Real.log 4) := by
    have h5 : |(k + 1) * (x - Real.log 4)| ≤ |k + 1| * x := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ x - Real.log 4 by linarith)]
      gcongr; linarith
    exact (abs_le.1 h5).1
  nlinarith

theorem real_mem_half {x₀ x : ℝ} (h : x₀ < x) : (x : ℂ) ∈ Half x₀ := by simpa [Half] using h

/-- Two solutions with the same limit are equal. -/
theorem recessive_unique {k x₀ : ℝ} {q f g : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Half x₀)) (hf : Sol k x₀ q f) (hg : Sol k x₀ q g)
    (lf : Tendsto (fun x : ℝ => red k f x) atTop (𝓝 1)) (lg : Tendsto (fun x : ℝ => red k g x) atTop (𝓝 1)) : EqOn g f (Half x₀) := by
  have hO := isOpen_half x₀
  have lf2 : Tendsto (fun x : ℝ => ((red k f x ^ 2)⁻¹).re) atTop (𝓝 1) := by
    have := (continuous_re.tendsto _).comp ((lf.pow 2).inv₀ (by simp))
    rw [one_pow, inv_one, one_re] at this
    exact this
  obtain ⟨Y, hY⟩ := eventually_atTop.1 ((lf2.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).and
    ((lf.eventually_ne one_ne_zero).and (eventually_ge_atTop (max (x₀ + 1) (16 * |k + 1| + 2)))))
  have hYx : ∀ x : ℝ, Y ≤ x → (x : ℂ) ∈ Half x₀ := fun x hx => real_mem_half (by linarith [le_max_left (x₀ + 1) (16 * |k + 1| + 2), (hY x hx).2.2])
  have hf0 : ∀ x : ℝ, Y ≤ x → f x ≠ 0 := fun x hx h0 => (hY x hx).2.1 (by simp [red, h0])
  have hYm := hYx Y le_rfl
  set W := f Y * deriv g Y - deriv f Y * g Y with hW
  have hWx : ∀ x : ℝ, Y ≤ x → f x * deriv g x - deriv f x * g x = W := fun x hx =>
    wronskian_const hO (convex_half x₀).isPreconnected hf.1 hg.1 hf.2 hg.2 (hYx x hx) hYm
  by_cases h0 : W = 0
  · -- `g = a f`, and the limits give `a = 1`
    have hfY := hf0 Y le_rfl
    set a := g Y / f Y with ha
    have hc := hf.comb hf a 0
    have hE : EqOn g (fun w => a * f w + 0 * f w) (Half x₀) := by
      refine ode_unique hO (convex_half x₀).isPreconnected (differentiableOn_coef (k := k) hq) hg.1 hc.1.1 hg.2 hc.1.2 hYm ?_ ?_
      · rw [ha]; field_simp; ring
      · rw [hc.2 _ hYm, ha]; field_simp; linear_combination hW.symm.trans h0
    have h1 : Tendsto (fun x : ℝ => red k g x) atTop (𝓝 (a * 1)) := by
      refine (lf.const_mul a).congr' ?_
      filter_upwards [eventually_ge_atTop Y] with x hx
      simp only [red, hE (hYx x hx)]; ring
    have h2 : a = 1 := by simpa using tendsto_nhds_unique h1 lg
    intro w hw
    rw [hE hw, h2]; ring
  · exfalso
    have hd : ∀ x : ℝ, Y ≤ x → HasDerivAt (fun x : ℝ => (g x / (f x * W)).re) ((f x ^ 2)⁻¹).re x := by
      intro x hx
      have h1 := (OdeAux.system_of_ode hO hf.1 hf.2 (hYx x hx)).1
      have h2 := (OdeAux.system_of_ode hO hg.1 hg.2 (hYx x hx)).1
      have h3 := hf0 x hx
      have h4 : HasDerivAt (fun z : ℂ => g z / (f z * W)) ((f x ^ 2)⁻¹) (x : ℂ) := by
        convert! h2.fun_div (h1.mul_const W) (mul_ne_zero h3 h0) using 1
        rw [eq_div_iff (pow_ne_zero 2 (mul_ne_zero h3 h0))]
        field_simp
        linear_combination -hWx x hx
      exact h4.real_of_complex
    have hge : ∀ x : ℝ, Y ≤ x → 1 / 2 ≤ ((f x ^ 2)⁻¹).re := by
      intro x hx
      obtain ⟨p, hp, hpx⟩ := fac_real k ((le_max_right (x₀ + 1) _).trans (hY x hx).2.2)
      have h1 : (f x ^ 2)⁻¹ = ((p ^ 2 : ℝ) : ℂ) * (red k f x ^ 2)⁻¹ := by
        have h2 : (p : ℂ) ≠ 0 := by rw [← hpx]; exact fac_ne k x
        have h3 := hf0 x hx
        rw [red, hpx]; push_cast; field_simp
      rw [h1, re_ofReal_mul]
      have h4 := (hY x hx).1
      nlinarith [one_le_pow₀ hp (n := 2)]
    have hstep : ∀ x : ℝ, Y ≤ x → 1 / 2 ≤ (g (x + 1 : ℝ) / (f (x + 1 : ℝ) * W)).re - (g x / (f x * W)).re := by
      intro x hx
      have h1 := (convex_Icc x (x + 1)).mul_sub_le_image_sub_of_le_deriv (f := fun x : ℝ => (g x / (f x * W)).re) (C := 1 / 2)
        (fun y hy => (hd y (hx.trans hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (hx.trans (interior_subset hy).1)).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [(hd y (hx.trans (interior_subset hy).1)).deriv]; exact hge y (hx.trans (interior_subset hy).1))
        x (left_mem_Icc.2 (by linarith)) (x + 1) (right_mem_Icc.2 (by linarith)) (by linarith)
      simpa using h1
    have hl : Tendsto (fun x : ℝ => (g x / (f x * W)).re) atTop (𝓝 ((1 / (1 * W) : ℂ)).re) := by
      refine (continuous_re.tendsto _).comp ((lg.div (lf.mul_const W) (by simpa using h0)).congr' ?_)
      filter_upwards with x
      have := fac_ne k x
      simp only [red, Pi.div_apply]; field_simp
    have h1 := (hl.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).sub hl
    have h2 := ge_of_tendsto h1 (b := 1 / 2) (by filter_upwards [eventually_ge_atTop Y] with x hx; exact hstep x hx)
    norm_num at h2

end PhaseRule.InfinityAux
