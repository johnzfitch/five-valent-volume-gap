/-
The two bounds for the decaying solution in terms of `U` and `U'`, and the Lipschitz bound in the rest `q`.
-/
import PhaseRule.InfinityExists

namespace PhaseRule.InfinityAux

open Complex Set Filter Topology

/-- `U'` in terms of `red` and `redD`. -/
theorem deriv_mul_fac (k : ℝ) (U : ℂ → ℂ) (w : ℂ) : deriv U w * fac k w = redD k U w - lam k w / 2 * red k U w := by
  simp only [redD, red]; ring

theorem norm_shift_half (k : ℝ) : ‖((k : ℂ) + 1) / 2‖ = |k + 1| / 2 := by
  rw [show ((k : ℂ) + 1) / 2 = (((k + 1) / 2 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs, abs_div, abs_two]

theorem bound_main (k x₀ M : ℝ) : ∃ C : ℝ, ∀ {q U : ℂ → ℂ}, DifferentiableOn ℂ q (Half x₀) → (∀ w ∈ Half x₀, ‖q w‖ ≤ M) → Sol k x₀ q U →
    Tendsto (fun x : ℝ => red k U x) atTop (𝓝 1) → ∀ w : ℂ, start k x₀ M ≤ w.re → |w.im| ≤ Real.pi →
      ‖red k U w - 1‖ ≤ C * Real.exp (-w.re) ∧ ‖deriv U w * fac k w + exp w / 8‖ ≤ C := by
  set C₁ := 1360 * big k M with hC₁
  have hC0 : 0 ≤ C₁ := mul_nonneg (by norm_num) (big_nonneg k M)
  refine ⟨2 * C₁ + |k + 1| * (1 + C₁), fun hq hb hU hl w hw hw' => ?_⟩
  obtain ⟨h1, h2⟩ := recessive_est hq hb hU hl hw hw'
  rename_i q U
  rw [← hC₁] at h1 h2
  have hk := abs_nonneg (k + 1)
  have he : Real.exp (-w.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [(start_spec k x₀ M).2.1])
  have h3 : Real.exp w.re * Real.exp (-w.re) = 1 := by rw [← Real.exp_add]; simp
  have hle : C₁ * Real.exp (-w.re) ≤ C₁ := mul_le_of_le_one_right hC0 he
  refine ⟨h1.trans (by gcongr; nlinarith), ?_⟩
  have h4 : deriv U w * fac k w + exp w / 8 = redD k U w - exp w / 8 * (red k U w - 1) - ((k : ℂ) + 1) / 2 * (red k U w - 1) - ((k : ℂ) + 1) / 2 := by
    rw [deriv_mul_fac, lam]; ring
  have h5 : ‖exp w / 8‖ = Real.exp w.re / 8 := by rw [norm_div, norm_exp]; norm_num
  have h6 : ‖exp w / 8 * (red k U w - 1)‖ ≤ C₁ / 8 := by
    rw [norm_mul, h5]
    calc _ ≤ Real.exp w.re / 8 * (C₁ * Real.exp (-w.re)) := by gcongr
      _ = C₁ / 8 * (Real.exp w.re * Real.exp (-w.re)) := by ring
      _ = _ := by rw [h3, mul_one]
  have h7 : ‖((k : ℂ) + 1) / 2 * (red k U w - 1)‖ ≤ |k + 1| / 2 * C₁ := by
    rw [norm_mul, norm_shift_half]
    gcongr
    exact h1.trans hle
  rw [h4]
  have h8 := norm_sub_le (redD k U w - exp w / 8 * (red k U w - 1) - ((k : ℂ) + 1) / 2 * (red k U w - 1)) (((k : ℂ) + 1) / 2)
  have h9 := norm_sub_le (redD k U w - exp w / 8 * (red k U w - 1)) (((k : ℂ) + 1) / 2 * (red k U w - 1))
  have h10 := norm_sub_le (redD k U w) (exp w / 8 * (red k U w - 1))
  rw [norm_shift_half] at h8
  nlinarith

/-- `x e^(-x)` tends to zero, in the form needed below. -/
theorem tendsto_small (C X : ℝ) : Tendsto (fun n : ℝ => C * Real.exp (-n) * (n - X + 4)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℝ => n * Real.exp (-n)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := (h1.const_mul C).add (tendsto_exp_neg.const_mul (C * (4 - X)))
  simp only [mul_zero, add_zero] at h2
  exact h2.congr fun n => by ring

/-- The difference of two decaying solutions, after the division. -/
theorem red_sub {k x₀ M δ : ℝ} {q q' U U' : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Half x₀)) (hb : ∀ w ∈ Half x₀, ‖q w‖ ≤ M)
    (hq' : DifferentiableOn ℂ q' (Half x₀)) (hb' : ∀ w ∈ Half x₀, ‖q' w‖ ≤ M) (hδ : ∀ w ∈ Half x₀, ‖q w - q' w‖ ≤ δ) (hU : Sol k x₀ q U)
    (hl : Tendsto (fun x : ℝ => red k U x) atTop (𝓝 1)) (hU' : Sol k x₀ q' U') (hl' : Tendsto (fun x : ℝ => red k U' x) atTop (𝓝 1))
    {w : ℂ} (hw : start k x₀ M ≤ w.re) (hw' : |w.im| ≤ Real.pi) :
    ‖red k U w - red k U' w‖ ≤ 1360 * (δ * (1 + 2 * (1360 * big k M))) * Real.exp (-w.re) ∧
      ‖redD k U w - redD k U' w‖ ≤ 1360 * (δ * (1 + 2 * (1360 * big k M))) * Real.exp (-w.re) := by
  obtain ⟨h1, h0, h2, h3⟩ := start_spec k x₀ M
  set C₁ := 1360 * big k M with hC₁
  have hC0 : 0 ≤ C₁ := mul_nonneg (by norm_num) (big_nonneg k M)
  have hO := isOpen_half x₀
  have hwh : w ∈ Half x₀ := show x₀ < w.re by linarith
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ w hwh)
  have est := fun (z : ℂ) (h : start k x₀ M ≤ z.re) (h' : |z.im| ≤ Real.pi) => recessive_est hq hb hU hl h h'
  have est' := fun (z : ℂ) (h : start k x₀ M ≤ z.re) (h' : |z.im| ≤ Real.pi) => recessive_est hq' hb' hU' hl' h h'
  rw [← hC₁] at est est'
  have hone : ∀ z : ℂ, start k x₀ M ≤ z.re → C₁ * Real.exp (-z.re) ≤ C₁ := fun z hz =>
    mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (by linarith))
  -- the estimate with the end point `n`
  have key : ∀ n : ℝ, w.re ≤ n → ‖red k U w - red k U' w‖ ≤ 5 * (2 * C₁ * Real.exp (-n) * (n - start k x₀ M + 4)) +
        1360 * (δ * (1 + 2 * C₁)) * Real.exp (-w.re) ∧
      ‖redD k U w - redD k U' w‖ ≤ 5 * (2 * C₁ * Real.exp (-n) * (n - start k x₀ M + 4)) + 1360 * (δ * (1 + 2 * C₁)) * Real.exp (-w.re) := by
    intro n hn
    have hXn := hw.trans hn
    have hqd : ∀ z ∈ Rect (start k x₀ M) n, HasDerivAt (fun z => q z - (k + 1) ^ 2 / 4) (deriv q z) z := fun z hz =>
      (hq.differentiableAt (hO.mem_nhds (rect_half hz).1)).hasDerivAt.sub_const _
    have hdiff : ∀ z ∈ Rect (start k x₀ M) n, HasDerivAt (fun z => q z - q' z) (deriv (fun z => q z - q' z) z) z := fun z hz =>
      ((hq.fun_sub hq').differentiableAt (hO.mem_nhds (rect_half hz).1)).hasDerivAt
    have hg : ∀ z ∈ Rect (start k x₀ M) n, ‖red k U' z‖ ≤ 1 + C₁ := fun z hz => by
      have h4 := norm_le_norm_add_norm_sub' (red k U' z) 1
      rw [norm_one] at h4
      linarith [(est' z hz.1 hz.2.2).1, hone z hz.1]
    have hgD : ∀ z ∈ Rect (start k x₀ M) n, ‖redD k U' z‖ ≤ C₁ := fun z hz => (est' z hz.1 hz.2.2).2.trans (hone z hz.1)
    have hn1 := est n (by simpa using hXn) (by simp [Real.pi_pos.le])
    have hn2 := est' n (by simpa using hXn) (by simp [Real.pi_pos.le])
    simp only [ofReal_re] at hn1 hn2
    refine apriori h2 h3 hXn (big_nonneg k M) (by positivity) (d := fun z => red k U z - red k U' z) (D := fun z => redD k U z - redD k U' z)
      (s := fun z => (q z - q' z) * red k U' z) (fun z hz => (hU.hasDerivAt_red (rect_half hz).1).fun_sub (hU'.hasDerivAt_red (rect_half hz).1))
      (fun z hz => ?_) hqd (fun z hz => (hdiff z hz).fun_mul (hU'.hasDerivAt_red (rect_half hz).1))
      (fun z hz => norm_shift (hb z (rect_half hz).1)) (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) ?_ ?_ ⟨hw, hn, hw'⟩
    · convert! (hU.hasDerivAt_redD (rect_half hz).1).fun_sub (hU'.hasDerivAt_redD (rect_half hz).1) using 1; ring
    · exact (norm_deriv_rest hq hb (rect_half hz).2).trans ((le_abs_self M).trans (by unfold big; linarith [show 0 ≤ (k + 1) ^ 2 / 4 by positivity]))
    · rw [norm_mul]
      exact mul_le_mul (hδ z (rect_half hz).1) ((hg z hz).trans (by linarith)) (norm_nonneg _) hδ0
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h5 := mul_le_mul (norm_deriv_rest (hq.fun_sub hq') hδ (rect_half hz).2) (hg z hz) (norm_nonneg _) hδ0
      have h6 := mul_le_mul (hδ z (rect_half hz).1) (hgD z hz) (norm_nonneg _) hδ0
      linarith
    · have h5 := norm_sub_le (red k U n - 1) (red k U' n - 1)
      rw [sub_sub_sub_cancel_right] at h5
      have h6 : 0 ≤ 2 * C₁ * Real.exp (-n) := by positivity
      have h7 : 1 ≤ n - start k x₀ M + 4 := by linarith
      nlinarith
    · have h5 := norm_sub_le (redD k U n) (redD k U' n)
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hlim := ((tendsto_small (2 * C₁) (start k x₀ M)).const_mul 5).add_const (1360 * (δ * (1 + 2 * C₁)) * Real.exp (-w.re))
  rw [mul_zero, zero_add] at hlim
  exact ⟨ge_of_tendsto hlim ((eventually_ge_atTop w.re).mono fun n hn => (key n hn).1),
    ge_of_tendsto hlim ((eventually_ge_atTop w.re).mono fun n hn => (key n hn).2)⟩

theorem sub_main (k x₀ M : ℝ) : ∃ C : ℝ, ∀ {q q' U U' : ℂ → ℂ} {δ : ℝ}, DifferentiableOn ℂ q (Half x₀) → (∀ w ∈ Half x₀, ‖q w‖ ≤ M) →
    DifferentiableOn ℂ q' (Half x₀) → (∀ w ∈ Half x₀, ‖q' w‖ ≤ M) → (∀ w ∈ Half x₀, ‖q w - q' w‖ ≤ δ) → Sol k x₀ q U →
    Tendsto (fun x : ℝ => red k U x) atTop (𝓝 1) → Sol k x₀ q' U' → Tendsto (fun x : ℝ => red k U' x) atTop (𝓝 1) →
    ∀ w : ℂ, start k x₀ M ≤ w.re → |w.im| ≤ Real.pi →
      ‖(U w - U' w) * fac k w‖ ≤ C * δ * Real.exp (-w.re) ∧ ‖(deriv U w - deriv U' w) * fac k w‖ ≤ C * δ := by
  set A := 1360 * (1 + 2 * (1360 * big k M)) with hA
  have hA0 : 0 ≤ A := by have := big_nonneg k M; positivity
  refine ⟨2 * A, fun {q q' U U' δ} hq hb hq' hb' hδ hU hl hU' hl' w hw hw' => ?_⟩
  obtain ⟨h1, h0, h2, h3⟩ := start_spec k x₀ M
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ w (show x₀ < w.re by linarith))
  obtain ⟨h4, h5⟩ := red_sub hq hb hq' hb' hδ hU hl hU' hl' hw hw'
  rw [show 1360 * (δ * (1 + 2 * (1360 * big k M))) = A * δ by rw [hA]; ring] at h4 h5
  have hAδ : 0 ≤ A * δ := mul_nonneg hA0 hδ0
  have he : Real.exp (-w.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  constructor
  · rw [show (U w - U' w) * fac k w = red k U w - red k U' w by simp only [red]; ring]
    refine h4.trans ?_
    gcongr
    linarith
  · have h6 : (deriv U w - deriv U' w) * fac k w = (redD k U w - redD k U' w) - lam k w / 2 * (red k U w - red k U' w) := by
      rw [sub_mul, deriv_mul_fac, deriv_mul_fac]; ring
    have h7 : ‖lam k w / 2‖ ≤ Real.exp w.re := by
      have h8 : lam k w / 2 = exp w / 8 + ((k : ℂ) + 1) / 2 := by rw [lam]; ring
      have h9 := norm_add_le (exp w / 8) (((k : ℂ) + 1) / 2)
      rw [norm_shift_half, norm_div, norm_exp] at h9
      norm_num at h9
      have h10 : Real.exp (start k x₀ M) ≤ Real.exp w.re := Real.exp_le_exp.2 hw
      rw [h8]
      linarith [Real.exp_pos w.re]
    have h8 : Real.exp w.re * Real.exp (-w.re) = 1 := by rw [← Real.exp_add]; simp
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    calc _ ≤ A * δ * Real.exp (-w.re) + Real.exp w.re * (A * δ * Real.exp (-w.re)) := by gcongr
      _ = A * δ * Real.exp (-w.re) + A * δ * (Real.exp w.re * Real.exp (-w.re)) := by ring
      _ ≤ _ := by rw [h8]; nlinarith

end PhaseRule.InfinityAux
