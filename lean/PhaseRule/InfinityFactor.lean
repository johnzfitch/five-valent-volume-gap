/-
The solutions of `U'' = (v² / 4 + k v / 2 + q) U`, `v = e^w / 4`, after division by `e^(-v/2) v^(-(k+1)/2)`.
-/
import PhaseRule.Ode
import PhaseRule.InfinityEst

namespace PhaseRule.InfinityAux

open Complex Set Filter Topology

/-- The half-plane `Re w > x₀`. -/
def Half (x₀ : ℝ) : Set ℂ := {w | x₀ < w.re}

theorem isOpen_half (x₀ : ℝ) : IsOpen (Half x₀) := isOpen_lt continuous_const continuous_re

theorem convex_half (x₀ : ℝ) : Convex ℝ (Half x₀) := convex_halfSpace_re_gt x₀

/-- The coefficient of the equation. -/
noncomputable def coef (k : ℝ) (q : ℂ → ℂ) (w : ℂ) : ℂ := exp w ^ 2 / 64 + k * exp w / 8 + q w

/-- The solutions on the half-plane. -/
def Sol (k x₀ : ℝ) (q U : ℂ → ℂ) : Prop := DifferentiableOn ℂ U (Half x₀) ∧ ∀ w ∈ Half x₀, deriv (deriv U) w = coef k q w * U w

/-- The factor `e^(v/2) v^((k+1)/2)`. -/
noncomputable def fac (k : ℝ) (w : ℂ) : ℂ := exp (exp w / 8 + (k + 1) / 2 * (w - Real.log 4))

/-- The solution after the division. -/
noncomputable def red (k : ℝ) (U : ℂ → ℂ) (w : ℂ) : ℂ := U w * fac k w

/-- The derivative of `red`. -/
noncomputable def redD (k : ℝ) (U : ℂ → ℂ) (w : ℂ) : ℂ := (deriv U w + lam k w / 2 * U w) * fac k w

theorem fac_ne (k : ℝ) (w : ℂ) : fac k w ≠ 0 := exp_ne_zero _

theorem hasDerivAt_fac (k : ℝ) (w : ℂ) : HasDerivAt (fac k) (lam k w / 2 * fac k w) w := by
  have h := (((hasDerivAt_exp w).div_const 8).fun_add (((hasDerivAt_id w).sub_const ((Real.log 4 : ℝ) : ℂ)).const_mul (((k : ℂ) + 1) / 2))).cexp
  convert! h using 1
  simp only [lam, fac, id]; ring

theorem differentiableOn_coef {k x₀ : ℝ} {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Half x₀)) : DifferentiableOn ℂ (coef k q) (Half x₀) := by
  unfold coef
  fun_prop

theorem Sol.hasDerivAt_red {k x₀ : ℝ} {q U : ℂ → ℂ} (h : Sol k x₀ q U) {w : ℂ} (hw : w ∈ Half x₀) : HasDerivAt (red k U) (redD k U w) w := by
  have h1 := (OdeAux.system_of_ode (isOpen_half x₀) h.1 h.2 hw).1
  convert! h1.fun_mul (hasDerivAt_fac k w) using 1
  simp only [redD]; ring

theorem Sol.hasDerivAt_redD {k x₀ : ℝ} {q U : ℂ → ℂ} (h : Sol k x₀ q U) {w : ℂ} (hw : w ∈ Half x₀) :
    HasDerivAt (redD k U) (lam k w * redD k U w + (q w - (k + 1) ^ 2 / 4) * red k U w) w := by
  obtain ⟨h1, h2⟩ := OdeAux.system_of_ode (isOpen_half x₀) h.1 h.2 hw
  convert! (h2.fun_add (((hasDerivAt_lam k w).div_const 2).fun_mul h1)).fun_mul (hasDerivAt_fac k w) using 1
  simp only [redD, red, coef, lam]; ring

/-- Combinations of solutions. -/
theorem Sol.comb {k x₀ : ℝ} {q f g : ℂ → ℂ} (hf : Sol k x₀ q f) (hg : Sol k x₀ q g) (a b : ℂ) :
    Sol k x₀ q (fun w => a * f w + b * g w) ∧ ∀ w ∈ Half x₀, deriv (fun w => a * f w + b * g w) w = a * deriv f w + b * deriv g w := by
  have hO := isOpen_half x₀
  have hk : ∀ w ∈ Half x₀, HasDerivAt (fun w => a * f w + b * g w) (a * deriv f w + b * deriv g w) w := fun w hw =>
    ((OdeAux.system_of_ode hO hf.1 hf.2 hw).1.const_mul a).fun_add ((OdeAux.system_of_ode hO hg.1 hg.2 hw).1.const_mul b)
  refine ⟨⟨fun w hw => (hk w hw).differentiableAt.differentiableWithinAt, fun w hw => ?_⟩, fun w hw => (hk w hw).deriv⟩
  have h3 : deriv (fun w => a * f w + b * g w) =ᶠ[𝓝 w] fun w => a * deriv f w + b * deriv g w :=
    eventuallyEq_of_mem (hO.mem_nhds hw) fun z hz => (hk z hz).deriv
  rw [h3.deriv_eq, (((OdeAux.system_of_ode hO hf.1 hf.2 hw).2.const_mul a).fun_add ((OdeAux.system_of_ode hO hg.1 hg.2 hw).2.const_mul b)).deriv]
  ring

theorem red_comb (k : ℝ) (f g : ℂ → ℂ) (a b w : ℂ) : red k (fun w => a * f w + b * g w) w = a * red k f w + b * red k g w := by
  simp only [red]; ring

theorem Sol.redD_comb {k x₀ : ℝ} {q f g : ℂ → ℂ} (hf : Sol k x₀ q f) (hg : Sol k x₀ q g) (a b : ℂ) {w : ℂ} (hw : w ∈ Half x₀) :
    redD k (fun w => a * f w + b * g w) w = a * redD k f w + b * redD k g w := by
  simp only [redD, (hf.comb hg a b).2 w hw]; ring

/-- Existence with prescribed values of `red` and `redD`. -/
theorem exists_sol {k x₀ : ℝ} {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Half x₀)) {w₀ : ℂ} (h0 : w₀ ∈ Half x₀) (a b : ℂ) :
    ∃ U, Sol k x₀ q U ∧ red k U w₀ = a ∧ redD k U w₀ = b := by
  obtain ⟨U, h1, h2, h3, h4⟩ := ode_exists (isOpen_half x₀) (convex_half x₀) (differentiableOn_coef (k := k) hq) h0 (a / fac k w₀)
    (b / fac k w₀ - lam k w₀ / 2 * (a / fac k w₀))
  have := fac_ne k w₀
  refine ⟨U, ⟨h1, h2⟩, ?_, ?_⟩
  · rw [red, h3]; field_simp
  · rw [redD, h3, h4]; field_simp; ring

/-- Uniqueness with prescribed values of `red` and `redD`. -/
theorem Sol.eqOn {k x₀ : ℝ} {q f g : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Half x₀)) (hf : Sol k x₀ q f) (hg : Sol k x₀ q g) {w₀ : ℂ}
    (h0 : w₀ ∈ Half x₀) (h1 : red k f w₀ = red k g w₀) (h2 : redD k f w₀ = redD k g w₀) : EqOn f g (Half x₀) := by
  have h3 : f w₀ = g w₀ := mul_right_cancel₀ (fac_ne k w₀) h1
  have h4 := mul_right_cancel₀ (fac_ne k w₀) h2
  rw [h3] at h4
  exact ode_unique (isOpen_half x₀) (convex_half x₀).isPreconnected (differentiableOn_coef (k := k) hq) hf.1 hg.1 hf.2 hg.2 h0 h3 (add_right_cancel h4)

theorem red_congr {k x₀ : ℝ} {f g : ℂ → ℂ} (h : EqOn f g (Half x₀)) {w : ℂ} (hw : w ∈ Half x₀) : red k f w = red k g w := by
  simp only [red, h hw]

theorem redD_congr {k x₀ : ℝ} {f g : ℂ → ℂ} (h : EqOn f g (Half x₀)) {w : ℂ} (hw : w ∈ Half x₀) : redD k f w = redD k g w := by
  have h1 : f =ᶠ[𝓝 w] g := eventuallyEq_of_mem ((isOpen_half x₀).mem_nhds hw) h
  rw [redD, redD, h1.deriv_eq, h hw]

/-- The derivative of a bounded function on a smaller half-plane. -/
theorem norm_deriv_rest {x₀ M : ℝ} {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Half x₀)) (hb : ∀ w ∈ Half x₀, ‖q w‖ ≤ M) {w : ℂ}
    (hw : x₀ + 2 ≤ w.re) : ‖deriv q w‖ ≤ M := by
  have hs : Metric.closedBall w 1 ⊆ Half x₀ := by
    intro z hz
    have h1 := (abs_le.1 ((abs_re_le_norm (z - w)).trans (by simpa [dist_eq_norm] using hz))).1
    rw [sub_re] at h1
    change x₀ < z.re
    linarith
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1) one_pos ((hq.mono (by rwa [closure_ball _ one_ne_zero])).diffContOnCl)
    (fun z hz => hb z (hs (Metric.sphere_subset_closedBall hz)))
  simpa using this

/-- The bound for `q - (k+1)²/4`. -/
noncomputable def big (k M : ℝ) : ℝ := |M| + (k + 1) ^ 2 / 4

theorem big_nonneg (k M : ℝ) : 0 ≤ big k M := by unfold big; positivity

theorem norm_shift {k M : ℝ} {z : ℂ} (h : ‖z‖ ≤ M) : ‖z - (k + 1) ^ 2 / 4‖ ≤ big k M := by
  have h2 : ‖((k : ℂ) + 1) ^ 2 / 4‖ = (k + 1) ^ 2 / 4 := by
    rw [show ((k : ℂ) + 1) ^ 2 / 4 = (((k + 1) ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by positivity)]
  have h3 := norm_sub_le z (((k : ℂ) + 1) ^ 2 / 4)
  rw [h2] at h3
  exact h3.trans (add_le_add (h.trans (le_abs_self M)) le_rfl)

/-- The left end of the region where the estimates hold. -/
noncomputable def start (k x₀ M : ℝ) : ℝ := |x₀| + 2 + 8 * |k + 1| + 1632 * big k M

theorem start_spec (k x₀ M : ℝ) : x₀ + 2 ≤ start k x₀ M ∧ 0 ≤ start k x₀ M ∧ 8 * |k + 1| ≤ Real.exp (start k x₀ M) ∧
    1632 * big k M ≤ Real.exp (start k x₀ M) := by
  have h1 := big_nonneg k M
  have h2 := Real.add_one_le_exp (start k x₀ M)
  have h3 := le_abs_self x₀
  have h4 := abs_nonneg x₀
  have h5 := abs_nonneg (k + 1)
  unfold start at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end PhaseRule.InfinityAux
