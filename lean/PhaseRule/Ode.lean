/-
The linear equation `f'' = q f` with holomorphic `q` on a convex open set of the complex plane: existence, uniqueness, the Wronskian.
-/
import PhaseRule.OdeSeries

namespace PhaseRule

open Complex

/-! ### FROZEN statements -/

/-- Existence of the solution with given Cauchy data. -/
theorem ode_exists {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q Ω) {w₀ : ℂ} (h0 : w₀ ∈ Ω) (a b : ℂ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ (∀ w ∈ Ω, deriv (deriv f) w = q w * f w) ∧ f w₀ = a ∧ deriv f w₀ = b := by
  obtain ⟨f, g, h, ha, hb⟩ := OdeAux.system_exists hΩ hc hq h0 a b
  have hd : ∀ w ∈ Ω, deriv f w = g w := fun w hw => (h w hw).1.deriv
  refine ⟨f, fun w hw => (h w hw).1.differentiableAt.differentiableWithinAt, fun w hw => ?_, ha, (hd w₀ h0).trans hb⟩
  have : deriv f =ᶠ[nhds w] g := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) hd
  rw [this.deriv_eq, (h w hw).2.deriv]

/-- Uniqueness on an open connected set. -/
theorem ode_unique {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {q f g : ℂ → ℂ} (hq : DifferentiableOn ℂ q Ω)
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) (hf1 : ∀ w ∈ Ω, deriv (deriv f) w = q w * f w)
    (hg1 : ∀ w ∈ Ω, deriv (deriv g) w = q w * g w) {w₀ : ℂ} (h0 : w₀ ∈ Ω) (h1 : f w₀ = g w₀) (h2 : deriv f w₀ = deriv g w₀) :
    Set.EqOn f g Ω := by
  have hd : DifferentiableOn ℂ (fun w => f w - g w) Ω := hf.sub hg
  have hds : ∀ w ∈ Ω, deriv (fun w => f w - g w) w = deriv f w - deriv g w := fun w hw =>
    deriv_fun_sub (hf.differentiableAt (hΩ.mem_nhds hw)) (hg.differentiableAt (hΩ.mem_nhds hw))
  have hd1 : ∀ w ∈ Ω, deriv (deriv fun w => f w - g w) w = q w * (f w - g w) := by
    intro w hw
    have h3 : deriv (fun w => f w - g w) =ᶠ[nhds w] fun w => deriv f w - deriv g w := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) hds
    rw [h3.deriv_eq, ((OdeAux.system_of_ode hΩ hf hf1 hw).2.fun_sub (OdeAux.system_of_ode hΩ hg hg1 hw).2).deriv]
    ring
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ w₀ h0
  -- on a disc around `w₀` test the difference with the solution that has the data `0, 1` at the point `w`
  have hz : ∀ w ∈ Metric.ball w₀ r, f w - g w = 0 := by
    intro w hw
    obtain ⟨h, hh, hh1, hh2, hh3⟩ := ode_exists Metric.isOpen_ball (convex_ball w₀ r) (hq.mono hrΩ) hw 0 1
    have hW := OdeAux.wronskian Metric.isOpen_ball (convex_ball w₀ r).isPreconnected (hd.mono hrΩ) hh (fun z hz => hd1 z (hrΩ hz)) hh1 hw
      (Metric.mem_ball_self hr)
    rw [hds w₀ h0, hh2, hh3, h1, h2] at hW
    simpa using hW
  have hE := (hd.analyticOnNhd hΩ).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ))) hc h0
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds w₀ hr) hz)
  exact fun w hw => sub_eq_zero.1 (hE hw)

/-- The Wronskian of two solutions is constant on an open connected set. -/
theorem wronskian_const {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {q f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hg : DifferentiableOn ℂ g Ω) (hf1 : ∀ w ∈ Ω, deriv (deriv f) w = q w * f w) (hg1 : ∀ w ∈ Ω, deriv (deriv g) w = q w * g w) {w w' : ℂ}
    (hw : w ∈ Ω) (hw' : w' ∈ Ω) : f w * deriv g w - deriv f w * g w = f w' * deriv g w' - deriv f w' * g w' := by
  exact OdeAux.wronskian hΩ hc hf hg hf1 hg1 hw hw'

/-- Three solutions are linearly dependent: each solution is a combination of two solutions with a nonzero Wronskian. -/
theorem ode_combination {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {q f g h : ℂ → ℂ} (hq : DifferentiableOn ℂ q Ω)
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) (hh : DifferentiableOn ℂ h Ω) (hf1 : ∀ w ∈ Ω, deriv (deriv f) w = q w * f w)
    (hg1 : ∀ w ∈ Ω, deriv (deriv g) w = q w * g w) (hh1 : ∀ w ∈ Ω, deriv (deriv h) w = q w * h w) {w₀ : ℂ} (h0 : w₀ ∈ Ω)
    (hW : f w₀ * deriv g w₀ - deriv f w₀ * g w₀ ≠ 0) : ∃ a b : ℂ, ∀ w ∈ Ω, h w = a * f w + b * g w := by
  set W := f w₀ * deriv g w₀ - deriv f w₀ * g w₀
  set a := (h w₀ * deriv g w₀ - deriv h w₀ * g w₀) / W with ha
  set b := (f w₀ * deriv h w₀ - deriv f w₀ * h w₀) / W with hb
  have hk : ∀ w ∈ Ω, HasDerivAt (fun w => a * f w + b * g w) (a * deriv f w + b * deriv g w) w := fun w hw =>
    ((OdeAux.system_of_ode hΩ hf hf1 hw).1.const_mul a).fun_add ((OdeAux.system_of_ode hΩ hg hg1 hw).1.const_mul b)
  refine ⟨a, b, ode_unique hΩ hc hq hh (fun w hw => (hk w hw).differentiableAt.differentiableWithinAt) hh1 (fun w hw => ?_) h0 ?_ ?_⟩
  · have h3 : deriv (fun w => a * f w + b * g w) =ᶠ[nhds w] fun w => a * deriv f w + b * deriv g w :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun z hz => (hk z hz).deriv
    rw [h3.deriv_eq, (((OdeAux.system_of_ode hΩ hf hf1 hw).2.const_mul a).fun_add ((OdeAux.system_of_ode hΩ hg hg1 hw).2.const_mul b)).deriv]
    ring
  · have : W * h w₀ = W * (a * f w₀ + b * g w₀) := by
      rw [ha, hb]; field_simp; simp only [W]; ring
    exact mul_left_cancel₀ hW this
  · rw [(hk w₀ h0).deriv]
    have : W * deriv h w₀ = W * (a * deriv f w₀ + b * deriv g w₀) := by
      rw [ha, hb]; field_simp; simp only [W]; ring
    exact mul_left_cancel₀ hW this

end PhaseRule
