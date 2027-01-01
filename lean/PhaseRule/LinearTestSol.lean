/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: solutions of `f'' = q f` on open sets,
their combinations, translations and reflections, and the Wronskian.
-/
import PhaseRule.EquationDefs
import PhaseRule.Ode

namespace PhaseRule.LinearTest

open Complex Filter Topology Set

/-- `f` is a holomorphic solution of `f'' = q f` on `Ω`. -/
def Sol (Ω : Set ℂ) (q f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f Ω ∧ ∀ w ∈ Ω, deriv (deriv f) w = q w * f w

/-- The Wronskian. -/
noncomputable def wr (f g : ℂ → ℂ) (w : ℂ) : ℂ := f w * deriv g w - deriv f w * g w

variable {Ω Ω' : Set ℂ} {q f g h : ℂ → ℂ}

theorem Sol.hasDerivAt (hf : Sol Ω q f) (hΩ : IsOpen Ω) {w : ℂ} (hw : w ∈ Ω) : HasDerivAt f (deriv f w) w :=
  (hf.1.differentiableAt (hΩ.mem_nhds hw)).hasDerivAt

theorem Sol.hasDerivAt' (hf : Sol Ω q f) (hΩ : IsOpen Ω) {w : ℂ} (hw : w ∈ Ω) : HasDerivAt (deriv f) (q w * f w) w := by
  have := ((hf.1.deriv hΩ).differentiableAt (hΩ.mem_nhds hw)).hasDerivAt
  rwa [hf.2 w hw] at this

/-- A pair of functions with the right derivatives is a solution. -/
theorem Sol.of_hasDerivAt (hΩ : IsOpen Ω) {f' : ℂ → ℂ} (h1 : ∀ w ∈ Ω, HasDerivAt f (f' w) w) (h2 : ∀ w ∈ Ω, HasDerivAt f' (q w * f w) w) :
    Sol Ω q f := by
  refine ⟨fun w hw => (h1 w hw).differentiableAt.differentiableWithinAt, fun w hw => ?_⟩
  have : deriv f =ᶠ[𝓝 w] f' := by
    filter_upwards [hΩ.mem_nhds hw] with z hz using (h1 z hz).deriv
  rw [this.deriv_eq, (h2 w hw).deriv]

theorem Sol.mono (hf : Sol Ω q f) (h : Ω' ⊆ Ω) : Sol Ω' q f := ⟨hf.1.mono h, fun w hw => hf.2 w (h hw)⟩

theorem Sol.congr_coeff {q' : ℂ → ℂ} (hf : Sol Ω q f) (h : ∀ w ∈ Ω, q w = q' w) : Sol Ω q' f :=
  ⟨hf.1, fun w hw => by rw [hf.2 w hw, h w hw]⟩

theorem deriv_eqOn (hΩ : IsOpen Ω) (h : EqOn f g Ω) : EqOn (deriv f) (deriv g) Ω := fun _ hw =>
  (h.eventuallyEq_of_mem (hΩ.mem_nhds hw)).deriv_eq

theorem Sol.congr (hf : Sol Ω q f) (hΩ : IsOpen Ω) (h : EqOn g f Ω) : Sol Ω q g :=
  ⟨hf.1.congr h, fun w hw => by rw [deriv_eqOn hΩ (deriv_eqOn hΩ h) hw, hf.2 w hw, h hw]⟩

theorem Sol.deriv_comb (hf : Sol Ω q f) (hg : Sol Ω q g) (hΩ : IsOpen Ω) (a b : ℂ) {w : ℂ} (hw : w ∈ Ω) :
    deriv (fun w => a * f w + b * g w) w = a * deriv f w + b * deriv g w :=
  (((hf.hasDerivAt hΩ hw).const_mul a).add ((hg.hasDerivAt hΩ hw).const_mul b)).deriv

theorem Sol.comb (hf : Sol Ω q f) (hg : Sol Ω q g) (hΩ : IsOpen Ω) (a b : ℂ) : Sol Ω q fun w => a * f w + b * g w := by
  refine Sol.of_hasDerivAt hΩ (f' := fun w => a * deriv f w + b * deriv g w)
    (fun w hw => ((hf.hasDerivAt hΩ hw).const_mul a).add ((hg.hasDerivAt hΩ hw).const_mul b)) fun w hw => ?_
  convert ((hf.hasDerivAt' hΩ hw).const_mul a).add ((hg.hasDerivAt' hΩ hw).const_mul b) using 1
  ring

theorem Sol.shift (hf : Sol Ω q f) (c : ℂ) : Sol {w | w + c ∈ Ω} (fun w => q (w + c)) fun w => f (w + c) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · exact DifferentiableWithinAt.comp (t := Ω) w (hf.1 (w + c) hw) (by fun_prop) fun _ h => h
  · have : deriv (fun w => f (w + c)) = fun w => deriv f (w + c) := funext fun w => deriv_comp_add_const ..
    rw [this, deriv_comp_add_const]
    exact hf.2 _ hw

theorem Sol.neg (hf : Sol Ω q f) : Sol {w | -w ∈ Ω} (fun w => q (-w)) fun w => f (-w) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · exact DifferentiableWithinAt.comp (t := Ω) w (hf.1 (-w) hw) (by fun_prop) fun _ h => h
  · have : deriv (fun w => f (-w)) = fun w => -deriv f (-w) := funext fun w => deriv_comp_neg ..
    rw [this]
    have h2 : deriv (fun w => -deriv f (-w)) w = -deriv (fun w => deriv f (-w)) w := deriv.fun_neg
    rw [h2, deriv_comp_neg, neg_neg]
    exact hf.2 _ hw

theorem Sol.eqOn (hf : Sol Ω q f) (hg : Sol Ω q g) (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hq : DifferentiableOn ℂ q Ω) {w₀ : ℂ}
    (h0 : w₀ ∈ Ω) (h1 : f w₀ = g w₀) (h2 : deriv f w₀ = deriv g w₀) : EqOn f g Ω :=
  ode_unique hΩ hc hq hf.1 hg.1 hf.2 hg.2 h0 h1 h2

/-- Two solutions that agree on an open part agree. -/
theorem Sol.eqOn_of_open (hf : Sol Ω q f) (hg : Sol Ω q g) (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hq : DifferentiableOn ℂ q Ω)
    (hΩ' : IsOpen Ω') (hs : Ω' ⊆ Ω) (hne : Ω'.Nonempty) (h : EqOn f g Ω') : EqOn f g Ω := by
  obtain ⟨w, hw⟩ := hne
  exact hf.eqOn hg hΩ hc hq (hs hw) (h hw) (deriv_eqOn hΩ' h hw)

theorem Sol.wr_const (hf : Sol Ω q f) (hg : Sol Ω q g) (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {w w' : ℂ} (hw : w ∈ Ω) (hw' : w' ∈ Ω) :
    wr f g w = wr f g w' :=
  wronskian_const hΩ hc hf.1 hg.1 hf.2 hg.2 hw hw'

/-- A vanishing Wronskian makes the solutions proportional. -/
theorem Sol.prop_of_wr (hf : Sol Ω q f) (hg : Sol Ω q g) (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hq : DifferentiableOn ℂ q Ω) {w₀ : ℂ}
    (h0 : w₀ ∈ Ω) (hne : g w₀ ≠ 0) (hW : wr f g w₀ = 0) : EqOn f (fun w => f w₀ / g w₀ * g w) Ω := by
  have h1 := hg.comb hg hΩ (f w₀ / g w₀) 0
  have h2 := hf.eqOn h1 hΩ hc hq h0 (by field_simp; ring) (by
    rw [hg.deriv_comb hg hΩ _ _ h0]
    unfold wr at hW
    field_simp
    linear_combination -hW)
  exact fun w hw => by simpa using h2 hw

/-- Three solutions, two of them with a nonzero Wronskian. -/
theorem Sol.exists_comb (hf : Sol Ω q f) (hg : Sol Ω q g) (hh : Sol Ω q h) (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hq : DifferentiableOn ℂ q Ω) {w₀ : ℂ} (h0 : w₀ ∈ Ω) (hW : wr f g w₀ ≠ 0) : ∃ a b : ℂ, EqOn h (fun w => a * f w + b * g w) Ω := by
  obtain ⟨a, b, h⟩ := ode_combination hΩ hc hq hf.1 hg.1 hh.1 hf.2 hg.2 hh.2 h0 hW
  exact ⟨a, b, h⟩

/-- The Wronskian of two combinations. -/
theorem wr_comb {u v : ℂ → ℂ} (hf : Sol Ω q f) (hg : Sol Ω q g) (hΩ : IsOpen Ω) {a b a' b' : ℂ}
    (hu : EqOn u (fun w => a * f w + b * g w) Ω) (hv : EqOn v (fun w => a' * f w + b' * g w) Ω) {w : ℂ} (hw : w ∈ Ω) :
    wr u v w = (a * b' - b * a') * wr f g w := by
  unfold wr
  rw [deriv_eqOn hΩ hu hw, deriv_eqOn hΩ hv hw, hf.deriv_comb hg hΩ _ _ hw, hf.deriv_comb hg hΩ _ _ hw, hu hw, hv hw]
  ring

/-- Coefficients with respect to independent solutions are unique. -/
theorem comb_unique (hf : Sol Ω q f) (hg : Sol Ω q g) (hΩ : IsOpen Ω) {a b a' b' : ℂ} {w : ℂ} (hw : w ∈ Ω) (hW : wr f g w ≠ 0)
    (h : EqOn (fun w => a * f w + b * g w) (fun w => a' * f w + b' * g w) Ω) : a = a' ∧ b = b' := by
  have h1 := h hw
  have h2 := deriv_eqOn hΩ h hw
  rw [hf.deriv_comb hg hΩ _ _ hw, hf.deriv_comb hg hΩ _ _ hw] at h2
  simp only at h1
  unfold wr at hW
  constructor
  · refine mul_right_cancel₀ hW ?_
    linear_combination deriv g w * h1 - g w * h2
  · refine mul_right_cancel₀ hW ?_
    linear_combination f w * h2 - deriv f w * h1

end PhaseRule.LinearTest
