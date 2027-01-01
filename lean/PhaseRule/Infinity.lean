/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Lemma 2.1: the solution that decays at infinity, with
bounds that depend only on a bound for the bounded part of the coefficient. The variable is `w` with `v = e^w / 4`.
-/
import PhaseRule.InfinityLip

namespace PhaseRule

open Complex Filter Topology

/-! ### FROZEN definitions -/

/-- The factor `e^(v/2) v^((k+1)/2)`, `v = e^w / 4`, with the power that is positive for real `w`. -/
noncomputable def outFactor (k : ℝ) (w : ℂ) : ℂ := exp (exp w / 8 + (k + 1) / 2 * (w - Real.log 4))

/-- `U` solves `U'' = (v² / 4 + k v / 2 + q) U` for `Re w > x₀` and behaves like `e^(-v/2) v^(-(k+1)/2)` on the real axis. -/
def IsRecessive (k x₀ : ℝ) (q U : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ U {w | x₀ < w.re} ∧
    (∀ w : ℂ, x₀ < w.re → deriv (deriv U) w = (exp w ^ 2 / 64 + k * exp w / 8 + q w) * U w) ∧
    Tendsto (fun x : ℝ => U x * outFactor k x) atTop (𝓝 1)

/-- The bounded part of a coefficient: holomorphic and at most `M` for `Re w > x₀`. -/
def IsRest (x₀ M : ℝ) (q : ℂ → ℂ) : Prop := DifferentiableOn ℂ q {w | x₀ < w.re} ∧ ∀ w : ℂ, x₀ < w.re → ‖q w‖ ≤ M

/-! ### FROZEN statements -/

/-- **Lemma 2.1**, existence and uniqueness. -/
theorem recessive_exists (k : ℝ) {x₀ M : ℝ} {q : ℂ → ℂ} (hq : IsRest x₀ M q) :
    ∃ U, IsRecessive k x₀ q U ∧ ∀ U', IsRecessive k x₀ q U' → Set.EqOn U' U {w | x₀ < w.re} := by
  obtain ⟨U, hU, hb⟩ := InfinityAux.construct k hq.1 hq.2
  have hl := InfinityAux.tendsto_of_bound fun w h1 h2 => (hb w h1 h2).1
  exact ⟨U, ⟨hU.1, hU.2, hl⟩, fun U' h => InfinityAux.recessive_unique hq.1 hU ⟨h.1, h.2.1⟩ hl h.2.2⟩

/-- **Lemma 2.1**, the behaviour for `|Im w| ≤ π`, uniform in the rest. -/
theorem recessive_bound (k x₀ M : ℝ) : ∃ C X : ℝ, x₀ < X ∧ ∀ q U : ℂ → ℂ, IsRest x₀ M q → IsRecessive k x₀ q U →
    ∀ w : ℂ, X ≤ w.re → |w.im| ≤ Real.pi →
      ‖U w * outFactor k w - 1‖ ≤ C * Real.exp (-w.re) ∧ ‖deriv U w * outFactor k w + exp w / 8‖ ≤ C := by
  obtain ⟨C, h⟩ := InfinityAux.bound_main k x₀ M
  exact ⟨C, _, by linarith [(InfinityAux.start_spec k x₀ M).1], fun q U hq hU => h hq.1 hq.2 ⟨hU.1, hU.2.1⟩ hU.2.2⟩

/-- The decaying solution is a Lipschitz function of the rest. -/
theorem recessive_sub (k x₀ M : ℝ) : ∃ C X : ℝ, x₀ < X ∧ ∀ (q q' U U' : ℂ → ℂ) (δ : ℝ), IsRest x₀ M q → IsRest x₀ M q' →
    (∀ w : ℂ, x₀ < w.re → ‖q w - q' w‖ ≤ δ) → IsRecessive k x₀ q U → IsRecessive k x₀ q' U' →
      ∀ w : ℂ, X ≤ w.re → |w.im| ≤ Real.pi →
        ‖(U w - U' w) * outFactor k w‖ ≤ C * δ * Real.exp (-w.re) ∧ ‖(deriv U w - deriv U' w) * outFactor k w‖ ≤ C * δ := by
  obtain ⟨C, h⟩ := InfinityAux.sub_main k x₀ M
  exact ⟨C, _, by linarith [(InfinityAux.start_spec k x₀ M).1], fun q q' U U' δ hq hq' hδ hU hU' =>
    h hq.1 hq.2 hq'.1 hq'.2 hδ ⟨hU.1, hU.2.1⟩ hU.2.2 ⟨hU'.1, hU'.2.1⟩ hU'.2.2⟩

end PhaseRule
