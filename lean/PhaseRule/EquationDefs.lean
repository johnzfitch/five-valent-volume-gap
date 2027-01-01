/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Sections 2 to 4: the definitions for the ordinary equation.
-/
import PhaseRule.Defs
import HalfStrip.DomainDefs

namespace PhaseRule

open Complex Filter Topology HalfStrip

/-! ### FROZEN definitions -/

/-- `P(cosh w) / 8`, display (6), with `ρ = c²` and `2k = λ`. -/
noncomputable def coeff (m n lam ρ : ℝ) (w : ℂ) : ℂ :=
  (lam * ρ * cosh w + ρ ^ 2 * cosh w ^ 2 / 2 - (1 - 4 * m ^ 2) / (cosh w - 1) - (4 * n ^ 2 - 1) / (cosh w + 1)) / 8

/-- `f` is a holomorphic solution of `f'' = (P(cosh w) / 8 + E) f` in the right half-plane. -/
def IsSol (m n lam ρ : ℝ) (E : ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f {w | 0 < w.re} ∧ ∀ w : ℂ, 0 < w.re → deriv (deriv f) w = (coeff m n lam ρ w + E) * f w

/-- The multiplier for the translation by `2πi`. -/
def HasMultiplier (μ : ℂ) (f : ℂ → ℂ) : Prop := ∀ w : ℂ, 0 < w.re → f (w + 2 * Real.pi * I) = μ * f w

/-- The coefficient of the singular solution at the corner `w = 0`: `x^(1/2 - m)` for `m ≥ 1` and `-x^(1/2) log x` for `m = 0`. -/
def SingularAt (m : ℕ) (f : ℂ → ℂ) (b : ℂ) : Prop :=
  Tendsto (fun x : ℝ => f x / (((if m = 0 then -Real.log x else 1) * x ^ (1 / 2 - (m : ℝ)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 b)

/-- The coefficient of the growing solution at infinity: `e^(v/2) v^((k-1)/2)` with `v = ρ e^x / 4`, `k = λ / 2`. -/
def GrowsLike (lam ρ : ℝ) (f : ℂ → ℂ) (B : ℂ) : Prop :=
  Tendsto (fun x : ℝ => f x / ((Real.exp (ρ * Real.exp x / 8) * (ρ * Real.exp x / 4) ^ ((lam / 2 - 1) / 2) : ℝ) : ℂ)) atTop (𝓝 B)

/-- `σ` is a singular value of the closed operator with the graph `G`: there is a pair `(F, g)` with `F ≠ 0` and `⟪ℒ x, g⟫ = σ² ⟪x, F⟫`. -/
def IsSingular (G : Submodule ℝ (H × H)) (σ : ℝ) : Prop :=
  ∃ q ∈ G, q.1 ≠ 0 ∧ ∀ p ∈ G, inner ℝ p.2 q.2 = σ ^ 2 * inner ℝ p.1 q.1

end PhaseRule
