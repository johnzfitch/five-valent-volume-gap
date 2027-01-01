/-
"Hearing the Four Outer Spins" (`uniform_gap/growth/patterns/phase/inverse.tex`): Theorem 3.1, the exact length derivative, and the second
part of Proposition 4.1, the first order of a branch. The first part, the exchange of two pairings, is in `Exchange.lean`.
-/
import HearingSpins.PeriodRatio
import HearingSpins.PeriodBranch

namespace HearingSpins

open Complex Filter Topology Asymptotics PhaseRule

/-! ### FROZEN statements -/

/-- **Theorem 3.1** (the exact length derivative): `∂_L log R = 2 ∂_κ E` on a branch `E(κ, L)` of `Δ(E, e^(-L)) = 2 cos πκ` with `|exp πiκ| ≠ 1` and
`∂_E Δ ≠ 0`. The ratio exists, is unique and is not zero near the point. -/
theorem length_derivative {m : ℕ} {n lam : ℝ} {κ : ℂ} (hκ : κ.im ≠ 0) {L : ℝ} {E : ℂ → ℝ → ℂ}
    (hE : ContinuousAt (fun q : ℂ × ℝ => E q.1 q.2) (κ, L))
    (htr : ∀ᶠ q : ℂ × ℝ in 𝓝 (κ, L), periodTrace m n lam (Real.exp (-q.2)) (E q.1 q.2) = 2 * cos (Real.pi * q.1))
    (hne : deriv (periodTrace m n lam (Real.exp (-L))) (E κ L) ≠ 0) :
    ∃ (E' : ℂ) (R : ℝ → ℂ), HasDerivAt (fun z => E z L) E' κ ∧ R L ≠ 0 ∧ HasDerivAt R (2 * E' * R L) L ∧
      ∀ᶠ x in 𝓝 L, ∀ y, IsRatio m n lam (Real.exp (-x)) (E κ x) κ y ↔ y = R x :=
  Period.length hκ hE htr hne

/-- **Proposition 4.1**, second part: for `κ` that is not an integer there is a branch of `Δ(E, ρ) = 2 cos πκ` that starts at `κ² / 4`, and each such branch
is `κ² / 4 + t τ / (κ² - 1) + O(t²)`, `t = ρ / 4`, `τ = k (m + n) (m - n)`. -/
theorem energy_first_order (m n lam : ℝ) {κ : ℂ} (hκ : ∀ z : ℤ, κ ≠ z) :
    (∃ E : ℝ → ℂ, Tendsto E (𝓝[>] 0) (𝓝 (κ ^ 2 / 4)) ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), periodTrace m n lam ρ (E ρ) = 2 * cos (Real.pi * κ)) ∧
      ∀ E : ℝ → ℂ, Tendsto E (𝓝[>] 0) (𝓝 (κ ^ 2 / 4)) → (∀ᶠ ρ in 𝓝[>] (0 : ℝ), periodTrace m n lam ρ (E ρ) = 2 * cos (Real.pi * κ)) →
        (fun ρ => E ρ - κ ^ 2 / 4 - ρ / 4 * ((lam / 2 * (m + n) * (m - n) : ℝ) / (κ ^ 2 - 1))) =O[𝓝[>] 0] fun ρ => ρ ^ 2 :=
  ⟨Period.exists_branch m n lam hκ, fun _ hE htr => Period.first_order m n lam hκ hE htr⟩

end HearingSpins
