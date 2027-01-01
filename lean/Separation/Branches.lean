/-
"Completeness of Separation" (`uniform_gap/growth/patterns/phase/complete.tex`), Theorem 1.1, second part: the global branches of the levels.
-/
import Separation.Main
import Separation.Open

namespace Separation

open HalfStrip PhaseRule FreeEnd

/-! ### FROZEN statement -/

variable {m dn : ℕ} {lam : ℤ}

/-- **Theorem 1.1**, second part: the positive levels have global real analytic branches in `L = log (1 / c²)`, one for each record of the phase rule, with the multiplicities of the
singular spaces, and each branch has the phase expansion of its record as `L → ∞`. -/
theorem global_branches (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ e : ℕ × ℕ → ℝ → ℝ, (∀ q, IsRecord dn q → AnalyticOnNhd ℝ (e q) Set.univ ∧ ∀ L, 0 < e q L) ∧
      (∀ L σ : ℝ, 0 < σ → {q | IsRecord dn q ∧ e q L = σ}.Finite ∧
        Module.finrank ℝ (singularSpace (stripGraph m (dn / 2) lam (Real.exp (-L / 2)) (Even dn)) σ) = {q | IsRecord dn q ∧ e q L = σ}.ncard) ∧
      ∀ q, IsRecord dn q → ∃ (N : ℕ) (C L₀ : ℝ), ∀ L ≥ L₀, ∃ y, IsApprox m dn lam L q y ∧ |e q L - y| ≤ C * L ^ N * Real.exp (-L) := by
  exact Open.global_branches hpar hmn

end Separation
