/-
The last step for `global_branches`: the three facts about the joint pairs of the long strips, the growth of the branches, and the theorem for the copies of the definitions in `Copy.lean`.
The file kept its name from the time when a part was open; nothing is open now.
-/
import Separation.GroMain
import Separation.GroMany

namespace Separation.Open

open Filter Separation.Assemble

variable {m dn : ℕ} {lam : ℤ}

/-- The facts about the joint pairs of the long strips. -/
theorem facts (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) : Lab.Facts m dn lam :=
  ⟨Win.has_label hpar, fun K hK R hR => Win.one_pair hpar K hK R hR, Weak.many hpar hmn⟩

/-- No branch escapes: `L σ(L)` is bounded on each branch. -/
theorem growth (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (e : ℝ → ℝ) (he : ∀ L, Global.Is (mult m dn lam) e L) : ∃ M, ∀ᶠ L in atTop, L * e L ≤ M :=
  Lab.growth_of hpar hmn (facts hpar hmn) e he

/-- The statement of `global_branches` in `Branches.lean`. -/
theorem global_branches (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ e : ℕ × ℕ → ℝ → ℝ, (∀ q, FreeEnd.IsRecord dn q → AnalyticOnNhd ℝ (e q) Set.univ ∧ ∀ L, 0 < e q L) ∧
      (∀ L σ : ℝ, 0 < σ → {q | FreeEnd.IsRecord dn q ∧ e q L = σ}.Finite ∧
        Module.finrank ℝ (Copy.singularSpace (HalfStrip.stripGraph m (dn / 2) lam (Real.exp (-L / 2)) (Even dn)) σ) = {q | FreeEnd.IsRecord dn q ∧ e q L = σ}.ncard) ∧
      ∀ q, FreeEnd.IsRecord dn q → ∃ (N : ℕ) (C L₀ : ℝ), ∀ L ≥ L₀, ∃ y, PhaseRule.IsApprox m dn lam L q y ∧ |e q L - y| ≤ C * L ^ N * Real.exp (-L) :=
  branches hpar hmn (Family.family hpar) (growth hpar hmn)

end Separation.Open
