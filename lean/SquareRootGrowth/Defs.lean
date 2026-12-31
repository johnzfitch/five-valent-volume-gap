/-
"Square-root growth in the five-spin crossover": the definitions of "growth.tex" and "diameter.tex".
-/
import VolumeGap.OperatorGrid
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace SquareRootGrowth

open Matrix Finset VolumeGap MeasureTheory

/-! ### FROZEN definitions -/

open Classical in
/-- The number of positive eigenvalues of a Hermitian matrix that are at most `x`, with
multiplicity. -/
noncomputable def levelCount {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (x : ℝ) : ℕ :=
  if h : M.IsHermitian then (univ.filter fun i => 0 < h.eigenvalues i ∧ h.eigenvalues i ≤ x).card else 0

/-- `8T` for the family `(j - 1/2, j, j, j)` with `a = 2j + 1` and `K = J + 1/2`; the doubled spins are
`2J = 2K - 1` and `(a - 2, a - 1, a - 1, a - 1)`. -/
noncomputable def familyMatrix (K a : ℕ) := gridMatrix 2 2 (2 * K - 1) (a - 2) (a - 1) (a - 1) (a - 1)

/-- `J √j` for this family. -/
noncomputable def familyScale (K a : ℕ) : ℝ := ((K : ℝ) - 1 / 2) * √(((a : ℝ) - 1) / 2)

/-- `ℒ_c F = 2 F_{st} + (sinh s sin t / 2)(c² + c⁴ cosh s cos t + (cosh s - cos t)⁻²) F`. -/
noncomputable def stripOp (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * deriv (fun s => deriv (fun t => F (s, t)) p.2) p.1 +
    Real.sinh p.1 * Real.sin p.2 / 2 *
      (c ^ 2 + c ^ 4 * Real.cosh p.1 * Real.cos p.2 + 1 / (Real.cosh p.1 - Real.cos p.2) ^ 2) * F p

/-- The norm of `L²(ds dt)` on the strip `(0, ∞) × (0, π)`. -/
noncomputable def stripNorm (F : ℝ × ℝ → ℝ) : ℝ :=
  √(∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi, F p ^ 2)

/-- The trial functions of Theorem 1.2: `C²`, supported in bounded `s` on the closed strip, zero for
`s = 0` and for `t = 0`, not identically zero on the strip. A `C²` function on the closed strip is the
restriction of one on the plane. -/
def IsTrial (F : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 F ∧ (∃ s₀, ∀ s t, s₀ ≤ s → 0 ≤ t → t ≤ Real.pi → F (s, t) = 0) ∧
    (∀ t, 0 ≤ t → t ≤ Real.pi → F (0, t) = 0) ∧ (∀ s, 0 ≤ s → F (s, 0) = 0) ∧
    ∃ s t, 0 < s ∧ 0 < t ∧ t < Real.pi ∧ F (s, t) ≠ 0

/-- **The proof computation of Section 9** for `c = √2`, as a proposition: a trial function whose
quotient `(2√2/c) ‖ℒ_c F‖/‖F‖` is below `3.137237`. -/
def TrialCertificate : Prop :=
  ∃ F, IsTrial F ∧ 2 * stripNorm (stripOp (√2) F) / stripNorm F < 3137237 / 1000000

/-- The window of the theorem. -/
def InWindow (D : ℕ) (c₀ c₁ : ℝ) (S a b c d : ℕ) : Prop :=
  a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ a + D ∧ (S + a + b + c + d) % 2 = 0 ∧
    c₀ * √((b : ℝ) / 2) ≤ (S : ℝ) / 2 ∧ (S : ℝ) / 2 ≤ c₁ * √((b : ℝ) / 2)

end SquareRootGrowth
