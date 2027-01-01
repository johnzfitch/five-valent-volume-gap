/-
"A Crossing at the Bottom of the Strip" (`uniform_gap/growth/patterns`, `crossing.tex`), Theorem 1.1. The outer spins are `(B - 1/2, B, B, B + 1)`, so the pairs `(B, B)`,
`(B - 1/2, B + 1)` give the pattern `m = 0`, `dn = 3`, `λ = -1`, and the common spin is half an odd number.
-/
import HalfStrip.Defs
import LevelCrossing.Third

namespace LevelCrossing

open HalfStrip Set Filter Topology

/-! ### FROZEN statements -/

/-- The level with the index `i` as a function of the length `L = log (1 / c²)`. -/
noncomputable def lev (i : ℕ) (L : ℝ) : ℝ := sigma 0 (3 / 2) (-1) False (Real.exp (-L / 2)) i

/-- **Theorem 1.1**: the two lowest levels cross at a length `L*`. The branch `f` (frequency `1/2`) is lowest on the longer side, the branch `g` (frequency `3/2`) on the
shorter side. -/
theorem lowest_levels_cross : ∃ L ∈ Ioo (11.35253539877367 : ℝ) 11.35253539877368,
    lev 0 L = lev 1 L ∧ lev 0 L ∈ Ioo (0.32192678339705 : ℝ) 0.32192678339706 ∧ 0.479 < lev 2 L ∧
      ∃ (f g : ℝ → ℝ) (f' g' : ℝ), HasDerivAt f f' L ∧ HasDerivAt g g' L ∧ f' ∈ Ioo (-0.036 : ℝ) (-0.029) ∧ g' ∈ Ioo (-0.026 : ℝ) (-0.019) ∧
        (∀ᶠ x in 𝓝[<] L, lev 0 x = g x ∧ lev 1 x = f x ∧ g x < f x) ∧ ∀ᶠ x in 𝓝[>] L, lev 0 x = f x ∧ lev 1 x = g x ∧ f x < g x := by
  exact Final.crossing_of_third Third.third_level

end LevelCrossing
