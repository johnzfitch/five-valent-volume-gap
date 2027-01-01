/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`): a copy, word by word, of the frozen definition of `LevelCrossing/Main.lean`, so that the helper files
can use it before `Main.lean`.
-/
import HalfStrip.Defs

namespace LevelCrossing.Copy

open HalfStrip Set Filter Topology

/-- The level with the index `i` as a function of the length `L = log (1 / c²)`. -/
noncomputable def lev (i : ℕ) (L : ℝ) : ℝ := sigma 0 (3 / 2) (-1) False (Real.exp (-L / 2)) i

end LevelCrossing.Copy
