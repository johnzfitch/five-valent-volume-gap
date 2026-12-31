/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the coefficients of the two chains, in the
column variable `c` or the row variable `b`, `n2 = n₁²`, `m2 = m₁²`, `N2 = n₂²`, `M2 = m₂²`.
-/
import Mathlib

namespace VolumeGap

/-- `(n² - L²)(L² - m²)`. -/
def tP (n2 m2 L : ℝ) : ℝ := (n2 - L ^ 2) * (L ^ 2 - m2)

/-- The factors of the squares `q²`, `p²` of the first chain, in the row `b`. -/
noncomputable def tE0 (s b : ℝ) : ℝ := 2 * b / (2 * b + 2 * s - 1)
noncomputable def tR0 (s b : ℝ) : ℝ := (2 * b + 2 * s + 2) / (2 * b + 3)

/-- The factors of the squares of the second chain. -/
noncomputable def tE1 (s b : ℝ) : ℝ :=
  if s = 2 then (2 * b + 3) * (2 * b - 2) / ((2 * b - 1) * (2 * b + 1)) else (b + 1) / b
lemma tE1_two (b : ℝ) : tE1 2 b = (2 * b + 3) * (2 * b - 2) / ((2 * b - 1) * (2 * b + 1)) := ite_eq_left rfl
lemma tE1_three (b : ℝ) : tE1 (3 / 2) b = (b + 1) / b := ite_eq_right (by norm_num)
noncomputable def tR1 (s b : ℝ) : ℝ := (2 * b + 2 * s) * (2 * b - 1) / ((2 * b + 1) * (2 * b + 3))

/-- The diagonal by which the square of the coupling exceeds a multiple of the square of the first rows. -/
noncomputable def tLam (s n2 m2 N2 M2 c : ℝ) : ℝ :=
  (2 * s - 1) / s * (tP n2 m2 (c + 1) * (2 * c * (2 * c + 2 * s + 1) / ((2 * c + 1) * (2 * c + 3))) -
    tP n2 m2 c * ((2 * c + 2 * s) / (2 * c + 1)) - tP N2 M2 (c + s) * (2 * c / (2 * c + 2 * s - 1)) +
    tP N2 M2 (c + s - 1) * ((2 * c + 2 * s) * (2 * c - 1) / ((2 * c + 2 * s - 3) * (2 * c + 2 * s - 1))))

/-- The difference of the reduced triangle factors in the row `b`; `h = s` or `s - 2`. -/
noncomputable def tU (h n2 m2 N2 M2 b : ℝ) : ℝ :=
  tP n2 m2 (b + 1) / (b + 1) ^ 2 - tP N2 M2 (b + h) / (b + h) ^ 2

/-- The gain of a column with the weights `e (b + h)² U`. -/
noncomputable def tV0 (s n2 m2 N2 M2 c : ℝ) : ℝ :=
  tR0 s (c - 1) * c ^ 2 * tU s n2 m2 N2 M2 (c - 1) - tE0 s c * (c + s) ^ 2 * tU s n2 m2 N2 M2 c
noncomputable def tV1 (s n2 m2 N2 M2 c : ℝ) : ℝ :=
  tR1 s (c - 1) * c ^ 2 * tU (s - 2) n2 m2 N2 M2 (c - 1) -
    tE1 s c * (c + (s - 2)) ^ 2 * tU (s - 2) n2 m2 N2 M2 c

/-- The reduced factors `π`, `κ` of the two chains in the column `c`. -/
noncomputable def tPi0 (s m2 c : ℝ) : ℝ := (c ^ 2 - m2) * tR0 s (c - 1)
noncomputable def tK0 (s M2 c : ℝ) : ℝ := ((c + s - 1) ^ 2 - M2) * tE0 s (c - 1)
noncomputable def tPi1 (s m2 c : ℝ) : ℝ := (c ^ 2 - m2) * tR1 s (c - 1)
noncomputable def tK1 (s M2 c : ℝ) : ℝ := ((c + s - 3) ^ 2 - M2) * tE1 s (c - 1)

end VolumeGap
