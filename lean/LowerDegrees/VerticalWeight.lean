/-
"The Cost of Lower Degrees in the Five-Spin Problem": the vertical weights of Theorem 1.3.
-/
import LowerDegrees.Defs

namespace LowerDegrees

open ThreeSpin

/-! ### FROZEN definition -/

/-- The vertical weights of Theorem 1.3 on the smaller grid, up to constants: `z`, `z₋ = D_D/D_A` and
`z₊ = 1/(D_D D_A)`; for the last two `D ≡ A` modulo one and `D ≥ A`. -/
inductive VerticalWeight (a d : ℕ) : (ℤ → ℚ) → Prop
  | binomial : VerticalWeight a d (rayZ a)
  | minus : VerticalWeight a d (rayW a ((d - a) / 2))
  | plus : VerticalWeight a d (fun y => rayZ d y * rayZ a y)

end LowerDegrees
