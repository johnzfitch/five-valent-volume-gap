/-
"Square-root growth for four outer spins of bounded diameter", Section 4 for a repeated outer spin (`m = 0`, lines 412 to
424): no moments are needed. The estimate at the bottom label `0` is the Volterra argument of `DiamFirstBase.lean`.
-/
import SquareRootGrowth.DiamFirstMain

namespace SquareRootGrowth.Diam

/-- **The first corner for a repeated outer spin.** -/
theorem firstCorner_zero (D : ℕ) (Γ : ℝ) : FirstCorner 0 D Γ := firstCorner 0 D Γ

end SquareRootGrowth.Diam
