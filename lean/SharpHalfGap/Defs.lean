/-
"The Sharp Five-Valent Gap at Common Spin One Half": the frozen definitions of Theorem 1.1.
-/
import VolumeGap.HalfChain
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace SharpHalfGap

open Matrix Finset Module.End VolumeGap

/-! ### FROZEN definitions -/

/-- The matrix `F_M` of (1), with the indices counted from `0`:
`(F_M)_{ij} = 1_{j ≤ i} / √(i (M + 1 + i) j (M + 1 - j))`, `1 ≤ i, j ≤ M`. -/
noncomputable def sharpF (M : ℕ) : Matrix (Fin M) (Fin M) ℝ := fun i j =>
  if j ≤ i then
    1 / √((((i : ℕ) : ℝ) + 1) * (M + 1 + (((i : ℕ) : ℝ) + 1)) *
      ((((j : ℕ) : ℝ) + 1) * (M + 1 - (((j : ℕ) : ℝ) + 1))))
  else 0

/-- The Euclidean operator norm of a real matrix. -/
noncomputable def opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ := ‖(toEuclideanLin A).toContinuousLinearMap‖

/-- `Q_M = 2 / ‖F_M‖`. -/
noncomputable def sharpQ (M : ℕ) : ℝ := 2 / opNorm (sharpF M)

end SharpHalfGap
