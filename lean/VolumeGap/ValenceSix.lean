/-
"The Volume Gap at Five-Valent Vertices", Section 8 and Appendix H: factorial closing of the gap at
valence six, for the spins `2j = (1, 1, n, n, n + 1, n + 1)` and the operator `A = 2 q̂₁₂₃ - 2 q̂₂₄₅`.
-/
import VolumeGap.SpinAlgebra
import VolumeGap.SixVertex
import VolumeGap.SixSize
import VolumeGap.SixMain

namespace VolumeGap

open Matrix Finset Module

/-! ### FROZEN definitions and statements -/

/-- The doubled spins `(1, 1, n, n, n + 1, n + 1)`. -/
def sixSpins (n : ℕ) : Fin 6 → ℕ := ![1, 1, n, n, n + 1, n + 1]

/-- `A = 2 q̂₁₂₃ - 2 q̂₂₄₅ = -8i (J₁·(J₂ × J₃) - J₂·(J₄ × J₅))`. -/
noncomputable def sixOp (n : ℕ) : Matrix (SpinIndex (sixSpins n)) (SpinIndex (sixSpins n)) ℂ :=
  (-8 * Complex.I) • (tripleProduct (sixSpins n) 0 1 2 - tripleProduct (sixSpins n) 1 3 4)

/-- The integer tangents of Section 8 that realise the signs. -/
def sixTangent : Fin 6 → Fin 3 → ℤ :=
  ![![-1, 2, -3], ![-2, 4, 1], ![2, -1, -4], ![-3, 1, 4], ![-4, 3, 3], ![-2, -3, 2]]

/-- The sign of the determinant of three of the tangents. -/
def sixSign (I K L : Fin 6) : ℤ :=
  (Matrix.det ![sixTangent I, sixTangent K, sixTangent L]).sign

/-- The tangents are in general position, and on the invariant space the Ashtekar-Lewandowski operator of
the vertex with these signs is `A`. -/
theorem six_vertex (n : ℕ) :
    (∀ I K L : Fin 6, I < K → K < L → sixSign I K L ≠ 0) ∧
      ∀ ψ ∈ invariantSpace (sixSpins n),
        toEuclideanLin (volumeQ (sixSpins n) fun I K L => (sixSign I K L : ℝ)) ψ =
          toEuclideanLin (sixOp n) ψ := by
  exact ⟨sixSgn_ne, fun ψ hψ => six_reduce (sixSpins n) hψ⟩

/-- **Theorem 8.1 (i)**: for odd `n` the operator has a trivial kernel on the invariant space, for even
`n ≥ 2` its kernel is two-dimensional. -/
theorem six_kernel {n : ℕ} (hn : 1 ≤ n) :
    finrank ℂ ↥(invariantSpace (sixSpins n) ⊓ LinearMap.ker (toEuclideanLin (sixOp n))) =
      if Even n then 2 else 0 := by
  exact six_kernel_core hn

/-- **Theorem 8.1 (ii)**: for odd `n ≥ 7` there is a nonzero eigenvalue below the factorial bound. -/
theorem six_gap_closes {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) :
    ∃ μ : ℂ, IsInvEigenvalue (sixSpins n) (sixOp n) μ ∧ μ ≠ 0 ∧
      ‖μ‖ ≤ 22700 * (((n : ℝ) + 1) * √(2 * n) / 4 + √n / 4) * √12 *
        (((n : ℝ) + 2) ^ (((n : ℝ) - 3) / 2) / ((n - 2).factorial : ℝ) ^ ((3 : ℝ) / 2)) := by
  exact six_gap_core hn hodd

/-- **Theorem 8.1 (ii)**, the size of the bound: `exp(-n ln n + O(n))`. -/
theorem six_bound_size : ∃ K : ℝ, ∀ n : ℕ, 7 ≤ n →
    |Real.log (22700 * (((n : ℝ) + 1) * √(2 * n) / 4 + √n / 4) * √12 *
        (((n : ℝ) + 2) ^ (((n : ℝ) - 3) / 2) / ((n - 2).factorial : ℝ) ^ ((3 : ℝ) / 2))) +
      n * Real.log n| ≤ K * n := by
  exact six_size

end VolumeGap
