/-
"A Uniform Volume Gap at Equal Weights" (`uniform_gap/house_style/equal_weight_gap.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
-/
import UniformGap.HalfSpace
import UniformGap.Main

namespace Papers.EqualWeightGap

section

open UniformGap
open VolumeGap Finset

/-- **Theorem 1.1** (One bound for all five spins): for the operator: every nonzero eigenvalue of `8T = 8 (J₁·(J₂×J₃) + J₁·(J₄×J₅))` on the invariant
space has modulus at least `10⁻¹²`. -/
theorem theorem_1_1_uniform_gap (a : Fin 5 → ℕ) (ha : ∀ i, 1 ≤ a i) {μ : ℂ} (hμ : μ ≠ 0)
    (h : IsInvEigenvalue a ((8 : ℂ) • (tripleProduct a 0 1 2 + tripleProduct a 0 3 4)) μ) :
    1 / 10 ^ 12 ≤ ‖μ‖ :=
  UniformGap.uniform_gap a ha hμ h

/-- **Theorem 1.1**: for the matrix: at equal weights every nonzero eigenvalue of `8T` has modulus at least `10⁻¹²`, for all positive spins. -/
theorem theorem_1_1_uniform_gap_matrix {S a₂ a₃ a₄ a₅ : ℕ} (hS : 1 ≤ S) (h₂ : 1 ≤ a₂) (h₃ : 1 ≤ a₃)
    (h₄ : 1 ≤ a₄) (h₅ : 1 ≤ a₅) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) (1 / 10 ^ 12) :=
  UniformGap.uniform_gap_matrix hS h₂ h₃ h₄ h₅

end

section

open UniformGap
open Matrix VolumeGap

/-- **Corollary 1.2** (Five-valent classification): for five tangents in general position the nonzero volumes `√|μ|`, `μ` an eigenvalue of the
operator on the invariant space, accumulate at zero over the positive spins if and only if the tangents lie in no closed half-space through the
origin. -/
theorem corollary_1_2_volumes_accumulate_iff_halfspace {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v) :
    (∀ ε : ℝ, 0 < ε → ∃ (a : Fin 5 → ℕ) (μ : ℂ), (∀ i, 1 ≤ a i) ∧
        IsInvEigenvalue a (volumeQ a (tangentSign v)) μ ∧ 0 < √‖μ‖ ∧ √‖μ‖ < ε) ↔
      ¬∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ i, 0 ≤ n ⬝ᵥ v i :=
  UniformGap.volumes_accumulate_iff_halfspace hv

/-- **Corollary 1.2**: the gap: the nonzero eigenvalues of the operator of a vertex with five tangents in general position are bounded away from zero,
uniformly in the positive spins, if and only if the tangents lie in a closed half-space through the origin. -/
theorem corollary_1_2_vertex_gap_iff_halfspace {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v) :
    (∃ g : ℝ, 0 < g ∧ ∀ (a : Fin 5 → ℕ) (μ : ℂ), (∀ i, 1 ≤ a i) →
        IsInvEigenvalue a (volumeQ a (tangentSign v)) μ → μ ≠ 0 → g ≤ ‖μ‖) ↔
      ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ i, 0 ≤ n ⬝ᵥ v i :=
  UniformGap.vertex_gap_iff_halfspace hv

end

end Papers.EqualWeightGap
