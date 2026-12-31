/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Theorem 1.1, part 3, without a hypothesis: the
finite calculation of Section 6.3 is checked by the kernel in `ShellsCheck.lean`.
-/
import ThreeSpin.Main
import ThreeSpin.ShellsCheck

namespace ThreeSpin

/-- **Theorem 1.1, part 3**: the smallest spin is at most `20`. -/
theorem three_spin_small' {a : Fin 3 → ℕ} (ha : ∀ i, 1 ≤ a i) {M : ℤ} (h : ∃ i, a i ≤ 40) {μ : ℝ}
    (hμ : IsUzEigenvalue a M μ) (h0 : μ ≠ 0) : SharpLevel a M μ :=
  three_spin_small finiteShells ha h hμ h0

end ThreeSpin
