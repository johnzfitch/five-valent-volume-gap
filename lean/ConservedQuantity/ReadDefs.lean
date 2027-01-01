/-
"The Other Conserved Quantity" (`uniform_gap/growth/patterns/conserved`, `conserved.tex`), the definitions of Theorems 1.3 and 1.4: on a fixed low level of `8T` at large spins the
operator `Q` shows `r² - p²`, `T` shows `2rp`, and for four equal outer spins the digamma sum has the value `2 log M + 2 Re ψ((1 + r + ip) / 2)`.

The common spin is `S / 2`, the outer spins are `(b + d₀) / 2, …, (b + d₃) / 2` with fixed `d` and `b → ∞`, and `M = 2B + 1` with the second smallest outer spin `B`.
-/
import ConservedQuantity.Main
import ThreePairings.Defs

namespace ConservedQuantity

open Matrix VolumeGap Set Filter Topology

/-! ### FROZEN definitions -/

/-- `A = (j₂ + j₃ + j₄ + j₅) / 2 + 1`. -/
noncomputable def scaleA (a : Fin 5 → ℕ) : ℝ := ((a 1 : ℝ) + a 2 + a 3 + a 4) / 4 + 1

/-- The normalised operator (9): `(8 / A²) (Q - S_a S_b / 4) + C_J + m² + n² - 1`, where `m = |j₂ - j₃|` and `n = |j₄ - j₅|`. -/
noncomputable def calQ (a : Fin 5 → ℕ) : Op a :=
  ((8 / scaleA a ^ 2 : ℝ) : ℂ) • (opQ a - (((casR (a 1) + casR (a 2)) * (casR (a 3) + casR (a 4)) / 4 : ℝ) : ℂ) • (1 : Op a)) +
    ((casR (a 0) + (((a 1 : ℝ) - a 2) / 2) ^ 2 + (((a 3 : ℝ) - a 4) / 2) ^ 2 - 1 : ℝ) : ℂ) • (1 : Op a)

/-- The normalised operator (9): `4T / A`. -/
noncomputable def calT (a : Fin 5 → ℕ) : Op a := ((4 / scaleA a : ℝ) : ℂ) • opT a

/-- `p` is the frequency of the record `(R, j)`, `R = 2r`: the root of the phase rule (8) in `(0, 1)`. The paper's index `j` starts at `1`. -/
def IsFrequency (S m dn : ℕ) (lam : ℤ) (M : ℝ) (r : ℕ × ℕ) (p : ℝ) : Prop :=
  p ∈ Ioo (0 : ℝ) 1 ∧ p * Real.log M - 2 * TwoReflections.gammaPhase (S / 2) p + PhaseRule.phase (PhaseRule.triple m dn lam) (r.1 / 2) p =
    Real.pi * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2)

end ConservedQuantity
