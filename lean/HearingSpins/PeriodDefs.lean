/-
"Hearing the Four Outer Spins" (`uniform_gap/growth/patterns/phase/inverse.tex`): the trace over a period and the ratio of the coefficients in Theorem 3.1.
-/
import PhaseRule.ConnectionTrace

namespace HearingSpins

open Complex Filter Topology Asymptotics PhaseRule

/-! ### FROZEN definitions -/

/-- `Δ(E, ρ)`: the trace of the translation by `2πi` on the solutions of the ordinary equation in the right half-plane. It is computed from the
two solutions with the data `(1, 0)` and `(0, 1)` at the point `1`. -/
noncomputable def periodTrace (m n lam ρ : ℝ) (E : ℂ) : ℂ := Connection.TR m n lam one_pos ρ E

/-- `R` is the ratio `(B₊ / b₊) / (B₋ / b₋)` for two solutions with the multipliers `exp (± πiκ)`; `b` is the singular coefficient at the corner `0` and
`B` the growing coefficient at infinity. -/
def IsRatio (m : ℕ) (n lam ρ : ℝ) (E κ R : ℂ) : Prop :=
  ∃ (f g : ℂ → ℂ) (b b' B B' : ℂ), IsSol m n lam ρ E f ∧ IsSol m n lam ρ E g ∧ HasMultiplier (exp (Real.pi * I * κ)) f ∧
    HasMultiplier (exp (-(Real.pi * I * κ))) g ∧ SingularAt m f b ∧ SingularAt m g b' ∧ GrowsLike lam ρ f B ∧ GrowsLike lam ρ g B' ∧
      b ≠ 0 ∧ b' ≠ 0 ∧ B' ≠ 0 ∧ R = B / b / (B' / b')

end HearingSpins
