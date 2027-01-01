/-
"Two Reflections at Fixed Common Spin" (`uniform_gap/growth/patterns/every-common-spin/reflections.tex`): the definitions of Theorem 1.1, the phase rule at a fixed
common spin `J = S / 2`, while the four outer spins grow with fixed differences. The theorem is in `Main.lean`.
-/
import PhaseRule.Defs
import HalfStrip.Defs

namespace TwoReflections

open HalfStrip PhaseRule Set Filter Topology

/-! ### FROZEN definitions

The records are `(R, j)` with `R = 2r`, `0 < r ≤ J`, `J - r` integral and `j ≥ 0`; the paper's index `j` starts at `1`. `M = 2B + 1`, where `B` is the second
smallest outer spin. -/

/-- The records at the common spin `S / 2`. -/
def IsFixedRecord (S : ℕ) (q : ℕ × ℕ) : Prop := 0 < q.1 ∧ q.1 ≤ S ∧ q.1 % 2 = S % 2

/-- `arg Γ(J + 1 + ip)`, continuous in `p` and zero at `p = 0`. -/
noncomputable def gammaPhase (J p : ℝ) : ℝ := ∫ x in (0 : ℝ)..p, (logDeriv Complex.Gamma (J + 1 + x * Complex.I)).re

/-- `y` is the prediction `2rp` of the record `q`: `p log M - 2 arg Γ(J + 1 + ip) + φ_r(p) = π (j + 1 - δ_r / 2)` with `0 < p < 1`. -/
def IsPrediction (S m dn : ℕ) (lam : ℤ) (M : ℝ) (q : ℕ × ℕ) (y : ℝ) : Prop :=
  ∃ p ∈ Ioo (0 : ℝ) 1, y = q.1 * p ∧
    p * Real.log M - 2 * gammaPhase (S / 2) p + phase (triple m dn lam) (q.1 / 2) p = Real.pi * (q.2 + 1 - delta m dn lam q.1 / 2)

/-- The leading value `r (j + 1 - δ_r / 2)` of a record. -/
noncomputable def leading (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) : ℝ := q.1 / 2 * (q.2 + 1 - delta m dn lam q.1 / 2)

/-- The number `i` in increasing order with multiplicity among the leading values; the index starts at `0`. -/
noncomputable def leadingLevel (S m dn : ℕ) (lam : ℤ) (i : ℕ) : ℝ :=
  sInf {x | (i : ℕ∞) < {q | IsFixedRecord S q ∧ leading m dn lam q ≤ x}.encard}

/-- The number `i` in increasing order among the predictions of the records through the last leading tie; the index starts at `0`. -/
noncomputable def predictedLevel (S m dn : ℕ) (lam : ℤ) (M : ℝ) (i : ℕ) : ℝ :=
  sInf {x | (i : ℕ∞) < {q | IsFixedRecord S q ∧ leading m dn lam q ≤ leadingLevel S m dn lam i ∧ ∃ y ≤ x, IsPrediction S m dn lam M q y}.encard}

end TwoReflections
