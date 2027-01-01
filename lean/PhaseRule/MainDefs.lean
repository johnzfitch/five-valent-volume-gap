/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`): the approximate levels of Theorem 1.1.
-/
import PhaseRule.Defs

namespace PhaseRule

open HalfStrip FreeEnd Set Filter Topology

/-! ### FROZEN definitions

The records are `(R, j)` with `R = 2r` and `j ≥ 0`; the paper's index `j` starts at `1`, so its `j - δ_r / 2` is `j + 1 - δ_r / 2` here. -/

/-- `β = 2πr (j + 1 - δ_r / 2)`, display (5). -/
noncomputable def beta (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) : ℝ := Real.pi * q.1 * (q.2 + 1 - delta m dn lam q.1 / 2)

/-- `y` is the approximate level `2rp` of the record `q` at the length `L`: `p L + φ_r(p) = π (j + 1 - δ_r / 2)` with `0 < p < 1`. -/
def IsApprox (m dn : ℕ) (lam : ℤ) (L : ℝ) (q : ℕ × ℕ) (y : ℝ) : Prop :=
  ∃ p ∈ Ioo (0 : ℝ) 1, y = q.1 * p ∧ p * L + phase (triple m dn lam) (q.1 / 2) p = Real.pi * (q.2 + 1 - delta m dn lam q.1 / 2)

/-- The number `i` in increasing order among the approximate levels of the records whose `β` is at most the limit of `L σ_i`; the index starts
at `0`. -/
noncomputable def approxLevel (m dn : ℕ) (lam : ℤ) (L : ℝ) (i : ℕ) : ℝ :=
  sInf {x | (i : ℕ∞) < {q | IsRecord dn q ∧ beta m dn lam q ≤ endLevel m dn lam i ∧ ∃ y ≤ x, IsApprox m dn lam L q y}.encard}

/-- The derivative `φ_r'(0)`. -/
noncomputable def slope (m dn : ℕ) (lam : ℤ) (R : ℕ) : ℝ := limUnder (𝓝[>] 0) (phaseDeriv (triple m dn lam) (R / 2))

end PhaseRule
