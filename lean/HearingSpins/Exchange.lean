/-
"Hearing the Four Outer Spins" (`uniform_gap/growth/patterns/phase/inverse.tex`): the first part of Proposition 4.1, the trace over a period is the same for
the three pairings.
-/
import HearingSpins.PermMain

namespace HearingSpins

open Complex

/-! ### FROZEN statement -/

/-- **Proposition 4.1**, first part: the trace is a symmetric function of the differences `u = m + n`, `v = m - n`, `k = λ / 2`. The exchange of `u` and
`v` changes only the sign of `n`; here is the exchange of `v` and `k`. -/
theorem trace_perm (u v k ρ : ℝ) (E : ℂ) :
    periodTrace ((u + v) / 2) ((u - v) / 2) (2 * k) ρ E = periodTrace ((u + k) / 2) ((u - k) / 2) (2 * v) ρ E :=
  Perm.trace_perm u v k ρ E

end HearingSpins
