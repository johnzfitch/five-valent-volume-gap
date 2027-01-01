/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`): the equations of the two ends.
-/
import FreeEnd.Defs

namespace FreeEnd

open HalfStrip MeasureTheory Set

/-! ### FROZEN definitions -/

/-- A solution of `2 P_{st} + V₀ P = 0` near the left end, `V₀` the potential for `c = 0`: `P` is continuous on the closed strip, has the zero
traces of the test functions, is `O(r^α)` at both corners, and is the double primitive of `-V₀ P / 2`. -/
def IsLeft (m n : ℝ) (closed : Prop) (P : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn P closedStrip ∧
    (∀ t ∈ Icc 0 Real.pi, P (0, t) = 0) ∧ (∀ s, 0 ≤ s → P (s, 0) = 0) ∧ (closed → ∀ s, 0 ≤ s → P (s, Real.pi) = 0) ∧
    (∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, ∀ p ∈ closedStrip, (dist p (0, 0) ≤ 1 → |P p| ≤ C * dist p (0, 0) ^ α) ∧
      (dist p (0, Real.pi) ≤ 1 → |P p| ≤ C * dist p (0, Real.pi) ^ α)) ∧
    ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → IntegrableOn (fun p => potential m n 0 0 p * P p) (Ioc 0 s ×ˢ Ioc 0 t) ∧
      P (s, t) = -(1 / 2) * ∫ p in Ioc 0 s ×ˢ Ioc 0 t, potential m n 0 0 p * P p

/-- The equation of the right end in the variables `U = c² cosh s` and `t`: `4 A_{Ut} + sin t (U cos t + λ) A = 0`. -/
def IsRight (lam : ℤ) (A : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 A ∧ ∀ U t, 0 ≤ U → t ∈ Icc 0 Real.pi →
    4 * deriv (fun u => deriv (fun x => A (u, x)) t) U + Real.sin t * (U * Real.cos t + lam) * A (U, t) = 0

end FreeEnd
