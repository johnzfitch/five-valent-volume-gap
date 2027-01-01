/-
"Two Reflections at Fixed Common Spin": what the gluing needs from the high end beyond `right_solution`. The solution of the cap problem on sources and
outputs together: `a n` is the coefficient of `U^n` in `f` of `CAP.md`, up to a factor; `F` is in the odd `n`, `G` in the even `n`.
-/
import TwoReflections.RightDefs

namespace TwoReflections.GlueNeeds

open Complex Set

/-- A solution of the first-order system (D) of `CAP.md`, with two bounded derivatives, that vanishes at the cap unless `n - J = k`. The index is shifted by one:
`a 0 = 0` and `a (n + 1)` belongs to the diagonal `n`. -/
structure IsWhole (S : ℕ) (lam : ℤ) (R : ℕ) (p K : ℝ) (a a' a'' : ℕ → ℝ → ℂ) : Prop where
  zero : ∀ t, a 0 t = 0 ∧ a' 0 t = 0
  top : ∀ n, S < n → ∀ t, a (n + 1) t = 0 ∧ a' (n + 1) t = 0
  cont : ∀ n, ContinuousOn (a n) (Ici 0)
  deriv : ∀ n, ∀ t > 0, HasDerivAt (a n) (a' n t) t
  deriv2 : ∀ n, ∀ t > 0, HasDerivAt (a' n) (a'' n t) t
  eq : ∀ n ≤ S, ∀ t > 0, ((S : ℂ) - n + 1) * (a' n t + (((lam / 2 - (n - 1 - S / 2) / Real.cosh t) / Real.sinh t : ℝ) : ℂ) * a n t) +
    (n + 1) * (a' (n + 2) t - (((lam / 2 - (n + 1 - S / 2) / Real.cosh t) / Real.sinh t : ℝ) : ℂ) * a (n + 2) t) = I * R * p * a (n + 1) t
  bound : ∀ n, ∀ t ≥ 0, ‖a n t‖ ≤ K
  bound1 : ∀ n, ∀ t > 0, ‖a' n t‖ ≤ K
  bound2 : ∀ n, ∀ t > 0, ‖a'' n t‖ ≤ K
  vanish : ∀ n ≤ S, ∀ t ≥ 0, |(lam : ℝ) / 2 - (n - S / 2)| * ‖a (n + 1) t‖ ≤ K * Real.tanh t

end TwoReflections.GlueNeeds
