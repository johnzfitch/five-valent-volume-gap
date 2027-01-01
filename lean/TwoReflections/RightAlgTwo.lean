/-
"Two Reflections at Fixed Common Spin", the high end: the first identity of `RightAlg.lean`, the operator of the cap problem (`CAP.md`, Section 1),
for `al ≥ 2` and `be ≤ 1`.
-/
import TwoReflections.RightAlgCap

set_option linter.unusedSimpArgs false

namespace TwoReflections.Right.Alg

open Polynomial

variable (al be : ℕ) (a b a' b' z E E' : ℂ)

set_option maxHeartbeats 800000 in
theorem capId_two_zero : CapId (al + 1 + 1) 0 a b a' b' z E E' := by
  rw [CapId]
  simp only [numT, numTh, numTau, opZ, opP, opR, dV, ker, der, fA, fB, derivative_mul, derivative_pow, derivative_add, derivative_sub, derivative_C, derivative_X,
      derivative_one, map_mul, map_add, map_sub, map_pow, map_neg, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.add_sub_cancel, map_natCast, map_ofNat, map_one,
      pow_zero, map_zero, derivative_natCast, derivative_ofNat, zero_add, Nat.sub_self, derivative_zero]
  ring

set_option maxHeartbeats 800000 in
theorem capId_two_one : CapId (al + 1 + 1) (0 + 1) a b a' b' z E E' := by
  rw [CapId]
  simp only [numT, numTh, numTau, opZ, opP, opR, dV, ker, der, fA, fB, derivative_mul, derivative_pow, derivative_add, derivative_sub, derivative_C, derivative_X,
      derivative_one, map_mul, map_add, map_sub, map_pow, map_neg, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.add_sub_cancel, map_natCast, map_ofNat, map_one,
      pow_zero, map_zero, derivative_natCast, derivative_ofNat, zero_add, Nat.sub_self, derivative_zero]
  ring

end TwoReflections.Right.Alg
