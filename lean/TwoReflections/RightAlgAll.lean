/-
"Two Reflections at Fixed Common Spin", the high end: the first identity of `RightAlg.lean`, the operator of the cap problem (`CAP.md`, Section 1),
for all exponents.
-/
import TwoReflections.RightAlgTwo

set_option linter.unusedSimpArgs false

namespace TwoReflections.Right.Alg

open Polynomial

variable (al be : ℕ) (a b a' b' z E E' : ℂ)

set_option maxHeartbeats 800000 in
theorem capId_two_two : CapId (al + 1 + 1) (be + 1 + 1) a b a' b' z E E' := by
  rw [CapId]
  simp only [numT, numTh, numTau, opZ, opP, opR, dV, ker, der, fA, fB, derivative_mul, derivative_pow, derivative_add, derivative_sub, derivative_C, derivative_X,
      derivative_one, map_mul, map_add, map_sub, map_pow, map_neg, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.add_sub_cancel, map_natCast, map_ofNat, map_one,
      pow_zero, map_zero, derivative_natCast, derivative_ofNat, zero_add, Nat.sub_self, derivative_zero]
  ring

theorem cap_identity : C ((E - E') * (E + E')) * opR (al + be) (numT al be a b a' b' z) +
    C (2 * (E - E') ^ 2 * (a * a' + b * b')) * opR (al + be) (ker al be a b a' b') + C (2 * (E + E')) * opP (al + be) (numTh al be a b a' b' z E E') -
    C (((E + E') ^ 2 - (E - E') ^ 2) * (a * a' + b * b')) * opP (al + be) (opZ (al + be) (ker al be a b a' b')) +
    C (2 * (E - E')) * opZ (al + be) (numTau al be a b a' b' z E E') =
    C (((al : ℂ) - be) * (2 + al + be - 2 * z) * ((E - E') * (E + E') * (a * a' + b * b'))) * ker al be a b a' b' := by
  rcases al with _ | _ | al
  · exact capId_zero be a b a' b' z E E'
  · exact capId_one be a b a' b' z E E'
  · rcases be with _ | _ | be
    · exact capId_two_zero al a b a' b' z E E'
    · exact capId_two_one al a b a' b' z E E'
    · exact capId_two_two al be a b a' b' z E E'

end TwoReflections.Right.Alg
