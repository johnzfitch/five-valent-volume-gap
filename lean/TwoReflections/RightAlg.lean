/-
"Two Reflections at Fixed Common Spin", the high end: the algebra of the explicit solution (`CAP.md`, Sections 1 and 2).

`ker al be a b a' b'` is the polynomial `(a (U+1) + b (U-1))^al (b' (U+1) - a' (U-1))^be`, `a'`, `b'` stand for the conjugates. `der` is its derivative along a
direction. The two identities say that the operator of the cap problem and the raising operator act on `ker · N^(-z)`, `N = 2 (a a' + b b')`, up to derivatives in
the two variables of integration. They are written after multiplication by `4 sinh t cosh t N^(z+1)`, with `E = exp t`, `E' = exp (-t)`.
-/
import Mathlib

set_option linter.unusedSimpArgs false

namespace TwoReflections.Right.Alg

open Polynomial

/-- The two linear factors. -/
noncomputable def fA (a b : ℂ) : ℂ[X] := C a * (X + 1) + C b * (X - 1)
noncomputable def fB (a' b' : ℂ) : ℂ[X] := C b' * (X + 1) - C a' * (X - 1)

noncomputable def ker (al be : ℕ) (a b a' b' : ℂ) : ℂ[X] := fA a b ^ al * fB a' b' ^ be

/-- The derivative of `ker` in the direction `(u, v, u', v')`. -/
noncomputable def der (al be : ℕ) (a b a' b' u v u' v' : ℂ) : ℂ[X] :=
  (al : ℂ[X]) * fA a b ^ (al - 1) * fA u v * fB a' b' ^ be + fA a b ^ al * ((be : ℂ[X]) * fB a' b' ^ (be - 1) * fB u' v')

/-- `V ∂_V` at `V = 1`, for the degree `S`. -/
noncomputable def dV (S : ℕ) (f : ℂ[X]) : ℂ[X] := (S : ℂ[X]) * f - X * derivative f
/-- `U ∂_V + V ∂_U`. -/
noncomputable def opR (S : ℕ) (f : ℂ[X]) : ℂ[X] := X * dV S f + derivative f
/-- `U ∂_V - V ∂_U`. -/
noncomputable def opP (S : ℕ) (f : ℂ[X]) : ℂ[X] := X * dV S f - derivative f
/-- `U ∂_U - V ∂_V`. -/
noncomputable def opZ (S : ℕ) (f : ℂ[X]) : ℂ[X] := X * derivative f - dV S f

variable (al be : ℕ) (a b a' b' z E E' : ℂ)

/-- The numerators of the derivatives of `ker · N^(-z)` in `t`, `θ` (divided by `i`) and `τ`. -/
noncomputable def numT : ℂ[X] := C (a * a' + b * b') * der al be a b a' b' a (-b) a' (-b') - C (2 * z * (a * a' - b * b')) * ker al be a b a' b'
noncomputable def numTh : ℂ[X] := C (a * a' + b * b') * der al be a b a' b' (E * b) (E' * a) (-(E * b')) (-(E' * a')) -
  C (z * (E - E') * (b * a' - a * b')) * ker al be a b a' b'
noncomputable def numTau : ℂ[X] := C (a * a' + b * b') * der al be a b a' b' (E * b) (E' * a) (E * b') (E' * a') -
  C (z * (E + E') * (a * b' + a' * b)) * ker al be a b a' b'

theorem raise_identity : (X ^ 2 - 1) * (C ((E - E') * (E + E')) * numT al be a b a' b' z) +
    (X ^ 2 + 1) * (C (2 * (E + E')) * numTh al be a b a' b' z E E' - C ((E + E') ^ 2 * (a * a' + b * b')) * opZ (al + be) (ker al be a b a' b')) -
    2 * X * (C (2 * (E - E')) * numTau al be a b a' b' z E E' + C ((E - E') ^ 2 * (a * a' + b * b')) * opP (al + be) (ker al be a b a' b')) =
    C (2 * z * ((E - E') * (E + E'))) * ker (al + 1) (be + 1) a b a' b' := by
  rcases al with _ | al <;> rcases be with _ | be <;>
  · simp only [numT, numTh, numTau, opZ, opP, dV, ker, der, fA, fB, derivative_mul, derivative_pow, derivative_add, derivative_sub, derivative_C, derivative_X,
      derivative_one, map_mul, map_add, map_sub, map_pow, map_neg, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.add_sub_cancel, map_natCast, map_ofNat, map_one, pow_zero]
    ring

end TwoReflections.Right.Alg
