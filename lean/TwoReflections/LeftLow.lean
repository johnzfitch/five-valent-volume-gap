/-
"Two Reflections at Fixed Common Spin", the left problem: the lowering operator `J → J - 1` and the inverse shift `(m, n) → (m - 1, n - 1)`.
The coefficient identities behind their products with `raise` and `shift` were written by a script and are checked here and in the next files.
-/
import TwoReflections.LeftGrid

namespace TwoReflections.Left

section Coefficients

variable (J m n l t : ℂ)

noncomputable def lW : ℂ := (l - m) * (J - (l - t)) * (J - (l - t) + 1) * (l + t - J) * (l + t - J + 1) / (2 * l + 1)
noncomputable def lE : ℂ := (l + 1 + m) * (J + (l - t)) * (J + (l - t) + 1) * (l + t + J + 1) * (l + t + J + 2) / (2 * l + 1)
noncomputable def lS : ℂ := -((t - n) * (J + (l - t)) * (J + (l - t) + 1) * (l + t - J) * (l + t - J + 1)) / (2 * t + 1)
noncomputable def lN : ℂ := -((t + 1 + n) * (J - (l - t)) * (J - (l - t) + 1) * (l + t + J + 1) * (l + t + J + 2)) / (2 * t + 1)

noncomputable def b0 : ℂ := 2 * ((l + m + 1) * (l - m) * (t + n + 1) * (t - n))
noncomputable def bSW : ℂ := sSW J l t * ((l - m) * (l - m - 1) * (t - n) * (t - n - 1))
noncomputable def bNE : ℂ := sNE J l t * ((l + m + 2) * (l + m + 1) * (t + n + 2) * (t + n + 1))
noncomputable def bNW : ℂ := sNW J l t * ((l - m) * (l - m - 1) * (t + n + 2) * (t + n + 1))
noncomputable def bSE : ℂ := sSE J l t * ((l + m + 2) * (l + m + 1) * (t - n) * (t - n - 1))

end Coefficients

lemma two_mul_ne {z c : ℂ} (h : 2 * z + c ≠ 0) : z * 2 + c ≠ 0 := by rwa [mul_comm]

lemma den_sub' (z : ℂ) : 2 * (z - 1) + 1 = z * 2 - 1 := by ring
lemma den_zero' (z : ℂ) : 2 * z + 1 = z * 2 + 1 := by ring
lemma den_add' (z : ℂ) : 2 * (z + 1) + 1 = z * 2 + 3 := by ring

/-- Unfold the coefficients. -/
macro "low_unfold" : tactic =>
  `(tactic| simp only [lW, lE, lS, lN, b0, bSW, bNE, bNW, bSE, mW, mE, mS, mN, c0, cSW, cNE, cNW, cSE, rW, rE, rS, rN, sSW, sNE, sNW, sSE,
    den_sub', den_add'])

/-- The lowering operator from the common spin `J` to `J - 1`. -/
noncomputable def lower' (β J m n : ℂ) (g : Fun) : Fun := fun i k =>
  lW J m i (β + k) * g (i - 1) k + lE J m i (β + k) * g (i + 1) k + lS J n i (β + k) * g i (k - 1) + lN J n i (β + k) * g i (k + 1)

/-- The inverse of the shift, up to a function of the two eigenvalues. -/
noncomputable def back (β J m n : ℂ) (g : Fun) : Fun := fun i k =>
  b0 m n i (β + k) * g i k + bSW J m n i (β + k) * g (i - 1) (k - 1) + bNE J m n i (β + k) * g (i + 1) (k + 1) +
    bNW J m n i (β + k) * g (i - 1) (k + 1) + bSE J m n i (β + k) * g (i + 1) (k - 1)

end TwoReflections.Left
