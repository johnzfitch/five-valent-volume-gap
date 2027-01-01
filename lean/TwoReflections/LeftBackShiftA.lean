/-
"Two Reflections at Fixed Common Spin", the left problem: the inverse of the shift, the first half of the coefficients.
-/
import TwoReflections.LeftLow

namespace TwoReflections.Left

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 8000

lemma back_shift_mm_mm (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    bSW J m n l t * sSW J (l - 1) (t - 1) =
    (cSW J m n l t * cSW J m n (l - 1) (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma back_shift_mm_z (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    bSW J m n l t * sNW J (l - 1) (t - 1) + bNW J m n l t * sSW J (l - 1) (t + 1) =
    (cSW J m n l t * cNW J m n (l - 1) (t - 1) + cNW J m n l t * cSW J m n (l - 1) (t + 1)) + (-1) * (mW J m l t * mW J m (l - 1) t) := by
  low_unfold
  field_simp
  ring

lemma back_shift_mm_pp (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    bNW J m n l t * sNW J (l - 1) (t + 1) =
    (cNW J m n l t * cNW J m n (l - 1) (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma back_shift_m_m (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    b0 m n l t * sSW J l t + bSW J m n l t * (2 : ℂ) =
    (-2 * (m + n + 1) ^ 2) * (cSW J m n l t) + (c0 J m n l t * cSW J m n l t + cSW J m n l t * c0 J m n (l - 1) (t - 1)) + (-1) * (mW J m l t * mS J n (l - 1) t + mS J n l t * mW J m l (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma back_shift_m_p (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    b0 m n l t * sNW J l t + bNW J m n l t * (2 : ℂ) =
    (-2 * (m + n + 1) ^ 2) * (cNW J m n l t) + (c0 J m n l t * cNW J m n l t + cNW J m n l t * c0 J m n (l - 1) (t + 1)) + (-1) * (mW J m l t * mN J n (l - 1) t + mN J n l t * mW J m l (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma back_shift_z_mm (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    bSW J m n l t * sSE J (l - 1) (t - 1) + bSE J m n l t * sSW J (l + 1) (t - 1) =
    (cSW J m n l t * cSE J m n (l - 1) (t - 1) + cSE J m n l t * cSW J m n (l + 1) (t - 1)) + (-1) * (mS J n l t * mS J n l (t - 1)) := by
  low_unfold
  field_simp
  ring

end TwoReflections.Left
