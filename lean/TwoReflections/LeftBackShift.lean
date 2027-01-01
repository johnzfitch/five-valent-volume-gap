/-
"Two Reflections at Fixed Common Spin", the left problem. The inverse shift. The coefficient identities were written by a script.
-/
import TwoReflections.LeftBackShiftA

namespace TwoReflections.Left

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 8000

set_option maxHeartbeats 2000000 in
lemma back_shift_z_z (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    b0 m n l t * (2 : ℂ) + bSW J m n l t * sNE J (l - 1) (t - 1) + bNE J m n l t * sSW J (l + 1) (t + 1) + bNW J m n l t * sSE J (l - 1) (t + 1) + bSE J m n l t * sNW J (l + 1) (t - 1) =
    (m + n + 1) ^ 4 * (1) + (-2 * (m + n + 1) ^ 2) * (c0 J m n l t) + (c0 J m n l t * c0 J m n l t + cSW J m n l t * cNE J m n (l - 1) (t - 1) + cNE J m n l t * cSW J m n (l + 1) (t + 1) + cNW J m n l t * cSE J m n (l - 1) (t + 1) + cSE J m n l t * cNW J m n (l + 1) (t - 1)) + (-1) * (mW J m l t * mE J m (l - 1) t + mE J m l t * mW J m (l + 1) t + mS J n l t * mN J n l (t - 1) + mN J n l t * mS J n l (t + 1)) := by
  low_unfold
  have l0' : 2 * l + 1 ≠ 0 := by rwa [mul_comm] at l0
  have l1' : 2 * l - 1 ≠ 0 := by rwa [mul_comm] at l1
  have l2' : 2 * l + 3 ≠ 0 := by rwa [mul_comm] at l2
  have t0' : 2 * t + 1 ≠ 0 := by rwa [mul_comm] at t0
  have t1' : 2 * t - 1 ≠ 0 := by rwa [mul_comm] at t1
  have t2' : 2 * t + 3 ≠ 0 := by rwa [mul_comm] at t2
  field_simp
  ring

lemma back_shift_z_pp (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    bNE J m n l t * sNW J (l + 1) (t + 1) + bNW J m n l t * sNE J (l - 1) (t + 1) =
    (cNE J m n l t * cNW J m n (l + 1) (t + 1) + cNW J m n l t * cNE J m n (l - 1) (t + 1)) + (-1) * (mN J n l t * mN J n l (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma back_shift_p_m (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    b0 m n l t * sSE J l t + bSE J m n l t * (2 : ℂ) =
    (-2 * (m + n + 1) ^ 2) * (cSE J m n l t) + (c0 J m n l t * cSE J m n l t + cSE J m n l t * c0 J m n (l + 1) (t - 1)) + (-1) * (mE J m l t * mS J n (l + 1) t + mS J n l t * mE J m l (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma back_shift_p_p (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    b0 m n l t * sNE J l t + bNE J m n l t * (2 : ℂ) =
    (-2 * (m + n + 1) ^ 2) * (cNE J m n l t) + (c0 J m n l t * cNE J m n l t + cNE J m n l t * c0 J m n (l + 1) (t + 1)) + (-1) * (mE J m l t * mN J n (l + 1) t + mN J n l t * mE J m l (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma back_shift_pp_mm (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    bSE J m n l t * sSE J (l + 1) (t - 1) =
    (cSE J m n l t * cSE J m n (l + 1) (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma back_shift_pp_z (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    bNE J m n l t * sSE J (l + 1) (t + 1) + bSE J m n l t * sNE J (l + 1) (t - 1) =
    (cNE J m n l t * cSE J m n (l + 1) (t + 1) + cSE J m n l t * cNE J m n (l + 1) (t - 1)) + (-1) * (mE J m l t * mE J m (l + 1) t) := by
  low_unfold
  field_simp
  ring

lemma back_shift_pp_pp (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    bNE J m n l t * sNE J (l + 1) (t + 1) =
    (cNE J m n l t * cNE J m n (l + 1) (t + 1)) := by
  low_unfold
  field_simp
  ring

/-- **The inverse shift.** -/
theorem back_shift {J m n : ℂ} (β : ℂ) (g : Fun) (i k : ℤ) (t0 : 2 * (β + k) + 1 ≠ 0) (t1 : 2 * (β + k) - 1 ≠ 0) (t2 : 2 * (β + k) + 3 ≠ 0) :
    back β J m n (shift β J g) i k = (m + n + 1) ^ 4 * g i k - 2 * (m + n + 1) ^ 2 * opC β J m n g i k + opC β J m n (opC β J m n g) i k -
      opM β J m n (opM β J m n g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  rw [mul_comm] at l0 l1 l2 t0 t1 t2
  simp only [back, shift, opC, opM, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc]
  linear_combination g (i - 1 - 1) (k - 1 - 1) * back_shift_mm_mm J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1 - 1) k * back_shift_mm_z J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1 - 1) (k + 1 + 1) * back_shift_mm_pp J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1) (k - 1) * back_shift_m_m J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1) (k + 1) * back_shift_m_p J m n l0 l1 l2 t0 t1 t2 +
    g i (k - 1 - 1) * back_shift_z_mm J m n l0 l1 l2 t0 t1 t2 +
    g i k * back_shift_z_z J m n l0 l1 l2 t0 t1 t2 +
    g i (k + 1 + 1) * back_shift_z_pp J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1) (k - 1) * back_shift_p_m J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1) (k + 1) * back_shift_p_p J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1 + 1) (k - 1 - 1) * back_shift_pp_mm J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1 + 1) k * back_shift_pp_z J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1 + 1) (k + 1 + 1) * back_shift_pp_pp J m n l0 l1 l2 t0 t1 t2

end TwoReflections.Left
