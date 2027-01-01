/-
"Two Reflections at Fixed Common Spin", the left problem. The shift commutes with the lowering operator. The coefficient identities were written by a script.
-/
import TwoReflections.LeftLow

namespace TwoReflections.Left

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 8000

lemma low_shift_mm_m (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lW J (m + 1) l t * sSW J (l - 1) t =
    (sSW (J - 1) l t * lW J m (l - 1) (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma low_shift_mm_p (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lW J (m + 1) l t * sNW J (l - 1) t =
    (sNW (J - 1) l t * lW J m (l - 1) (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma low_shift_m_mm (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lS J (n + 1) l t * sSW J l (t - 1) =
    (sSW (J - 1) l t * lS J n (l - 1) (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma low_shift_m_z (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lW J (m + 1) l t * (2 : ℂ) + lS J (n + 1) l t * sNW J l (t - 1) + lN J (n + 1) l t * sSW J l (t + 1) =
    ((2 : ℂ) * lW J m l t + sSW (J - 1) l t * lN J n (l - 1) (t - 1) + sNW (J - 1) l t * lS J n (l - 1) (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma low_shift_m_pp (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lN J (n + 1) l t * sNW J l (t + 1) =
    (sNW (J - 1) l t * lN J n (l - 1) (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma low_shift_z_m (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lW J (m + 1) l t * sSE J (l - 1) t + lE J (m + 1) l t * sSW J (l + 1) t + lS J (n + 1) l t * (2 : ℂ) =
    ((2 : ℂ) * lS J n l t + sSW (J - 1) l t * lE J m (l - 1) (t - 1) + sSE (J - 1) l t * lW J m (l + 1) (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma low_shift_z_p (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lW J (m + 1) l t * sNE J (l - 1) t + lE J (m + 1) l t * sNW J (l + 1) t + lN J (n + 1) l t * (2 : ℂ) =
    ((2 : ℂ) * lN J n l t + sNE (J - 1) l t * lW J m (l + 1) (t + 1) + sNW (J - 1) l t * lE J m (l - 1) (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma low_shift_p_mm (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lS J (n + 1) l t * sSE J l (t - 1) =
    (sSE (J - 1) l t * lS J n (l + 1) (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma low_shift_p_z (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lE J (m + 1) l t * (2 : ℂ) + lS J (n + 1) l t * sNE J l (t - 1) + lN J (n + 1) l t * sSE J l (t + 1) =
    ((2 : ℂ) * lE J m l t + sNE (J - 1) l t * lS J n (l + 1) (t + 1) + sSE (J - 1) l t * lN J n (l + 1) (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma low_shift_p_pp (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lN J (n + 1) l t * sNE J l (t + 1) =
    (sNE (J - 1) l t * lN J n (l + 1) (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma low_shift_pp_m (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lE J (m + 1) l t * sSE J (l + 1) t =
    (sSE (J - 1) l t * lE J m (l + 1) (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma low_shift_pp_p (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lE J (m + 1) l t * sNE J (l + 1) t =
    (sNE (J - 1) l t * lE J m (l + 1) (t + 1)) := by
  low_unfold
  field_simp
  ring

/-- **The shift commutes with the lowering operator.** -/
theorem low_shift {J m n : ℂ} (β : ℂ) (g : Fun) (i k : ℤ) (t0 : 2 * (β + k) + 1 ≠ 0) (t1 : 2 * (β + k) - 1 ≠ 0) (t2 : 2 * (β + k) + 3 ≠ 0) :
    lower' β J (m + 1) (n + 1) (shift β J g) i k = shift β (J - 1) (lower' β J m n g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  rw [mul_comm] at l0 l1 l2 t0 t1 t2
  simp only [lower', shift, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc]
  linear_combination g (i - 1 - 1) (k - 1) * low_shift_mm_m J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1 - 1) (k + 1) * low_shift_mm_p J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1) (k - 1 - 1) * low_shift_m_mm J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1) k * low_shift_m_z J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1) (k + 1 + 1) * low_shift_m_pp J m n l0 l1 l2 t0 t1 t2 +
    g i (k - 1) * low_shift_z_m J m n l0 l1 l2 t0 t1 t2 +
    g i (k + 1) * low_shift_z_p J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1) (k - 1 - 1) * low_shift_p_mm J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1) k * low_shift_p_z J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1) (k + 1 + 1) * low_shift_p_pp J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1 + 1) (k - 1) * low_shift_pp_m J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1 + 1) (k + 1) * low_shift_pp_p J m n l0 l1 l2 t0 t1 t2

end TwoReflections.Left
