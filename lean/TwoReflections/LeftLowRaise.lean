/-
"Two Reflections at Fixed Common Spin", the left problem. Lowering after raising. The coefficient identities were written by a script.
-/
import TwoReflections.LeftLow

namespace TwoReflections.Left

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 8000

lemma low_raise_mm_z (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lW (J + 1) m l t * rW m (l - 1) =
    (mW J m l t * mW J m (l - 1) t) := by
  low_unfold
  field_simp
  ring

lemma low_raise_m_m (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lW (J + 1) m l t * rS n t + lS (J + 1) n l t * rW m l =
    (-4 * (J + 1) ^ 2) * (cSW J m n l t) + (mW J m l t * mS J n (l - 1) t + mS J n l t * mW J m l (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma low_raise_m_p (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lW (J + 1) m l t * rN n t + lN (J + 1) n l t * rW m l =
    (-4 * (J + 1) ^ 2) * (cNW J m n l t) + (mW J m l t * mN J n (l - 1) t + mN J n l t * mW J m l (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma low_raise_z_mm (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lS (J + 1) n l t * rS n (t - 1) =
    (mS J n l t * mS J n l (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma low_raise_z_z (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lW (J + 1) m l t * rE m (l - 1) + lE (J + 1) m l t * rW m (l + 1) + lS (J + 1) n l t * rN n (t - 1) + lN (J + 1) n l t * rS n (t + 1) =
    4 * (J + 1) ^ 4 * (1) + (-4 * (J + 1) ^ 2) * (c0 J m n l t) + (mW J m l t * mE J m (l - 1) t + mE J m l t * mW J m (l + 1) t + mS J n l t * mN J n l (t - 1) + mN J n l t * mS J n l (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma low_raise_z_pp (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lN (J + 1) n l t * rN n (t + 1) =
    (mN J n l t * mN J n l (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma low_raise_p_m (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lE (J + 1) m l t * rS n t + lS (J + 1) n l t * rE m l =
    (-4 * (J + 1) ^ 2) * (cSE J m n l t) + (mE J m l t * mS J n (l + 1) t + mS J n l t * mE J m l (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma low_raise_p_p (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lE (J + 1) m l t * rN n t + lN (J + 1) n l t * rE m l =
    (-4 * (J + 1) ^ 2) * (cNE J m n l t) + (mE J m l t * mN J n (l + 1) t + mN J n l t * mE J m l (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma low_raise_pp_z (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    lE (J + 1) m l t * rE m (l + 1) =
    (mE J m l t * mE J m (l + 1) t) := by
  low_unfold
  field_simp
  ring

/-- **Lowering after raising.** -/
theorem low_raise {J m n : ℂ} (β : ℂ) (g : Fun) (i k : ℤ) (t0 : 2 * (β + k) + 1 ≠ 0) (t1 : 2 * (β + k) - 1 ≠ 0) (t2 : 2 * (β + k) + 3 ≠ 0) :
    lower' β (J + 1) m n (raise β m n g) i k = 4 * (J + 1) ^ 4 * g i k - 4 * (J + 1) ^ 2 * opC β J m n g i k + opM β J m n (opM β J m n g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  rw [mul_comm] at l0 l1 l2 t0 t1 t2
  simp only [lower', raise, opC, opM, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc]
  linear_combination g (i - 1 - 1) k * low_raise_mm_z J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1) (k - 1) * low_raise_m_m J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1) (k + 1) * low_raise_m_p J m n l0 l1 l2 t0 t1 t2 +
    g i (k - 1 - 1) * low_raise_z_mm J m n l0 l1 l2 t0 t1 t2 +
    g i k * low_raise_z_z J m n l0 l1 l2 t0 t1 t2 +
    g i (k + 1 + 1) * low_raise_z_pp J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1) (k - 1) * low_raise_p_m J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1) (k + 1) * low_raise_p_p J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1 + 1) k * low_raise_pp_z J m n l0 l1 l2 t0 t1 t2

end TwoReflections.Left
