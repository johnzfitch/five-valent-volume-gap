/-
"Two Reflections at Fixed Common Spin", the left problem. Raising after lowering. The coefficient identities were written by a script.
-/
import TwoReflections.LeftLow

namespace TwoReflections.Left

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 8000

lemma raise_low_mm_z (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    rW m l * lW J m (l - 1) t =
    (mW J m l t * mW J m (l - 1) t) := by
  low_unfold
  field_simp
  ring

lemma raise_low_m_m (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    rW m l * lS J n (l - 1) t + rS n t * lW J m l (t - 1) =
    (-4 * J ^ 2) * (cSW J m n l t) + (mW J m l t * mS J n (l - 1) t + mS J n l t * mW J m l (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma raise_low_m_p (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    rW m l * lN J n (l - 1) t + rN n t * lW J m l (t + 1) =
    (-4 * J ^ 2) * (cNW J m n l t) + (mW J m l t * mN J n (l - 1) t + mN J n l t * mW J m l (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma raise_low_z_mm (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    rS n t * lS J n l (t - 1) =
    (mS J n l t * mS J n l (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma raise_low_z_z (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    rW m l * lE J m (l - 1) t + rE m l * lW J m (l + 1) t + rS n t * lN J n l (t - 1) + rN n t * lS J n l (t + 1) =
    4 * J ^ 4 * (1) + (-4 * J ^ 2) * (c0 J m n l t) + (mW J m l t * mE J m (l - 1) t + mE J m l t * mW J m (l + 1) t + mS J n l t * mN J n l (t - 1) + mN J n l t * mS J n l (t + 1)) := by
  low_unfold
  have l0' : 2 * l + 1 ≠ 0 := by rwa [mul_comm] at l0
  have l1' : 2 * l - 1 ≠ 0 := by rwa [mul_comm] at l1
  have l2' : 2 * l + 3 ≠ 0 := by rwa [mul_comm] at l2
  have t0' : 2 * t + 1 ≠ 0 := by rwa [mul_comm] at t0
  have t1' : 2 * t - 1 ≠ 0 := by rwa [mul_comm] at t1
  have t2' : 2 * t + 3 ≠ 0 := by rwa [mul_comm] at t2
  field_simp
  ring

lemma raise_low_z_pp (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    rN n t * lN J n l (t + 1) =
    (mN J n l t * mN J n l (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma raise_low_p_m (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    rE m l * lS J n (l + 1) t + rS n t * lE J m l (t - 1) =
    (-4 * J ^ 2) * (cSE J m n l t) + (mE J m l t * mS J n (l + 1) t + mS J n l t * mE J m l (t - 1)) := by
  low_unfold
  field_simp
  ring

lemma raise_low_p_p (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    rE m l * lN J n (l + 1) t + rN n t * lE J m l (t + 1) =
    (-4 * J ^ 2) * (cNE J m n l t) + (mE J m l t * mN J n (l + 1) t + mN J n l t * mE J m l (t + 1)) := by
  low_unfold
  field_simp
  ring

lemma raise_low_pp_z (J m n : ℂ) {l t : ℂ} (l0 : l * 2 + 1 ≠ 0) (l1 : l * 2 - 1 ≠ 0) (l2 : l * 2 + 3 ≠ 0) (t0 : t * 2 + 1 ≠ 0) (t1 : t * 2 - 1 ≠ 0) (t2 : t * 2 + 3 ≠ 0) :
    rE m l * lE J m (l + 1) t =
    (mE J m l t * mE J m (l + 1) t) := by
  low_unfold
  field_simp
  ring

/-- **Raising after lowering.** -/
theorem raise_low {J m n : ℂ} (β : ℂ) (g : Fun) (i k : ℤ) (t0 : 2 * (β + k) + 1 ≠ 0) (t1 : 2 * (β + k) - 1 ≠ 0) (t2 : 2 * (β + k) + 3 ≠ 0) :
    raise β m n (lower' β J m n g) i k = 4 * J ^ 4 * g i k - 4 * J ^ 2 * opC β J m n g i k + opM β J m n (opM β J m n g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  rw [mul_comm] at l0 l1 l2 t0 t1 t2
  simp only [lower', raise, opC, opM, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc]
  linear_combination g (i - 1 - 1) k * raise_low_mm_z J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1) (k - 1) * raise_low_m_m J m n l0 l1 l2 t0 t1 t2 +
    g (i - 1) (k + 1) * raise_low_m_p J m n l0 l1 l2 t0 t1 t2 +
    g i (k - 1 - 1) * raise_low_z_mm J m n l0 l1 l2 t0 t1 t2 +
    g i k * raise_low_z_z J m n l0 l1 l2 t0 t1 t2 +
    g i (k + 1 + 1) * raise_low_z_pp J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1) (k - 1) * raise_low_p_m J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1) (k + 1) * raise_low_p_p J m n l0 l1 l2 t0 t1 t2 +
    g (i + 1 + 1) k * raise_low_pp_z J m n l0 l1 l2 t0 t1 t2

end TwoReflections.Left
