/-
"Two Reflections at Fixed Common Spin", the left problem: the four commutation relations in the first row `t = 1 / 2` for the charge `n = -1 / 2`.
-/
import TwoReflections.LeftGrid
import TwoReflections.LeftCoeffNeg

namespace TwoReflections.Left

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {β J m : ℂ} {g : Fun} {i k : ℤ}

theorem raise_opM_neg (hk : β + k = 1 / 2) (hg : ∀ i j, j < k → g i j = 0) :
    opM β (J + 1) m (-1 / 2) (raise β m (-1 / 2) g) i k = raise β m (-1 / 2) (opM β J m (-1 / 2) g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  have t0 : 2 * (1 / 2 : ℂ) + 1 ≠ 0 := by norm_num
  have t2 : 2 * (1 / 2 : ℂ) + 3 ≠ 0 := by norm_num
  have e1 : ∀ i, g i (k - 1) = 0 := fun i => hg i _ (by omega)
  have e2 : ∀ i, g i (k - 1 - 1) = 0 := fun i => hg i _ (by omega)
  simp only [opM, raise, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc, hk, e1, e2,
    mul_zero, add_zero, zero_add]
  linear_combination g (i - 1 - 1) k * raise_M_mz20 J m l0 t0 l1 +
    g (i - 1) (k + 1) * raise_M_mp11 J m (-1 / 2) l0 t0 l1 t2 +
    g i k * raise_M_zz00_neg J m l0 l1 l2 +
    g i (k + 1 + 1) * raise_M_zp02 J (-1 / 2) l0 t0 t2 +
    g (i + 1) (k + 1) * raise_M_pp11 J m (-1 / 2) l0 t0 l2 t2 +
    g (i + 1 + 1) k * raise_M_pz20 J m l0 t0 l2

theorem raise_opC_neg (hk : β + k = 1 / 2) (hg : ∀ i j, j < k → g i j = 0) :
    opC β (J + 1) m (-1 / 2) (raise β m (-1 / 2) g) i k = raise β m (-1 / 2) (opC β J m (-1 / 2) g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  have t0 : 2 * (1 / 2 : ℂ) + 1 ≠ 0 := by norm_num
  have t2 : 2 * (1 / 2 : ℂ) + 3 ≠ 0 := by norm_num
  have e1 : ∀ i, g i (k - 1) = 0 := fun i => hg i _ (by omega)
  have e2 : ∀ i, g i (k - 1 - 1) = 0 := fun i => hg i _ (by omega)
  simp only [opC, raise, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc, hk, e1, e2,
    mul_zero, add_zero, zero_add]
  linear_combination g (i - 1 - 1) (k + 1) * raise_C_mp21 J m (-1 / 2) l0 t0 l1 +
    g (i - 1) k * raise_C_mz10_neg J m l0 l1 +
    g (i - 1) (k + 1 + 1) * raise_C_mp12 J m (-1 / 2) l0 t0 t2 +
    g i (k + 1) * raise_C_zp01 J m (-1 / 2) l0 t0 l1 l2 t2 +
    g (i + 1) k * raise_C_pz10_neg J m l0 l2 +
    g (i + 1) (k + 1 + 1) * raise_C_pp12 J m (-1 / 2) l0 t0 t2 +
    g (i + 1 + 1) (k + 1) * raise_C_pp21 J m (-1 / 2) l0 t0 l2

theorem shift_opM_neg (hk : β + k = 1 / 2) (hg : ∀ i j, j < k → g i j = 0)
    (h1 : ((i : ℂ) + 1 / 2 - J) * (i - 1 / 2 - J) = 0) (h2 : (J - i - 1 / 2) * g (i + 1) k = 0) (h3 : g (i + 1 + 1) k = 0) :
    opM β J (m + 1) (-1 / 2 + 1) (shift β J g) i k = shift β J (opM β J m (-1 / 2) g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  have t0 : 2 * (1 / 2 : ℂ) + 1 ≠ 0 := by norm_num
  have t2 : 2 * (1 / 2 : ℂ) + 3 ≠ 0 := by norm_num
  have e1 : ∀ i, g i (k - 1) = 0 := fun i => hg i _ (by omega)
  have e2 : ∀ i, g i (k - 1 - 1) = 0 := fun i => hg i _ (by omega)
  simp only [opM, shift, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc, hk, e1, e2, h3,
    mul_zero, add_zero, zero_add]
  linear_combination g (i - 1 - 1) (k + 1) * shift_M_mp21 J m l0 t0 l1 t2 +
    g (i - 1) k * ((J - (i : ℂ) + 3 / 2) * ((i : ℂ) + J + 1 / 2) / (2 * (2 * (i : ℂ) + 1))) * h1 +
    g (i - 1) k * shift_M_mz10_neg J m l0 l1 +
    g (i - 1) (k + 1 + 1) * shift_M_mp12 J (-1 / 2) l0 t0 l1 t2 +
    g i (k + 1) * shift_M_zp01 J m (-1 / 2) l0 t0 l1 l2 t2 +
    (-((J + (i : ℂ) + 1 / 2) * (J + (i : ℂ) + 3 / 2) * ((i : ℂ) + J + 5 / 2)) / (2 * (2 * (i : ℂ) + 1))) * h2 +
    g (i + 1) k * shift_M_pz10_neg J m l0 l2 +
    g (i + 1) (k + 1 + 1) * shift_M_pp12 J (-1 / 2) l0 t0 l2 t2 +
    g (i + 1 + 1) (k + 1) * shift_M_pp21 J m l0 t0 l2 t2

theorem shift_opC_neg (hk : β + k = 1 / 2) (hg : ∀ i j, j < k → g i j = 0)
    (h1 : ((i : ℂ) + 1 / 2 - J) * (i - 1 / 2 - J) = 0) (h2 : (J - i - 1 / 2) * g (i + 1) k = 0) (h3 : g (i + 1 + 1) k = 0) :
    opC β J (m + 1) (-1 / 2 + 1) (shift β J g) i k = shift β J (opC β J m (-1 / 2) g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  have t0 : 2 * (1 / 2 : ℂ) + 1 ≠ 0 := by norm_num
  have t2 : 2 * (1 / 2 : ℂ) + 3 ≠ 0 := by norm_num
  have e1 : ∀ i, g i (k - 1) = 0 := fun i => hg i _ (by omega)
  have e2 : ∀ i, g i (k - 1 - 1) = 0 := fun i => hg i _ (by omega)
  simp only [opC, shift, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc, hk, e1, e2, h3,
    mul_zero, add_zero, zero_add]
  linear_combination g (i - 1 - 1) k * (-(((i : ℂ) - 1 - m) * (J - (i : ℂ) + 3 / 2) * (J - (i : ℂ) + 5 / 2)) / (2 * (2 * (i : ℂ) + 1) * (2 * (i : ℂ) - 1))) * h1 +
    g (i - 1 - 1) k * shift_C_mz20_neg J m l0 l1 +
    g (i - 1 - 1) (k + 1 + 1) * shift_C_mp22 J m (-1 / 2) l0 t0 l1 t2 +
    g (i - 1) (k + 1) * shift_C_mp11 J m (-1 / 2) l0 t0 l1 t2 +
    g i k * (-(((i : ℂ) + m) * ((i : ℂ) + J + 1 / 2) * ((i : ℂ) + J + 3 / 2)) / (2 * (2 * (i : ℂ) + 1) * (2 * (i : ℂ) - 1)) + (J + (i : ℂ) + 1 / 2) * (J + (i : ℂ) + 3 / 2) * ((i : ℂ) + 1 - m) / (2 * (2 * (i : ℂ) + 1) * (2 * (i : ℂ) + 3))) * h1 +
    g i k * shift_C_zz00_neg J m l0 l1 l2 +
    g i (k + 1 + 1) * shift_C_zp02 J m (-1 / 2) l0 t0 l1 l2 t2 +
    g (i + 1) (k + 1) * shift_C_pp11 J m (-1 / 2) l0 t0 l2 t2 +
    g (i + 1 + 1) (k + 1 + 1) * shift_C_pp22 J m (-1 / 2) l0 t0 l2 t2

end TwoReflections.Left
