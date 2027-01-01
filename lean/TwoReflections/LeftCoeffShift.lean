/-
"Two Reflections at Fixed Common Spin", the left problem: the coefficient identities behind the commutation of the shift `(m, n) → (m + 1, n + 1)`
with the two operators of `LeftGrid.lean`.
-/
import TwoReflections.LeftCoeff

namespace TwoReflections.Left

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable (J m n : ℂ) {l t : ℂ}

lemma shift_M_mm21 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    mW J (m + 1) l t * sSW J (l - 1) t =
    sSW J l t * mW J m (l - 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma shift_M_mp21 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    mW J (m + 1) l t * sNW J (l - 1) t =
    sNW J l t * mW J m (l - 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma shift_M_mm12 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    mS J (n + 1) l t * sSW J l (t - 1) =
    sSW J l t * mS J n (l - 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma shift_M_mz10 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t1 : 2 * t - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    mW J (m + 1) l t * 2 + mS J (n + 1) l t * sNW J l (t - 1) + mN J (n + 1) l t * sSW J l (t + 1) =
    2 * mW J m l t + sSW J l t * mN J n (l - 1) (t - 1) + sNW J l t * mS J n (l - 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t1 t2
  field_simp
  ring

lemma shift_M_mp12 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    mN J (n + 1) l t * sNW J l (t + 1) =
    sNW J l t * mN J n (l - 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma shift_M_zm01 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    mW J (m + 1) l t * sSE J (l - 1) t + mE J (m + 1) l t * sSW J (l + 1) t + mS J (n + 1) l t * 2 =
    2 * mS J n l t + sSW J l t * mE J m (l - 1) (t - 1) + sSE J l t * mW J m (l + 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma shift_M_zp01 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    mW J (m + 1) l t * sNE J (l - 1) t + mE J (m + 1) l t * sNW J (l + 1) t + mN J (n + 1) l t * 2 =
    2 * mN J n l t + sNE J l t * mW J m (l + 1) (t + 1) + sNW J l t * mE J m (l - 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma shift_M_pm12 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    mS J (n + 1) l t * sSE J l (t - 1) =
    sSE J l t * mS J n (l + 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma shift_M_pz10 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    mE J (m + 1) l t * 2 + mS J (n + 1) l t * sNE J l (t - 1) + mN J (n + 1) l t * sSE J l (t + 1) =
    2 * mE J m l t + sNE J l t * mS J n (l + 1) (t + 1) + sSE J l t * mN J n (l + 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1 t2
  field_simp
  ring

lemma shift_M_pp12 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    mN J (n + 1) l t * sNE J l (t + 1) =
    sNE J l t * mN J n (l + 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma shift_M_pm21 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    mE J (m + 1) l t * sSE J (l + 1) t =
    sSE J l t * mE J m (l + 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma shift_M_pp21 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    mE J (m + 1) l t * sNE J (l + 1) t =
    sNE J l t * mE J m (l + 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma shift_C_mm22 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    cSW J (m + 1) (n + 1) l t * sSW J (l - 1) (t - 1) =
    sSW J l t * cSW J m n (l - 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma shift_C_mz20 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t1 : 2 * t - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    cSW J (m + 1) (n + 1) l t * sNW J (l - 1) (t - 1) + cNW J (m + 1) (n + 1) l t * sSW J (l - 1) (t + 1) =
    sSW J l t * cNW J m n (l - 1) (t - 1) + sNW J l t * cSW J m n (l - 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t1 t2
  field_simp
  ring

lemma shift_C_mp22 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    cNW J (m + 1) (n + 1) l t * sNW J (l - 1) (t + 1) =
    sNW J l t * cNW J m n (l - 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma shift_C_mm11 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    c0 J (m + 1) (n + 1) l t * sSW J l t + cSW J (m + 1) (n + 1) l t * 2 =
    2 * cSW J m n l t + sSW J l t * c0 J m n (l - 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma shift_C_mp11 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    c0 J (m + 1) (n + 1) l t * sNW J l t + cNW J (m + 1) (n + 1) l t * 2 =
    2 * cNW J m n l t + sNW J l t * c0 J m n (l - 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma shift_C_zm02 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    cSW J (m + 1) (n + 1) l t * sSE J (l - 1) (t - 1) + cSE J (m + 1) (n + 1) l t * sSW J (l + 1) (t - 1) =
    sSW J l t * cSE J m n (l - 1) (t - 1) + sSE J l t * cSW J m n (l + 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma shift_C_zz00 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    c0 J (m + 1) (n + 1) l t * 2 + cSW J (m + 1) (n + 1) l t * sNE J (l - 1) (t - 1) + cNE J (m + 1) (n + 1) l t * sSW J (l + 1) (t + 1) + cNW J (m + 1) (n + 1) l t * sSE J (l - 1) (t + 1) + cSE J (m + 1) (n + 1) l t * sNW J (l + 1) (t - 1) =
    2 * c0 J m n l t + sSW J l t * cNE J m n (l - 1) (t - 1) + sNE J l t * cSW J m n (l + 1) (t + 1) + sNW J l t * cSE J m n (l - 1) (t + 1) + sSE J l t * cNW J m n (l + 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1 t2
  field_simp
  ring

lemma shift_C_zp02 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    cNE J (m + 1) (n + 1) l t * sNW J (l + 1) (t + 1) + cNW J (m + 1) (n + 1) l t * sNE J (l - 1) (t + 1) =
    sNE J l t * cNW J m n (l + 1) (t + 1) + sNW J l t * cNE J m n (l - 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma shift_C_pm11 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    c0 J (m + 1) (n + 1) l t * sSE J l t + cSE J (m + 1) (n + 1) l t * 2 =
    2 * cSE J m n l t + sSE J l t * c0 J m n (l + 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma shift_C_pp11 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    c0 J (m + 1) (n + 1) l t * sNE J l t + cNE J (m + 1) (n + 1) l t * 2 =
    2 * cNE J m n l t + sNE J l t * c0 J m n (l + 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma shift_C_pm22 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    cSE J (m + 1) (n + 1) l t * sSE J (l + 1) (t - 1) =
    sSE J l t * cSE J m n (l + 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma shift_C_pz20 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    cNE J (m + 1) (n + 1) l t * sSE J (l + 1) (t + 1) + cSE J (m + 1) (n + 1) l t * sNE J (l + 1) (t - 1) =
    sNE J l t * cSE J m n (l + 1) (t + 1) + sSE J l t * cNE J m n (l + 1) (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1 t2
  field_simp
  ring

lemma shift_C_pp22 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    cNE J (m + 1) (n + 1) l t * sNE J (l + 1) (t + 1) =
    sNE J l t * cNE J m n (l + 1) (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

end TwoReflections.Left
