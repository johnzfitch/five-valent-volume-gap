/-
"Two Reflections at Fixed Common Spin", the left problem: the coefficient identities in the row `t = 1 / 2` for the charge `n = -1 / 2`.
-/
import TwoReflections.LeftCoeffShift

namespace TwoReflections.Left

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable (J m : ℂ) {l : ℂ}

lemma raise_M_zz00_neg (l0 : 2 * l + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    mW (J + 1) m l (1 / 2) * rE m (l - 1) + mE (J + 1) m l (1 / 2) * rW m (l + 1) + mS (J + 1) (-1 / 2) l (1 / 2) * rN (-1 / 2) ((1 / 2) - 1) + mN (J + 1) (-1 / 2) l (1 / 2) * rS (-1 / 2) ((1 / 2) + 1) =
    rW m l * mE J m (l - 1) (1 / 2) + rE m l * mW J m (l + 1) (1 / 2) + rS (-1 / 2) (1 / 2) * mN J (-1 / 2) l ((1 / 2) - 1) + rN (-1 / 2) (1 / 2) * mS J (-1 / 2) l ((1 / 2) + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  norm_num
  try field_simp
  try ring

lemma raise_C_mz10_neg (l0 : 2 * l + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) :
    c0 (J + 1) m (-1 / 2) l (1 / 2) * rW m l + cSW (J + 1) m (-1 / 2) l (1 / 2) * rN (-1 / 2) ((1 / 2) - 1) + cNW (J + 1) m (-1 / 2) l (1 / 2) * rS (-1 / 2) ((1 / 2) + 1) =
    rW m l * c0 J m (-1 / 2) (l - 1) (1 / 2) + rS (-1 / 2) (1 / 2) * cNW J m (-1 / 2) l ((1 / 2) - 1) + rN (-1 / 2) (1 / 2) * cSW J m (-1 / 2) l ((1 / 2) + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  norm_num
  try field_simp
  try ring

lemma raise_C_pz10_neg (l0 : 2 * l + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    c0 (J + 1) m (-1 / 2) l (1 / 2) * rE m l + cNE (J + 1) m (-1 / 2) l (1 / 2) * rS (-1 / 2) ((1 / 2) + 1) + cSE (J + 1) m (-1 / 2) l (1 / 2) * rN (-1 / 2) ((1 / 2) - 1) =
    rE m l * c0 J m (-1 / 2) (l + 1) (1 / 2) + rS (-1 / 2) (1 / 2) * cNE J m (-1 / 2) l ((1 / 2) - 1) + rN (-1 / 2) (1 / 2) * cSE J m (-1 / 2) l ((1 / 2) + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  norm_num
  try field_simp
  try ring

lemma shift_M_mz10_neg (l0 : 2 * l + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) :
    mW J (m + 1) l (1 / 2) * 2 + mS J ((-1 / 2) + 1) l (1 / 2) * sNW J l ((1 / 2) - 1) + mN J ((-1 / 2) + 1) l (1 / 2) * sSW J l ((1 / 2) + 1) =
    2 * mW J m l (1 / 2) + sSW J l (1 / 2) * mN J (-1 / 2) (l - 1) ((1 / 2) - 1) + sNW J l (1 / 2) * mS J (-1 / 2) (l - 1) ((1 / 2) + 1) + ((l + 1 / 2 - J) * (l - 1 / 2 - J)) * ((J - l + 3 / 2) * (l + J + 1 / 2) / (2 * (2 * l + 1))) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  norm_num
  try field_simp
  try ring

lemma shift_M_pz10_neg (l0 : 2 * l + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    mE J (m + 1) l (1 / 2) * 2 + mS J ((-1 / 2) + 1) l (1 / 2) * sNE J l ((1 / 2) - 1) + mN J ((-1 / 2) + 1) l (1 / 2) * sSE J l ((1 / 2) + 1) =
    2 * mE J m l (1 / 2) + sNE J l (1 / 2) * mS J (-1 / 2) (l + 1) ((1 / 2) + 1) + sSE J l (1 / 2) * mN J (-1 / 2) (l + 1) ((1 / 2) - 1) + (J - l - 1 / 2) * (-((J + l + 1 / 2) * (J + l + 3 / 2) * (l + J + 5 / 2)) / (2 * (2 * l + 1))) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  norm_num
  try field_simp
  try ring

lemma shift_C_mz20_neg (l0 : 2 * l + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) :
    cSW J (m + 1) ((-1 / 2) + 1) l (1 / 2) * sNW J (l - 1) ((1 / 2) - 1) + cNW J (m + 1) ((-1 / 2) + 1) l (1 / 2) * sSW J (l - 1) ((1 / 2) + 1) =
    sSW J l (1 / 2) * cNW J m (-1 / 2) (l - 1) ((1 / 2) - 1) + sNW J l (1 / 2) * cSW J m (-1 / 2) (l - 1) ((1 / 2) + 1) + ((l + 1 / 2 - J) * (l - 1 / 2 - J)) * (-((l - 1 - m) * (J - l + 3 / 2) * (J - l + 5 / 2)) / (2 * (2 * l + 1) * (2 * l - 1))) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  norm_num
  try field_simp
  try ring

lemma shift_C_zz00_neg (l0 : 2 * l + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    c0 J (m + 1) ((-1 / 2) + 1) l (1 / 2) * 2 + cSW J (m + 1) ((-1 / 2) + 1) l (1 / 2) * sNE J (l - 1) ((1 / 2) - 1) + cNE J (m + 1) ((-1 / 2) + 1) l (1 / 2) * sSW J (l + 1) ((1 / 2) + 1) + cNW J (m + 1) ((-1 / 2) + 1) l (1 / 2) * sSE J (l - 1) ((1 / 2) + 1) + cSE J (m + 1) ((-1 / 2) + 1) l (1 / 2) * sNW J (l + 1) ((1 / 2) - 1) =
    2 * c0 J m (-1 / 2) l (1 / 2) + sSW J l (1 / 2) * cNE J m (-1 / 2) (l - 1) ((1 / 2) - 1) + sNE J l (1 / 2) * cSW J m (-1 / 2) (l + 1) ((1 / 2) + 1) + sNW J l (1 / 2) * cSE J m (-1 / 2) (l - 1) ((1 / 2) + 1) + sSE J l (1 / 2) * cNW J m (-1 / 2) (l + 1) ((1 / 2) - 1) + ((l + 1 / 2 - J) * (l - 1 / 2 - J)) * (-((l + m) * (l + J + 1 / 2) * (l + J + 3 / 2)) / (2 * (2 * l + 1) * (2 * l - 1)) + (J + l + 1 / 2) * (J + l + 3 / 2) * (l + 1 - m) / (2 * (2 * l + 1) * (2 * l + 3))) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  norm_num
  try field_simp
  try ring

end TwoReflections.Left
