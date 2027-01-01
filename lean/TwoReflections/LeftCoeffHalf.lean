/-
"Two Reflections at Fixed Common Spin", the left problem: the coefficient identities of the raising operator in the row `t = n = 1 / 2`. There the
general identities would divide by zero, but the links to the row `t - 1` are absent.
-/
import TwoReflections.LeftCoeff

namespace TwoReflections.Left

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable (J m : ℂ) {l : ℂ}

lemma raise_M_mm11_half (l0 : 2 * l + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) :
    mW (J + 1) m l (1 / 2) * rS (1 / 2) (1 / 2) + mS (J + 1) (1 / 2) l (1 / 2) * rW m l =
    rW m l * mS J (1 / 2) (l - 1) (1 / 2) + rS (1 / 2) (1 / 2) * mW J m l ((1 / 2) - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  norm_num
  try field_simp
  try ring

lemma raise_M_zm02_half (l0 : 2 * l + 1 ≠ 0) :
    mS (J + 1) (1 / 2) l (1 / 2) * rS (1 / 2) ((1 / 2) - 1) =
    rS (1 / 2) (1 / 2) * mS J (1 / 2) l ((1 / 2) - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0
  norm_num
  try field_simp
  try ring

lemma raise_M_zz00_half (l0 : 2 * l + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    mW (J + 1) m l (1 / 2) * rE m (l - 1) + mE (J + 1) m l (1 / 2) * rW m (l + 1) + mS (J + 1) (1 / 2) l (1 / 2) * rN (1 / 2) ((1 / 2) - 1) + mN (J + 1) (1 / 2) l (1 / 2) * rS (1 / 2) ((1 / 2) + 1) =
    rW m l * mE J m (l - 1) (1 / 2) + rE m l * mW J m (l + 1) (1 / 2) + rS (1 / 2) (1 / 2) * mN J (1 / 2) l ((1 / 2) - 1) + rN (1 / 2) (1 / 2) * mS J (1 / 2) l ((1 / 2) + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  norm_num
  try field_simp
  try ring

lemma raise_M_pm11_half (l0 : 2 * l + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    mE (J + 1) m l (1 / 2) * rS (1 / 2) (1 / 2) + mS (J + 1) (1 / 2) l (1 / 2) * rE m l =
    rE m l * mS J (1 / 2) (l + 1) (1 / 2) + rS (1 / 2) (1 / 2) * mE J m l ((1 / 2) - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  norm_num
  try field_simp
  try ring

lemma raise_C_mm12_half (l0 : 2 * l + 1 ≠ 0) :
    cSW (J + 1) m (1 / 2) l (1 / 2) * rS (1 / 2) ((1 / 2) - 1) =
    rS (1 / 2) (1 / 2) * cSW J m (1 / 2) l ((1 / 2) - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0
  norm_num
  try field_simp
  try ring

lemma raise_C_mz10_half (l0 : 2 * l + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) :
    c0 (J + 1) m (1 / 2) l (1 / 2) * rW m l + cSW (J + 1) m (1 / 2) l (1 / 2) * rN (1 / 2) ((1 / 2) - 1) + cNW (J + 1) m (1 / 2) l (1 / 2) * rS (1 / 2) ((1 / 2) + 1) =
    rW m l * c0 J m (1 / 2) (l - 1) (1 / 2) + rS (1 / 2) (1 / 2) * cNW J m (1 / 2) l ((1 / 2) - 1) + rN (1 / 2) (1 / 2) * cSW J m (1 / 2) l ((1 / 2) + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  norm_num
  try field_simp
  try ring

lemma raise_C_zm01_half (l0 : 2 * l + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    c0 (J + 1) m (1 / 2) l (1 / 2) * rS (1 / 2) (1 / 2) + cSW (J + 1) m (1 / 2) l (1 / 2) * rE m (l - 1) + cSE (J + 1) m (1 / 2) l (1 / 2) * rW m (l + 1) =
    rW m l * cSE J m (1 / 2) (l - 1) (1 / 2) + rE m l * cSW J m (1 / 2) (l + 1) (1 / 2) + rS (1 / 2) (1 / 2) * c0 J m (1 / 2) l ((1 / 2) - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  norm_num
  try field_simp
  try ring

lemma raise_C_pm12_half (l0 : 2 * l + 1 ≠ 0) :
    cSE (J + 1) m (1 / 2) l (1 / 2) * rS (1 / 2) ((1 / 2) - 1) =
    rS (1 / 2) (1 / 2) * cSE J m (1 / 2) l ((1 / 2) - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0
  norm_num
  try field_simp
  try ring

lemma raise_C_pz10_half (l0 : 2 * l + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    c0 (J + 1) m (1 / 2) l (1 / 2) * rE m l + cNE (J + 1) m (1 / 2) l (1 / 2) * rS (1 / 2) ((1 / 2) + 1) + cSE (J + 1) m (1 / 2) l (1 / 2) * rN (1 / 2) ((1 / 2) - 1) =
    rE m l * c0 J m (1 / 2) (l + 1) (1 / 2) + rS (1 / 2) (1 / 2) * cNE J m (1 / 2) l ((1 / 2) - 1) + rN (1 / 2) (1 / 2) * cSE J m (1 / 2) l ((1 / 2) + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  norm_num
  try field_simp
  try ring

end TwoReflections.Left
