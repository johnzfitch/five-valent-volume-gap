/-
"Two Reflections at Fixed Common Spin", the left problem in a rational gauge: the coefficients of four operators on the grid, and the
coefficient identities behind their commutation relations. The operators are in `LeftGrid.lean`; the letters W, E, S, N name the neighbours
`(ℓ - 1, t)`, `(ℓ + 1, t)`, `(ℓ, t - 1)`, `(ℓ, t + 1)`. The identities were written by a script and are checked here.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace TwoReflections.Left

section Coefficients

variable (J m n l t : ℂ)

noncomputable def mW : ℂ := (l - m) * (J + 1 - (l - t)) * (l + t - J) / (2 * l + 1)
noncomputable def mE : ℂ := -((l + 1 + m) * (J + 1 + (l - t)) * (l + t + J + 2)) / (2 * l + 1)
noncomputable def mS : ℂ := (t - n) * (J + 1 + (l - t)) * (l + t - J) / (2 * t + 1)
noncomputable def mN : ℂ := -((t + 1 + n) * (J + 1 - (l - t)) * (l + t + J + 2)) / (2 * t + 1)

noncomputable def c0 : ℂ := -(l * (l + 1) + t * (t + 1)) + J * (J + 1) + m ^ 2 + n ^ 2 - 1
noncomputable def cSW : ℂ := (l - m) * (t - n) * (l + t - J) * (l + t - J - 1) / ((2 * l + 1) * (2 * t + 1))
noncomputable def cNE : ℂ := (l + 1 + m) * (t + 1 + n) * (l + t + J + 2) * (l + t + J + 3) / ((2 * l + 1) * (2 * t + 1))
noncomputable def cNW : ℂ := (l - m) * (t + 1 + n) * (J - (l - t) + 1) * (J - (l - t) + 2) / ((2 * l + 1) * (2 * t + 1))
noncomputable def cSE : ℂ := (l + 1 + m) * (t - n) * (J + (l - t) + 1) * (J + (l - t) + 2) / ((2 * l + 1) * (2 * t + 1))

noncomputable def rW : ℂ := (l - m) / (2 * l + 1)
noncomputable def rE : ℂ := (l + 1 + m) / (2 * l + 1)
noncomputable def rS : ℂ := -(t - n) / (2 * t + 1)
noncomputable def rN : ℂ := -(t + 1 + n) / (2 * t + 1)

noncomputable def sSW : ℂ := -((l + t - J) * (l + t - J - 1)) / ((2 * l + 1) * (2 * t + 1))
noncomputable def sNE : ℂ := -((l + t + J + 2) * (l + t + J + 3)) / ((2 * l + 1) * (2 * t + 1))
noncomputable def sNW : ℂ := (J - (l - t) + 1) * (J - (l - t) + 2) / ((2 * l + 1) * (2 * t + 1))
noncomputable def sSE : ℂ := (J + (l - t) + 1) * (J + (l - t) + 2) / ((2 * l + 1) * (2 * t + 1))

end Coefficients

lemma den_sub (z : ℂ) : 2 * (z - 1) + 1 = 2 * z - 1 := by ring

lemma den_add (z : ℂ) : 2 * (z + 1) + 1 = 2 * z + 3 := by ring

/-- Unfold the coefficients. -/
macro "coeff_unfold" : tactic =>
  `(tactic| simp only [mW, mE, mS, mN, c0, cSW, cNE, cNW, cSE, rW, rE, rS, rN, sSW, sNE, sNW, sSE, den_sub, den_add])

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable (J m n : ℂ) {l t : ℂ}

lemma raise_M_mz20 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) :
    mW (J + 1) m l t * rW m (l - 1) =
    rW m l * mW J m (l - 1) t := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0
  field_simp
  ring

lemma raise_M_mm11 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    mW (J + 1) m l t * rS n t + mS (J + 1) n l t * rW m l =
    rW m l * mS J n (l - 1) t + rS n t * mW J m l (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma raise_M_mp11 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    mW (J + 1) m l t * rN n t + mN (J + 1) n l t * rW m l =
    rW m l * mN J n (l - 1) t + rN n t * mW J m l (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma raise_M_zm02 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    mS (J + 1) n l t * rS n (t - 1) =
    rS n t * mS J n l (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma raise_M_zz00 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    mW (J + 1) m l t * rE m (l - 1) + mE (J + 1) m l t * rW m (l + 1) + mS (J + 1) n l t * rN n (t - 1) + mN (J + 1) n l t * rS n (t + 1) =
    rW m l * mE J m (l - 1) t + rE m l * mW J m (l + 1) t + rS n t * mN J n l (t - 1) + rN n t * mS J n l (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1 t2
  field_simp
  ring

lemma raise_M_zp02 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    mN (J + 1) n l t * rN n (t + 1) =
    rN n t * mN J n l (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma raise_M_pm11 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    mE (J + 1) m l t * rS n t + mS (J + 1) n l t * rE m l =
    rE m l * mS J n (l + 1) t + rS n t * mE J m l (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma raise_M_pp11 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    mE (J + 1) m l t * rN n t + mN (J + 1) n l t * rE m l =
    rE m l * mN J n (l + 1) t + rN n t * mE J m l (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma raise_M_pz20 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    mE (J + 1) m l t * rE m (l + 1) =
    rE m l * mE J m (l + 1) t := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0
  field_simp
  ring

lemma raise_C_mm21 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) :
    cSW (J + 1) m n l t * rW m (l - 1) =
    rW m l * cSW J m n (l - 1) t := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0
  field_simp
  ring

lemma raise_C_mp21 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) :
    cNW (J + 1) m n l t * rW m (l - 1) =
    rW m l * cNW J m n (l - 1) t := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0
  field_simp
  ring

lemma raise_C_mm12 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    cSW (J + 1) m n l t * rS n (t - 1) =
    rS n t * cSW J m n l (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma raise_C_mz10 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (t1 : 2 * t - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    c0 (J + 1) m n l t * rW m l + cSW (J + 1) m n l t * rN n (t - 1) + cNW (J + 1) m n l t * rS n (t + 1) =
    rW m l * c0 J m n (l - 1) t + rS n t * cNW J m n l (t - 1) + rN n t * cSW J m n l (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1
  rw [mul_comm (2 : ℂ) t] at t0 t1 t2
  field_simp
  ring

lemma raise_C_mp12 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    cNW (J + 1) m n l t * rN n (t + 1) =
    rN n t * cNW J m n l (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma raise_C_zm01 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    c0 (J + 1) m n l t * rS n t + cSW (J + 1) m n l t * rE m (l - 1) + cSE (J + 1) m n l t * rW m (l + 1) =
    rW m l * cSE J m n (l - 1) t + rE m l * cSW J m n (l + 1) t + rS n t * c0 J m n l (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma raise_C_zp01 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    c0 (J + 1) m n l t * rN n t + cNE (J + 1) m n l t * rW m (l + 1) + cNW (J + 1) m n l t * rE m (l - 1) =
    rW m l * cNE J m n (l - 1) t + rE m l * cNW J m n (l + 1) t + rN n t * c0 J m n l (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l1 l2
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma raise_C_pm12 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (t1 : 2 * t - 1 ≠ 0) :
    cSE (J + 1) m n l t * rS n (t - 1) =
    rS n t * cSE J m n l (t - 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0
  rw [mul_comm (2 : ℂ) t] at t0 t1
  field_simp
  ring

lemma raise_C_pz10 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t1 : 2 * t - 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    c0 (J + 1) m n l t * rE m l + cNE (J + 1) m n l t * rS n (t + 1) + cSE (J + 1) m n l t * rN n (t - 1) =
    rE m l * c0 J m n (l + 1) t + rS n t * cNE J m n l (t - 1) + rN n t * cSE J m n l (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0 t1 t2
  field_simp
  ring

lemma raise_C_pp12 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (t2 : 2 * t + 3 ≠ 0) :
    cNE (J + 1) m n l t * rN n (t + 1) =
    rN n t * cNE J m n l (t + 1) := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0
  rw [mul_comm (2 : ℂ) t] at t0 t2
  field_simp
  ring

lemma raise_C_pm21 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    cSE (J + 1) m n l t * rE m (l + 1) =
    rE m l * cSE J m n (l + 1) t := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0
  field_simp
  ring

lemma raise_C_pp21 (l0 : 2 * l + 1 ≠ 0) (t0 : 2 * t + 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    cNE (J + 1) m n l t * rE m (l + 1) =
    rE m l * cNE J m n (l + 1) t := by
  coeff_unfold
  rw [mul_comm (2 : ℂ) l] at l0 l2
  rw [mul_comm (2 : ℂ) t] at t0
  field_simp
  ring

end TwoReflections.Left
