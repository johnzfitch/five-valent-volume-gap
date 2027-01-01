/-
"Completeness of Separation" (`complete.tex`) with Proposition 2.2 of `phase.tex`: the algebra of `K = v* C v` for a `2 × 2` matrix. A Hermitian matrix with a null vector gives
`K = Im (g₁ ḡ₂)` with two linear combinations `g₁`, `g₂`; a null column removes the square of its solution.
-/
import Mathlib

namespace Separation.Herm

open Complex ComplexConjugate Matrix

variable {C : Matrix (Fin 2) (Fin 2) ℂ}

/-- The sesquilinear form. -/
noncomputable def bf (C : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) : ℂ := star u ⬝ᵥ C.mulVec v

theorem bf_eq (u v : Fin 2 → ℂ) : bf C u v = conj (u 0) * (C 0 0 * v 0 + C 0 1 * v 1) + conj (u 1) * (C 1 0 * v 0 + C 1 1 * v 1) := by
  simp [bf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem bf_mulVec (R : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) : bf C (R.mulVec u) (R.mulVec v) = bf (R.conjTranspose * C * R) u v := by
  unfold bf
  rw [star_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc]

theorem bf_smul (c : ℂ) (u v : Fin 2 → ℂ) : bf (c • C) u v = c * bf C u v := by
  simp only [bf_eq, Matrix.smul_apply, smul_eq_mul]; ring

/-- The expansion for two columns. -/
theorem bf_comb (x y : ℂ) (α β : Fin 2 → ℂ) : bf C (fun a => α a * x + β a * y) (fun a => α a * x + β a * y) =
    conj x * x * bf C α α + conj x * y * bf C α β + conj y * x * bf C β α + conj y * y * bf C β β := by
  simp only [bf_eq, map_add, map_mul]; ring

/-- A null column: its square is absent. -/
theorem null_one {β : Fin 2 → ℂ} (h : bf C β β = 0) (s : Fin 2 → ℂ) :
    ∃ D, 0 ≤ D ∧ ∀ y z : ℂ, ‖bf C (fun a => s a * y + β a * z) (fun a => s a * y + β a * z)‖ ≤ D * (‖y‖ * (‖y‖ + ‖z‖)) := by
  refine ⟨‖bf C s s‖ + ‖bf C s β‖ + ‖bf C β s‖, by positivity, fun y z => ?_⟩
  rw [bf_comb, h, mul_zero, add_zero]
  refine (norm_add₃_le).trans ?_
  simp only [norm_mul, RCLike.norm_conj]
  have := norm_nonneg y; have := norm_nonneg z
  have := norm_nonneg (bf C s s); have := norm_nonneg (bf C s β); have := norm_nonneg (bf C β s)
  nlinarith [mul_nonneg (mul_nonneg ‹0 ≤ ‖y‖› ‹0 ≤ ‖z‖›) ‹0 ≤ ‖bf C s s‖›, mul_nonneg (mul_nonneg ‹0 ≤ ‖y‖› ‹0 ≤ ‖y‖›) ‹0 ≤ ‖bf C s β‖›,
    mul_nonneg (mul_nonneg ‹0 ≤ ‖y‖› ‹0 ≤ ‖y‖›) ‹0 ≤ ‖bf C β s‖›]

/-- Two null columns: only the cross products remain. -/
theorem null_two {α β : Fin 2 → ℂ} (h : bf C α α = 0) (h' : bf C β β = 0) :
    ∃ D, 0 ≤ D ∧ ∀ y z : ℂ, ‖bf C (fun a => α a * y + β a * z) (fun a => α a * y + β a * z)‖ ≤ D * (‖y‖ * ‖z‖) := by
  refine ⟨‖bf C α β‖ + ‖bf C β α‖, by positivity, fun y z => ?_⟩
  rw [bf_comb, h, h', mul_zero, mul_zero, zero_add, add_zero]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  simp only [norm_mul, RCLike.norm_conj]; ring

theorem bf_scale (x : ℂ) (β : Fin 2 → ℂ) (h : bf C β β = 0) : bf C (fun a => β a * x) (fun a => β a * x) = 0 := by
  have := bf_comb (C := C) x 0 β 0
  simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, map_zero, h] at this
  exact this

theorem herm_entries (hC : C.IsHermitian) : (C 0 0).im = 0 ∧ (C 1 1).im = 0 ∧ (C 1 0).re = (C 0 1).re ∧ (C 1 0).im = -(C 0 1).im := by
  have h0 := congrArg im (hC.apply 0 0)
  have h1 := congrArg im (hC.apply 1 1)
  have h2 := congrArg re (hC.apply 1 0)
  have h3 := congrArg im (hC.apply 1 0)
  simp at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem bf_re (hC : C.IsHermitian) (v : Fin 2 → ℂ) : (bf C v v).re = (C 0 0).re * ((v 0).re ^ 2 + (v 0).im ^ 2) + (C 1 1).re * ((v 1).re ^ 2 + (v 1).im ^ 2) +
    2 * ((C 0 1).re * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) - (C 0 1).im * ((v 0).re * (v 1).im - (v 0).im * (v 1).re)) := by
  obtain ⟨h0, h1, h2, h3⟩ := herm_entries hC
  rw [bf_eq]
  simp only [add_re, mul_re, add_im, mul_im, conj_re, conj_im, h0, h1, h2, h3]
  ring

theorem bf_im (hC : C.IsHermitian) (v : Fin 2 → ℂ) : (bf C v v).im = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := herm_entries hC
  rw [bf_eq]
  simp only [add_re, mul_re, add_im, mul_im, conj_re, conj_im, h0, h1, h2, h3]
  ring

/-- **The reduction**: a Hermitian matrix with a nonzero null vector gives `K = Im (g₁ ḡ₂)`. -/
theorem exists_im (hC : C.IsHermitian) {u : Fin 2 → ℂ} (hu : u ≠ 0) (h : bf C u u = 0) :
    ∃ a b c d : ℂ, ∀ v : Fin 2 → ℂ, (bf C v v).re = ((a * v 0 + b * v 1) * conj (c * v 0 + d * v 1)).im := by
  have h1 := congrArg re h
  rw [bf_re hC, zero_re] at h1
  by_cases hp : (C 0 0).re = 0
  · refine ⟨2 * I * conj (C 0 1), I * (C 1 1).re, 0, 1, fun v => ?_⟩
    rw [bf_re hC, hp]
    simp only [zero_mul, one_mul, zero_add, add_re, mul_re, add_im, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
    ring
  · set p := (C 0 0).re with hpd
    set r := (C 1 1).re with hrd
    set x := (C 0 1).re with hxd
    set y := (C 0 1).im with hyd
    have hdet : 0 ≤ x ^ 2 + y ^ 2 - p * r := by
      by_contra hneg
      push Not at hneg
      have e : (p * (u 0).re + x * (u 1).re - y * (u 1).im) ^ 2 + (p * (u 0).im + x * (u 1).im + y * (u 1).re) ^ 2 +
          (p * r - x ^ 2 - y ^ 2) * ((u 1).re ^ 2 + (u 1).im ^ 2) = 0 := by linear_combination p * h1
      have hpos : 0 < p * r - x ^ 2 - y ^ 2 := by linarith
      have k0 := mul_nonneg hpos.le (add_nonneg (sq_nonneg (u 1).re) (sq_nonneg (u 1).im))
      have k1 : (u 1).re ^ 2 + (u 1).im ^ 2 = 0 := by
        have : (p * r - x ^ 2 - y ^ 2) * ((u 1).re ^ 2 + (u 1).im ^ 2) = 0 := by
          nlinarith [sq_nonneg (p * (u 0).re + x * (u 1).re - y * (u 1).im), sq_nonneg (p * (u 0).im + x * (u 1).im + y * (u 1).re)]
        exact (mul_eq_zero.1 this).resolve_left hpos.ne'
      have k2 : (u 1).re = 0 := by nlinarith [sq_nonneg (u 1).re, sq_nonneg (u 1).im]
      have k3 : (u 1).im = 0 := by nlinarith [sq_nonneg (u 1).re, sq_nonneg (u 1).im]
      rw [k2, k3] at e
      have k4 : (u 0).re = 0 := by
        have : (p * (u 0).re) ^ 2 = 0 := by nlinarith [sq_nonneg (p * (u 0).re), sq_nonneg (p * (u 0).im)]
        exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).resolve_left hp
      have k5 : (u 0).im = 0 := by
        have : (p * (u 0).im) ^ 2 = 0 := by nlinarith [sq_nonneg (p * (u 0).re), sq_nonneg (p * (u 0).im)]
        exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).resolve_left hp
      refine hu (funext fun i => ?_)
      fin_cases i
      · exact Complex.ext k4 k5
      · exact Complex.ext k2 k3
    set δ := √(x ^ 2 + y ^ 2 - p * r) with hδ
    have hδ2 : δ ^ 2 = x ^ 2 + y ^ 2 - p * r := Real.sq_sqrt hdet
    refine ⟨I * p / p, I * (C 0 1 + δ) / p, p, C 0 1 - δ, fun v => ?_⟩
    rw [bf_re hC, ← hpd, ← hrd, ← hxd, ← hyd]
    have hpC : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp
    have e : (I * p / p * v 0 + I * (C 0 1 + δ) / p * v 1) * conj (p * v 0 + (C 0 1 - δ) * v 1) =
        ((p⁻¹ : ℝ) : ℂ) * (I * ((p * v 0 + (C 0 1 + δ) * v 1) * conj (p * v 0 + (C 0 1 - δ) * v 1))) := by
      push_cast; field_simp
    rw [e, im_ofReal_mul, I_mul_im]
    simp only [add_re, sub_re, mul_re, add_im, sub_im, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, map_add, map_mul, map_sub, ← hxd, ← hyd]
    field_simp
    linear_combination ((v 1).re ^ 2 + (v 1).im ^ 2) * hδ2

end Separation.Herm
