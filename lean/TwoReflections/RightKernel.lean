/-
"Two Reflections at Fixed Common Spin", the high end: the functions `a`, `b` of `CAP.md`, Section 1, their conjugates, their derivatives, their size, and the derivatives of
the kernel `exp (-ikθ) · (coefficient of ker al be) · N^(-z)`.
-/
import TwoReflections.RightAlg
import TwoReflections.RightNice

namespace TwoReflections.Right.Sph

open Complex MeasureTheory Set Filter Topology Polynomial Alg

/-- `sg = 1` gives `a`, `b`; `sg = -1` their conjugates. -/
noncomputable def va (sg t τ θ : ℝ) : ℂ := cexp (t / 2) * (cexp ((τ + sg * θ * I) / 2) + cexp (-((τ + sg * θ * I) / 2))) / 2
noncomputable def vb (sg t τ θ : ℝ) : ℂ := cexp (-(t / 2)) * (cexp ((τ + sg * θ * I) / 2) - cexp (-((τ + sg * θ * I) / 2))) / 2

theorem conj_va (sg t τ θ : ℝ) : (starRingEnd ℂ) (va sg t τ θ) = va (-sg) t τ θ := by
  simp only [va, map_div₀, map_mul, map_add, ← exp_conj, map_neg, conj_ofReal, conj_I, map_ofNat]
  push_cast; ring_nf

theorem conj_vb (sg t τ θ : ℝ) : (starRingEnd ℂ) (vb sg t τ θ) = vb (-sg) t τ θ := by
  simp only [vb, map_div₀, map_mul, map_add, map_sub, ← exp_conj, map_neg, conj_ofReal, conj_I, map_ofNat]
  push_cast; ring_nf

theorem size_eq (t τ θ : ℝ) : (size t τ θ : ℂ) = 2 * (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) := by
  have e1 : cexp t = cexp (t / 2) * cexp (t / 2) := by rw [← exp_add]; ring_nf
  have e2 : cexp (-t) = cexp (-(t / 2)) * cexp (-(t / 2)) := by rw [← exp_add]; ring_nf
  have e3 : cexp (t / 2) * cexp (-(t / 2)) = 1 := by rw [← exp_add]; simp
  have f1 : cexp τ = cexp ((τ + θ * I) / 2) * cexp ((τ - θ * I) / 2) := by rw [← exp_add]; ring_nf
  have f2 : cexp (-τ) = cexp (-((τ + θ * I) / 2)) * cexp (-((τ - θ * I) / 2)) := by rw [← exp_add]; ring_nf
  have f3 : cexp (θ * I) = cexp ((τ + θ * I) / 2) * cexp (-((τ - θ * I) / 2)) := by rw [← exp_add]; ring_nf
  have f4 : cexp (-θ * I) = cexp (-((τ + θ * I) / 2)) * cexp ((τ - θ * I) / 2) := by rw [← exp_add]; ring_nf
  have g1 : ((τ : ℂ) + (1 : ℝ) * θ * I) = τ + θ * I := by push_cast; ring
  have g2 : ((τ : ℂ) + (-1 : ℝ) * θ * I) = τ - θ * I := by push_cast; ring
  rw [size, va, va, vb, vb, g1, g2]
  push_cast
  rw [Complex.cosh, Complex.cosh, Complex.sinh, Complex.cos, e1, e2, f1, f2, f3, f4]
  ring

theorem norm_va_sq (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (t τ θ : ℝ) : 2 * (‖va sg t τ θ‖ ^ 2 + ‖vb sg t τ θ‖ ^ 2) = size t τ θ := by
  have h := size_eq t τ θ
  have k1 := conj_va sg t τ θ
  have k2 := conj_vb sg t τ θ
  have : ((2 * (‖va sg t τ θ‖ ^ 2 + ‖vb sg t τ θ‖ ^ 2) : ℝ) : ℂ) = size t τ θ := by
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj', k1, k2, h]
    rcases hsg with rfl | rfl
    · ring
    · rw [neg_neg]; ring
  exact_mod_cast this

theorem continuous_va (sg : ℝ) : Continuous fun x : ℝ × ℝ × ℝ => va sg x.1 x.2.1 x.2.2 := by unfold va; fun_prop
theorem continuous_vb (sg : ℝ) : Continuous fun x : ℝ × ℝ × ℝ => vb sg x.1 x.2.1 x.2.2 := by unfold vb; fun_prop

theorem nice_va (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) : Nice (1 / 2) (va sg) := by
  refine ⟨continuous_va sg, fun M => ⟨1, zero_le_one, fun t τ θ _ => ?_⟩⟩
  rw [one_mul, ← Real.sqrt_eq_rpow]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [norm_va_sq sg hsg t τ θ, sq_nonneg ‖va sg t τ θ‖, sq_nonneg ‖vb sg t τ θ‖]

theorem nice_vb (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) : Nice (1 / 2) (vb sg) := by
  refine ⟨continuous_vb sg, fun M => ⟨1, zero_le_one, fun t τ θ _ => ?_⟩⟩
  rw [one_mul, ← Real.sqrt_eq_rpow]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [norm_va_sq sg hsg t τ θ, sq_nonneg ‖va sg t τ θ‖, sq_nonneg ‖vb sg t τ θ‖]

/-! ### The derivatives of `a` and `b` -/

variable (sg t τ θ : ℝ)

theorem va_t : HasDerivAt (fun t => va sg t τ θ) (va sg t τ θ / 2) t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) / 2) (1 / 2) t := (hasDerivAt_id t).ofReal_comp.div_const 2
  refine ((h.cexp.mul_const _).div_const 2).congr_deriv ?_
  unfold va; ring

theorem vb_t : HasDerivAt (fun t => vb sg t τ θ) (-vb sg t τ θ / 2) t := by
  have h : HasDerivAt (fun t : ℝ => -((t : ℂ) / 2)) (-(1 / 2)) t := ((hasDerivAt_id t).ofReal_comp.div_const 2).neg
  refine ((h.cexp.mul_const _).div_const 2).congr_deriv ?_
  unfold vb; ring

theorem half_exp : cexp t * cexp (-((t : ℂ) / 2)) = cexp (t / 2) ∧ cexp (-t) * cexp ((t : ℂ) / 2) = cexp (-(t / 2)) := by
  constructor <;> · rw [← exp_add]; ring_nf

theorem va_tau : HasDerivAt (fun τ => va sg t τ θ) (cexp t * vb sg t τ θ / 2) τ := by
  have h : HasDerivAt (fun τ : ℝ => ((τ : ℂ) + sg * θ * I) / 2) (1 / 2) τ := ((hasDerivAt_id τ).ofReal_comp.add_const _).div_const 2
  refine (((h.cexp.add h.neg.cexp).const_mul (cexp (t / 2))).div_const 2).congr_deriv ?_
  rw [Pi.neg_apply, vb, ← (half_exp t).1]; ring

theorem vb_tau : HasDerivAt (fun τ => vb sg t τ θ) (cexp (-t) * va sg t τ θ / 2) τ := by
  have h : HasDerivAt (fun τ : ℝ => ((τ : ℂ) + sg * θ * I) / 2) (1 / 2) τ := ((hasDerivAt_id τ).ofReal_comp.add_const _).div_const 2
  refine (((h.cexp.sub h.neg.cexp).const_mul (cexp (-(t / 2)))).div_const 2).congr_deriv ?_
  rw [Pi.neg_apply, va, ← (half_exp t).2]; ring

theorem arg_theta : HasDerivAt (fun θ : ℝ => ((τ : ℂ) + sg * θ * I) / 2) (sg * I / 2) θ := by
  refine ((((hasDerivAt_id θ).ofReal_comp.const_mul (sg : ℂ)).mul_const I).const_add (τ : ℂ) |>.div_const 2).congr_deriv ?_
  simp

theorem va_theta : HasDerivAt (fun θ => va sg t τ θ) (sg * I * (cexp t * vb sg t τ θ / 2)) θ := by
  have h := arg_theta sg τ θ
  refine (((h.cexp.add h.neg.cexp).const_mul (cexp (t / 2))).div_const 2).congr_deriv ?_
  rw [Pi.neg_apply, vb, ← (half_exp t).1]; ring

theorem vb_theta : HasDerivAt (fun θ => vb sg t τ θ) (sg * I * (cexp (-t) * va sg t τ θ / 2)) θ := by
  have h := arg_theta sg τ θ
  refine (((h.cexp.sub h.neg.cexp).const_mul (cexp (-(t / 2)))).div_const 2).congr_deriv ?_
  rw [Pi.neg_apply, va, ← (half_exp t).2]; ring

theorem half_per (hsg : sg = 1 ∨ sg = -1) : cexp ((τ + sg * ((2 * Real.pi : ℝ) : ℂ) * I) / 2) = -cexp ((τ + sg * ((0 : ℝ) : ℂ) * I) / 2) := by
  rcases hsg with rfl | rfl
  · rw [show ((τ : ℂ) + (1 : ℝ) * ((2 * Real.pi : ℝ) : ℂ) * I) / 2 = (τ + (1 : ℝ) * ((0 : ℝ) : ℂ) * I) / 2 + Real.pi * I by push_cast; ring, exp_add, exp_pi_mul_I]
    ring
  · rw [show ((τ : ℂ) + (-1 : ℝ) * ((2 * Real.pi : ℝ) : ℂ) * I) / 2 = (τ + (-1 : ℝ) * ((0 : ℝ) : ℂ) * I) / 2 - Real.pi * I by push_cast; ring, exp_sub,
      exp_pi_mul_I]
    ring

theorem va_per (hsg : sg = 1 ∨ sg = -1) : va sg t τ (2 * Real.pi) = -va sg t τ 0 := by
  simp only [va, exp_neg, half_per sg τ hsg, inv_neg]; ring

theorem vb_per (hsg : sg = 1 ∨ sg = -1) : vb sg t τ (2 * Real.pi) = -vb sg t τ 0 := by
  simp only [vb, exp_neg, half_per sg τ hsg, inv_neg]; ring

end TwoReflections.Right.Sph
