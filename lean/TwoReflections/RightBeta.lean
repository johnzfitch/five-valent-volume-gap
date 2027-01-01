/-
"Two Reflections at Fixed Common Spin", the high end: `∫ exp (ν τ) (2 cosh τ)^(-z) dτ` is a beta integral (`CAP.md`, Section 3, the number `κ`).
-/
import Mathlib

namespace TwoReflections.Right.Lead

open Complex MeasureTheory Set Filter Topology

noncomputable def sig (τ : ℝ) : ℝ := Real.exp τ / (2 * Real.cosh τ)

theorem sig_compl (τ : ℝ) : 1 - sig τ = Real.exp (-τ) / (2 * Real.cosh τ) := by
  have h := Real.cosh_pos τ
  rw [sig, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), Real.cosh_eq]; ring

theorem hasDerivAt_sig (τ : ℝ) : HasDerivAt sig (2 * (sig τ * (1 - sig τ))) τ := by
  have h := Real.cosh_pos τ
  refine ((Real.hasDerivAt_exp τ).fun_div ((Real.hasDerivAt_cosh τ).const_mul 2) (by positivity)).congr_deriv ?_
  rw [sig_compl, sig]
  have e : Real.exp τ * (2 * Real.cosh τ) - Real.exp τ * (2 * Real.sinh τ) = 2 * (Real.exp τ * Real.exp (-τ)) := by
    rw [← Real.cosh_sub_sinh]; ring
  rw [e]; field_simp

theorem sig_mem (τ : ℝ) : sig τ ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.cosh_pos τ
  have h1 : 0 < 1 - sig τ := by rw [sig_compl]; positivity
  exact ⟨by unfold sig; positivity, by linarith⟩

theorem sig_inj : Function.Injective sig := by
  refine (strictMono_of_deriv_pos fun τ => ?_).injective
  rw [(hasDerivAt_sig τ).deriv]
  obtain ⟨h1, h2⟩ := sig_mem τ
  have := sub_pos.2 h2
  positivity

theorem sig_image : sig '' univ = Ioo 0 1 := by
  refine Subset.antisymm (by rintro _ ⟨τ, -, rfl⟩; exact sig_mem τ) fun x hx => ⟨Real.log (x / (1 - x)) / 2, mem_univ _, ?_⟩
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have hq : 0 < x / (1 - x) := div_pos hx.1 h1
  set τ := Real.log (x / (1 - x)) / 2
  have e : Real.exp τ * Real.exp τ = x / (1 - x) := by rw [← Real.exp_add, show τ + τ = Real.log (x / (1 - x)) by simp only [τ]; ring, Real.exp_log hq]
  have e2 : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos τ
  have hc := Real.cosh_pos τ
  rw [sig, div_eq_iff (by positivity), Real.cosh_eq]
  refine mul_left_cancel₀ hp.ne' ?_
  have e3 : Real.exp τ * Real.exp τ * (1 - x) = x := by rw [e, div_mul_cancel₀ _ h1.ne']
  linear_combination e3 - x * e2

theorem beta_cosh {ν : ℝ} {z : ℂ} (h : |ν| < z.re) : ∫ τ : ℝ, cexp (ν * τ) * ((2 * Real.cosh τ : ℝ) : ℂ) ^ (-z) =
    Gamma ((z + ν) / 2) * Gamma ((z - ν) / 2) / Gamma z / 2 := by
  obtain ⟨n1, n2⟩ := abs_lt.1 h
  have hu : 0 < ((z + ν) / 2).re := by simp; linarith
  have hv : 0 < ((z - ν) / 2).re := by simp; linarith
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
  rw [show (z + ν) / 2 + (z - ν) / 2 = z by ring] at hB
  have hG : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith [abs_nonneg ν])
  rw [hB, mul_div_cancel_left₀ _ hG, betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← sig_image,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun τ _ => (hasDerivAt_sig τ).hasDerivWithinAt) sig_inj.injOn, Measure.restrict_univ,
    ← integral_div]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  have hc : 0 < 2 * Real.cosh τ := by have := Real.cosh_pos τ; positivity
  obtain ⟨h1, h2⟩ := sig_mem τ
  have h3 := sub_pos.2 h2
  dsimp only
  rw [abs_of_pos (by positivity), real_smul]
  have l1 : (sig τ : ℂ) = cexp (τ - Real.log (2 * Real.cosh τ)) := by
    rw [← ofReal_sub, ← ofReal_exp, Real.exp_sub, Real.exp_log hc]; rfl
  have l2 : (1 - sig τ : ℂ) = cexp (-τ - Real.log (2 * Real.cosh τ)) := by
    rw [← ofReal_neg, ← ofReal_sub, ← ofReal_exp, Real.exp_sub, Real.exp_log hc, ← sig_compl]; push_cast; ring
  have pw : ∀ (x : ℝ) (w : ℂ), cexp x ^ w = cexp (x * w) := fun x w => by
    rw [cpow_def_of_ne_zero (exp_ne_zero _), ← ofReal_exp, ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
  have l3 : ((2 * Real.cosh τ : ℝ) : ℂ) ^ (-z) = cexp (Real.log (2 * Real.cosh τ) * -z) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hc.ne'), ← ofReal_log hc.le]
  rw [show ((2 * (sig τ * (1 - sig τ)) : ℝ) : ℂ) = 2 * (sig τ * (1 - sig τ)) by push_cast; ring, l3, l2, l1]
  have p1 := pw (τ - Real.log (2 * Real.cosh τ)) ((z + ν) / 2 - 1)
  have p2 := pw (-τ - Real.log (2 * Real.cosh τ)) ((z - ν) / 2 - 1)
  rw [ofReal_sub] at p1 p2
  rw [ofReal_neg] at p2
  rw [p1, p2, ← exp_add, ← exp_add]
  rw [show ∀ a b c : ℂ, 2 * a * (b * c) / 2 = a * (b * c) from fun a b c => by ring, ← exp_add, ← exp_add]
  congr 1; ring

end TwoReflections.Right.Lead
