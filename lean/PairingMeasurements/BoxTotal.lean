/-
Parseval's identity for the plane wave `e^{iθt}` on `[0, 1]` in the basis of the sines.
-/
import FreeEnd.LowerBasis

namespace PairingMeasurements.BoxTotal

open MeasureTheory FreeEnd.Lower.Basis

lemma sines {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun j : ℕ => 2 * (∫ x in (0 : ℝ)..1, f x * Real.sin (Real.pi * (j + 1) * x)) ^ 2) (∫ x in (0 : ℝ)..1, f x ^ 2) := by
  convert parseval False False hf using 1
  funext j
  have h : del False False = 2 := by simp [del]
  simp only [h, FreeEnd.Upper.md, ite_false]
  norm_num

theorem total (θ : ℝ) :
    HasSum (fun s : ℕ => 2 * ‖∫ t in (0 : ℝ)..1, (Real.sin (Real.pi * (s + 1) * t) : ℂ) * Complex.exp (Complex.I * θ * t)‖ ^ 2) 1 := by
  have h1 := (sines (f := fun t => Real.cos (θ * t)) (by fun_prop)).add (sines (f := fun t => Real.sin (θ * t)) (by fun_prop))
  have h2 : (∫ x in (0 : ℝ)..1, Real.cos (θ * x) ^ 2) + ∫ x in (0 : ℝ)..1, Real.sin (θ * x) ^ 2 = 1 := by
    rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  rw [h2] at h1
  refine h1.congr_fun fun s => ?_
  have h3 : ∫ t in (0 : ℝ)..1, (Real.sin (Real.pi * (s + 1) * t) : ℂ) * Complex.exp (Complex.I * θ * t) =
      ((∫ t in (0 : ℝ)..1, Real.cos (θ * t) * Real.sin (Real.pi * (s + 1) * t) : ℝ) : ℂ) +
        ((∫ t in (0 : ℝ)..1, Real.sin (θ * t) * Real.sin (Real.pi * (s + 1) * t) : ℝ) : ℂ) * Complex.I := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      have h4 : Complex.I * θ * t = ((θ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h4, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h3, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  ring

end PairingMeasurements.BoxTotal
