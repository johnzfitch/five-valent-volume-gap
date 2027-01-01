/-
The outer part of a tail, 22: the outer symbol against the function `mu`, and the smallness of the inner part of the flattening symbol.
-/
import HalfStrip.FreeTailOuterDual

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ}

theorem zeta_neg (w ξ : ℝ) : zeta w (-ξ) = starRingEnd ℂ (zeta w ξ) := by
  unfold zeta
  rw [show 4 * Real.pi * -ξ = -(4 * Real.pi * ξ) by ring, abs_neg, neg_sq]
  split_ifs
  · rw [Complex.conj_ofReal]
  · rw [Left.sign_neg]; simp [SignType.coe_neg]

theorem flat_neg (δ w ξ : ℝ) : flat δ w (-ξ) = starRingEnd ℂ (flat δ w ξ) := by
  rw [flat, flat, zeta_neg]; simp

theorem outer_neg (δ w ξ : ℝ) : outer w (flat δ w) (-ξ) = starRingEnd ℂ (outer w (flat δ w) ξ) := by
  unfold outer
  rw [show 4 * Real.pi * -ξ = -(4 * Real.pi * ξ) by ring, abs_neg, flat_neg]
  split_ifs <;> simp

theorem mu_eq {w x : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w) (hx : w < x) : mu δ (x ^ 2 - w ^ 2) = starRingEnd ℂ (flat δ w (x / (4 * Real.pi))) := by
  have hpi := Real.pi_pos
  have hx0 : 0 < x := hw.trans_lt hx
  have e : 4 * Real.pi * (x / (4 * Real.pi)) = x := by field_simp
  have hs : SignType.sign (x / (4 * Real.pi)) = 1 := sign_pos (by positivity)
  set s := √(x ^ 2 - w ^ 2) with hsd
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  rw [flat, zeta, e, abs_of_pos hx0, ite_eq_right (not_le.mpr hx), hs, mu, ← hsd]
  simp only [map_pow, map_div₀, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, SignType.coe_one, Complex.ofReal_one, mul_one]
  congr 1
  have h1 : (s : ℂ) + Complex.I * δ ≠ 0 := fun h => hs0.ne' (by simpa using congrArg Complex.re h)
  have h2 : (δ : ℂ) + -Complex.I * s ≠ 0 := fun h => hδ.ne' (by simpa using congrArg Complex.re h)
  rw [div_eq_div_iff h1 h2]
  linear_combination ((s : ℂ) * δ) * Complex.I_sq

/-- The function that the outer multiplier with the conjugate symbol makes from a test function. -/
theorem outer_formula {w : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w) {ψ φ : ℝ → ℝ} (hi : Integrable (𝓕 fun U => (ψ U : ℂ)))
    {M : ℝ} (hm : Measurable (outer w (flat δ w))) (hM : ∀ ξ, ‖outer w (flat δ w) ξ‖ ≤ M)
    (h : ∀ U, (φ U : ℂ) = wv (fun ξ => starRingEnd ℂ (outer w (flat δ w) ξ) * 𝓕 (fun U => (ψ U : ℂ)) ξ) (4 * Real.pi * U)) (U : ℝ) :
    φ U = (2 * Real.pi)⁻¹ * (mult (w ^ 2) (mu δ) (fun U => (ψ U : ℂ)) U).re := by
  have hpi := Real.pi_pos
  set F := 𝓕 (fun U => (ψ U : ℂ)) with hF
  set H : ℝ → ℂ := fun ξ => starRingEnd ℂ (outer w (flat δ w) ξ) * F ξ with hH
  have iH : Integrable H := hi.bdd_mul (c := M) (by fun_prop) (ae_of_all _ fun ξ => by rw [RCLike.norm_conj]; exact hM ξ)
  set St : ℝ → ℂ := fun x => H (x / (4 * Real.pi)) with hSt
  have iSt : Integrable St := iH.comp_div (by positivity)
  set S := multSym (w ^ 2) (mu δ) (fun U => (ψ U : ℂ)) with hS
  have Fx : ∀ x, F (x / (4 * Real.pi)) = wv (fun U => (ψ U : ℂ)) (-x) := by
    intro x; rw [hF, fourier_eq_wv]; congr 2; field_simp
  have eS : S = (Ioi w).indicator St := by
    ext x
    rw [hS, multSym, Real.sqrt_sq hw]
    by_cases hx : w < x
    · have e : 4 * Real.pi * (x / (4 * Real.pi)) = x := by field_simp
      rw [ite_eq_left hx, indicator_of_mem (mem_Ioi.mpr hx), hSt]; simp only [hH]
      rw [Fx, outer, e, abs_of_pos (hw.trans_lt hx), ite_eq_left hx, mu_eq hδ hw hx]
    · rw [ite_eq_right hx, indicator_of_notMem (by simpa using hx)]
  have iS : Integrable S := by rw [eS]; exact iSt.indicator measurableSet_Ioi
  have hst : ∀ x, St (-x) = starRingEnd ℂ (St x) := by
    intro x
    simp only [hSt, hH]
    rw [neg_div, outer_neg, map_mul, Complex.conj_conj, hF, fourier_eq_wv, fourier_eq_wv, wv_conj]; congr 1
    rw [wv, wv, ← integral_neg_eq_self]; congr 1; ext x
    rw [Complex.conj_ofReal]; congr 1
    congr 1; push_cast; ring
  have split : St = fun x => S x + starRingEnd ℂ (S (-x)) := by
    ext x
    rw [eS]
    by_cases hx : w < x
    · rw [indicator_of_mem (mem_Ioi.mpr hx), indicator_of_notMem (by simp; linarith)]; simp
    · rw [indicator_of_notMem (by simpa using hx), zero_add]
      by_cases hx2 : w < -x
      · rw [indicator_of_mem (mem_Ioi.mpr hx2), hst, Complex.conj_conj]
      · rw [indicator_of_notMem (by simpa using hx2), map_zero]
        have e : 4 * Real.pi * (x / (4 * Real.pi)) = x := by field_simp
        simp only [hSt, hH]
        rw [outer, e, ite_eq_right (not_lt.mpr (abs_le.mpr ⟨by linarith, by linarith⟩))]; simp
  have e1 : wv H (4 * Real.pi * U) = ((4 * Real.pi)⁻¹ : ℝ) * wv St U := by
    have := Measure.integral_comp_div (fun ξ : ℝ => Complex.exp (Complex.I * ξ * (4 * Real.pi * U : ℝ) / 2) * H ξ) (4 * Real.pi)
    rw [abs_of_pos (by positivity)] at this
    rw [wv, wv]
    have e2 : ∫ x : ℝ, Complex.exp (Complex.I * x * U / 2) * St x = (4 * Real.pi) • ∫ ξ : ℝ, Complex.exp (Complex.I * ξ * (4 * Real.pi * U : ℝ) / 2) * H ξ := by
      rw [← this]; congr 1; ext x
      simp only [hSt]; congr 2
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      push_cast; field_simp
    rw [e2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  have e3 : wv St U = wv S U + starRingEnd ℂ (wv S U) := by
    rw [wv_conj]
    have : Integrable fun x => starRingEnd ℂ (S (-x)) := (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp iS.comp_neg
    rw [← wv_add iS this, ← split]
  have := h U
  rw [e1, e3, Complex.add_conj] at this
  have h3 : φ U = (4 * Real.pi)⁻¹ * (2 * (wv S U).re) := by exact_mod_cast this
  rw [h3, mult]; field_simp; ring

end HalfStrip.FreeTail.Outer
