/-
"What the Three Pairings Measure" (`digammas.tex`): the limiting probabilities in closed form.
-/
import PairingMeasurements.BoxProb

namespace PairingMeasurements.ProbForm

open MeasureTheory Complex

/-- The derivative of `t ↦ e^{iθt}`. -/
lemma exp_deriv (θ t : ℝ) : HasDerivAt (fun t : ℝ => cexp (I * θ * t)) (cexp (I * θ * t) * (I * θ)) t := by
  have h : HasDerivAt (fun t : ℝ => I * θ * (t : ℂ)) (I * θ) t := by simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (I * (θ : ℂ))
  exact h.cexp

lemma sin_deriv (ω t : ℝ) : HasDerivAt (fun t : ℝ => ((Real.sin (ω * t) : ℝ) : ℂ)) ((Real.cos (ω * t) * ω : ℝ) : ℂ) t := by
  have h : HasDerivAt (fun t : ℝ => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  exact h.sin.ofReal_comp

lemma cos_deriv (ω t : ℝ) : HasDerivAt (fun t : ℝ => ((Real.cos (ω * t) : ℝ) : ℂ)) ((-Real.sin (ω * t) * ω : ℝ) : ℂ) t := by
  have h : HasDerivAt (fun t : ℝ => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  exact h.cos.ofReal_comp

lemma cont (ω θ : ℝ) : Continuous fun t : ℝ => ((Real.sin (ω * t) : ℝ) : ℂ) * cexp (I * θ * t) := by fun_prop

/-- The integral away from the exceptional value. -/
lemma integral_ne {ω θ : ℝ} (h : ω ^ 2 - θ ^ 2 ≠ 0) (h0 : Real.sin ω = 0) :
    ∫ t in (0 : ℝ)..1, ((Real.sin (ω * t) : ℝ) : ℂ) * cexp (I * θ * t) = ((ω / (ω ^ 2 - θ ^ 2) : ℝ) : ℂ) * (1 - Real.cos ω * cexp (I * θ)) := by
  have hc : ((ω : ℂ) ^ 2 - (θ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => cexp (I * θ * t) * (I * θ * (Real.sin (ω * t) : ℝ) - ω * (Real.cos (ω * t) : ℝ)) / ((ω : ℂ) ^ 2 - (θ : ℂ) ^ 2))
      (((Real.sin (ω * t) : ℝ) : ℂ) * cexp (I * θ * t)) t := fun t _ => by
    have h1 := ((exp_deriv θ t).mul (((sin_deriv ω t).const_mul (I * (θ : ℂ))).sub ((cos_deriv ω t).const_mul (ω : ℂ)))).div_const ((ω : ℂ) ^ 2 - (θ : ℂ) ^ 2)
    refine h1.congr_deriv ?_
    rw [div_eq_iff hc]
    simp only [Pi.sub_apply]
    push_cast
    linear_combination (cexp (I * θ * t) * (θ : ℂ) ^ 2 * Complex.sin (ω * t)) * I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((cont ω θ).intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, Real.sin_zero, Real.cos_zero, h0, ofReal_zero, ofReal_one, Complex.exp_zero, zero_sub]
  push_cast
  field_simp
  ring

/-- The integral at the exceptional value. -/
lemma integral_eq {ω : ℝ} (hω : ω ≠ 0) (h0 : Real.sin ω = 0) (h1 : Real.cos ω ^ 2 = 1) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∫ t in (0 : ℝ)..1, ((Real.sin (ω * t) : ℝ) : ℂ) * cexp (I * (σ * ω : ℝ) * t) = ((σ / 2 : ℝ) : ℂ) * I := by
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  have e : ∀ t : ℝ, ((Real.sin (ω * t) : ℝ) : ℂ) * cexp (I * (σ * ω : ℝ) * t) = ((Real.sin (ω * t) * Real.cos (ω * t) : ℝ) : ℂ) + ((σ * Real.sin (ω * t) ^ 2 : ℝ) : ℂ) * I := fun t => by
    have h2 : cexp (I * (σ * ω : ℝ) * t) = ((Real.cos (ω * t) : ℝ) : ℂ) + ((σ * Real.sin (ω * t) : ℝ) : ℂ) * I := by
      rw [show I * ((σ * ω : ℝ) : ℂ) * (t : ℂ) = ((σ * (ω * t) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
      have h3 : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
      rcases mul_eq_zero.1 h3 with h | h
      · rw [sub_eq_zero.1 h]; simp
      · rw [eq_neg_of_add_eq_zero_left h]; simp
    rw [h2]; push_cast; ring
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => ((Real.sin (ω * t) ^ 2 / (2 * ω) : ℝ) : ℂ) + ((σ * (t / 2 - Real.sin (ω * t) * Real.cos (ω * t) / (2 * ω)) : ℝ) : ℂ) * I)
      (((Real.sin (ω * t) : ℝ) : ℂ) * cexp (I * (σ * ω : ℝ) * t)) t := fun t _ => by
    have g : HasDerivAt (fun t : ℝ => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have a1 : HasDerivAt (fun t : ℝ => Real.sin (ω * t) ^ 2 / (2 * ω)) (Real.sin (ω * t) * Real.cos (ω * t)) t := by
      refine ((g.sin.pow 2).div_const (2 * ω)).congr_deriv ?_
      field_simp; ring
    have a2 : HasDerivAt (fun t : ℝ => σ * (t / 2 - Real.sin (ω * t) * Real.cos (ω * t) / (2 * ω))) (σ * Real.sin (ω * t) ^ 2) t := by
      refine ((((hasDerivAt_id t).div_const 2).sub ((g.sin.mul g.cos).div_const (2 * ω))).const_mul σ).congr_deriv ?_
      have h3 := Real.sin_sq_add_cos_sq (ω * t)
      have h4 : (Real.cos (ω * t) * ω * Real.cos (ω * t) + Real.sin (ω * t) * (-Real.sin (ω * t) * ω)) / (2 * ω) = (Real.cos (ω * t) ^ 2 - Real.sin (ω * t) ^ 2) / 2 := by
        field_simp; ring
      rw [h4]; linear_combination (-σ / 2) * h3
    rw [e]
    exact a1.ofReal_comp.add (a2.ofReal_comp.mul_const I)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((cont ω _).intervalIntegrable _ _)]
  simp [h0]; ring

theorem boxProb_eq (θ : ℝ) (s : ℕ) : boxProb θ s = if (Real.pi * (s + 1)) ^ 2 = θ ^ 2 then 1 / 2 else
    4 * (Real.pi * (s + 1)) ^ 2 * (1 - (-1) ^ (s + 1) * Real.cos θ) / ((Real.pi * (s + 1)) ^ 2 - θ ^ 2) ^ 2 := by
  have hs : (0 : ℝ) < s + 1 := by positivity
  have hω : Real.pi * (s + 1 : ℝ) ≠ 0 := by positivity
  have e0 : Real.pi * (s + 1 : ℝ) = ((s + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
  have h0 : Real.sin (Real.pi * (s + 1)) = 0 := by rw [e0]; exact Real.sin_nat_mul_pi _
  have h1 : Real.cos (Real.pi * (s + 1)) = (-1) ^ (s + 1) := by rw [e0]; exact Real.cos_nat_mul_pi _
  have h2 : Real.cos (Real.pi * (s + 1)) ^ 2 = 1 := by rw [h1, ← pow_mul, mul_comm, pow_mul]; norm_num
  unfold boxProb
  split_ifs with h
  · obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ θ = σ * (Real.pi * (s + 1)) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
      · exact ⟨1, by norm_num, by rw [h, one_mul]⟩
      · exact ⟨-1, by norm_num, by rw [h]; ring⟩
    rw [integral_eq hω h0 h2 hσ, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, sq_abs, div_pow, hσ]; norm_num
  · have h3 : (Real.pi * (s + 1 : ℝ)) ^ 2 - θ ^ 2 ≠ 0 := sub_ne_zero.2 h
    rw [integral_ne h3 h0, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, h1]
    have h4 : ‖(1 : ℂ) - (((-1) ^ (s + 1) : ℝ) : ℂ) * cexp (I * θ)‖ ^ 2 = 2 * (1 - (-1) ^ (s + 1) * Real.cos θ) := by
      rw [show I * (θ : ℂ) = θ * I by ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← normSq_eq_norm_sq, normSq_apply]
      have h5 := Real.sin_sq_add_cos_sq θ
      have h6 : ((-1 : ℝ) ^ (s + 1)) ^ 2 = 1 := by rw [← h1]; exact h2
      generalize ((-1 : ℝ) ^ (s + 1)) = c at h6 ⊢
      simp only [sub_re, one_re, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, add_im, sub_im, one_im]
      ring_nf
      linear_combination (c ^ 2) * h5 + h6
    rw [h4]; field_simp; ring

end PairingMeasurements.ProbForm
