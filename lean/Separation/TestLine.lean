/-
The forward half of "Completeness of Separation", the test: relations of a Hermitian form of the solutions on the three lines `t = 0`, `s = 0` and `t = ±π`.
-/
import Separation.Line
import Separation.RepGlob
import Separation.WeakK

namespace Separation.TestLine

open Set Filter Topology Complex PhaseRule PhaseRule.LinearTest ComplexConjugate Separation.Herm Separation.Ext Separation.Line Separation.Rep Matrix

variable {m n lam c : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {I : Set ℝ} {C : Matrix (Fin 2) (Fin 2) ℂ}

/-- The two pairs of functions on a line on which the coefficient is real. -/
lemma two_line (hF : Basis m n lam (c ^ 2) E F) {p d : ℂ} {ε : ℝ} (hd : d ^ 2 = ε) (hε : ε ≠ 0) (hm : ∀ s ∈ I, p + s * d ∈ Om)
    (hr : ∀ s ∈ I, conj (coeff m n lam (c ^ 2) (p + s * d)) = coeff m n lam (c ^ 2) (p + s * d)) :
    Two I (fun s => ε * coeff m n lam (c ^ 2) (p + s * d)) (ε * E) (fun a s => F a (p + s * d)) (fun a s => d * deriv (F a) (p + s * d)) ∧
      Two I (fun s => ε * coeff m n lam (c ^ 2) (p + s * d)) (ε * conj E) (fun a s => conj (F a (p + s * d))) (fun a s => conj (d * deriv (F a) (p + s * d))) := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hε (by simpa using hd.symm)
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => p + s * d) d s := fun s => by simpa using ((ofRealCLM.hasDerivAt (x := s)).mul_const d).const_add p
  have h1 : ∀ a, ∀ s ∈ I, HasDerivAt (fun s : ℝ => F a (p + s * d)) (d * deriv (F a) (p + s * d)) s := fun a s hs =>
    (((hF.sol a).hasDerivAt isOpen_Om (hm s hs)).comp s (hl s)).congr_deriv (mul_comm _ _)
  have h2 : ∀ a, ∀ s ∈ I, HasDerivAt (fun s : ℝ => d * deriv (F a) (p + s * d)) ((ε * coeff m n lam (c ^ 2) (p + s * d) + ε * E) * F a (p + s * d)) s := fun a s hs => by
    have k := (((hF.sol a).hasDerivAt' isOpen_Om (hm s hs)).comp s (hl s)).const_mul d
    exact k.congr_deriv (by rw [← hd]; ring)
  have hw : ∀ s ∈ I, F 0 (p + s * d) * (d * deriv (F 1) (p + s * d)) - d * deriv (F 0) (p + s * d) * F 1 (p + s * d) ≠ 0 := fun s hs h => by
    have := hF.wr _ (hm s hs)
    unfold LinearTest.wr at this
    exact this ((mul_eq_zero.1 (show d * (F 0 (p + s * d) * deriv (F 1) (p + s * d) - deriv (F 0) (p + s * d) * F 1 (p + s * d)) = 0 by linear_combination h)).resolve_left hd0)
  refine ⟨⟨h1, h2, hw⟩, ⟨fun a s hs => (h1 a s hs).star, fun a s hs => (h2 a s hs).star.congr_deriv ?_, fun s hs h => hw s hs ?_⟩⟩
  · simp only [star_def, map_mul, map_add, conj_ofReal, hr s hs]
  · have := congrArg conj h
    simp only [map_sub, map_mul, conj_conj, map_zero] at this
    exact this

lemma fm_bs (s : ℝ) (p d : ℂ) : fm C F (p + s * d) = bs C (fun a s => conj (F a (p + s * d))) (fun a s => F a (p + s * d)) s := by
  unfold fm bs; rw [bf_eq]

/-- A form that vanishes on a line is zero. -/
theorem zero_line (hF : Basis m n lam (c ^ 2) E F) (hE : E.im ≠ 0) (hI : IsOpen I) (hne : I.Nonempty) {p d : ℂ} {ε : ℝ} (hd : d ^ 2 = ε) (hε : ε ≠ 0) (hm : ∀ s ∈ I, p + s * d ∈ Om)
    (hr : ∀ s ∈ I, conj (coeff m n lam (c ^ 2) (p + s * d)) = coeff m n lam (c ^ 2) (p + s * d)) (h : ∀ s ∈ I, fm C F (p + s * d) = 0) : C = 0 := by
  obtain ⟨h1, h2⟩ := two_line hF hd hε hm hr
  refine zero_of_line hI h2 h1 (fun h => hE ?_) hne fun s hs => by rw [← fm_bs]; exact h s hs
  exact conj_eq_iff_im.1 (mul_left_cancel₀ (ofReal_ne_zero.2 hε) h)

/-- The form after a linear map. -/
lemma fm_map {R : Matrix (Fin 2) (Fin 2) ℂ} {w w' : ℂ} (h : ∀ a, F a w' = R.mulVec (fun b => F b w) a) : fm C F w' = fm (R.conjTranspose * C * R) F w := by
  unfold fm; rw [← bf_mulVec, ← funext h]

lemma real_axis (s : ℝ) : conj (coeff m n lam (c ^ 2) (0 + s * 1)) = coeff m n lam (c ^ 2) (0 + s * 1) := by rw [← WeakEq.coeff_conj]; simp
lemma real_im (s : ℝ) : conj (coeff m n lam (c ^ 2) (0 + s * -Complex.I)) = coeff m n lam (c ^ 2) (0 + s * -Complex.I) := by
  rw [← WeakEq.coeff_conj, ← coeff_neg]; simp
lemma real_pi (s : ℝ) : conj (coeff m n lam (c ^ 2) (-(Real.pi * Complex.I) + s * 1)) = coeff m n lam (c ^ 2) (-(Real.pi * Complex.I) + s * 1) := by
  rw [← WeakEq.coeff_conj, ← coeff_period (-(Real.pi * Complex.I) + s * 1)]; congr 1; simp; ring

/-- The coefficient grows on the line `t = -π`. -/
lemma coeff_grow : Tendsto (fun s : ℝ => coeff m n lam (c ^ 2) (-(Real.pi * Complex.I) + s * 1) / ((Real.cosh s : ℂ)) ^ 2) atTop (𝓝 (((c ^ 2) ^ 2 / 16 : ℝ) : ℂ)) := by
  have hc : Tendsto (fun s : ℝ => (Real.cosh s)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun s => by
    have := Real.add_one_le_exp s; have h2 := Real.exp_pos (-s); show s / 2 ≤ Real.cosh s; rw [Real.cosh_eq]; linarith) (tendsto_id.atTop_div_const two_pos))
  have hx : Tendsto (fun s : ℝ => ((Real.cosh s)⁻¹ : ℂ)) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp hc
    simpa [Function.comp_def] using this
  have hg : ContinuousAt (fun x : ℂ => (lam * (c ^ 2 : ℝ) * (-x) + ((c ^ 2 : ℝ) : ℂ) ^ 2 / 2 - (1 - 4 * m ^ 2) * x ^ 3 / (-1 - x) - (4 * n ^ 2 - 1) * x ^ 3 / (-1 + x)) / 8) 0 := by
    refine ContinuousAt.div_const (((ContinuousAt.add (by fun_prop) (by fun_prop)).sub (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))).sub (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))) _
  have h1 := hg.tendsto.comp hx
  have e : (((c ^ 2) ^ 2 / 16 : ℝ) : ℂ) = (lam * (c ^ 2 : ℝ) * (-(0 : ℂ)) + ((c ^ 2 : ℝ) : ℂ) ^ 2 / 2 - (1 - 4 * m ^ 2) * (0 : ℂ) ^ 3 / (-1 - 0) - (4 * n ^ 2 - 1) * (0 : ℂ) ^ 3 / (-1 + 0)) / 8 := by
    push_cast; ring
  rw [e]
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hX : 1 < Real.cosh s := Real.one_lt_cosh.2 hs.ne'
  have ec : Complex.cosh (-(Real.pi * Complex.I) + s * 1) = -(Real.cosh s : ℂ) := by
    rw [mul_one, show (-(Real.pi * Complex.I) + s : ℂ) = s - Real.pi * Complex.I by ring, Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp
  have a0 : (Real.cosh s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Real.cosh s ≠ 0)
  have a1 : -(Real.cosh s : ℂ) - 1 ≠ 0 := by exact_mod_cast (by linarith : -Real.cosh s - 1 ≠ 0)
  have a2 : -(Real.cosh s : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : -Real.cosh s + 1 ≠ 0)
  simp only [Function.comp_apply]
  unfold coeff
  rw [ec]
  generalize (Real.cosh s : ℂ) = X at *
  have a3 : -1 - X⁻¹ ≠ 0 := fun h => a1 (by field_simp at h; linear_combination h)
  have a4 : -1 + X⁻¹ ≠ 0 := fun h => a2 (by field_simp at h; linear_combination h)
  have b1 : X⁻¹ ^ 3 / (-1 - X⁻¹) = 1 / (X ^ 2 * (-X - 1)) := by
    rw [show -1 - X⁻¹ = (-X - 1) / X by field_simp]; field_simp
  have b2 : X⁻¹ ^ 3 / (-1 + X⁻¹) = 1 / (X ^ 2 * (-X + 1)) := by
    rw [show -1 + X⁻¹ = (-X + 1) / X by field_simp]; field_simp
  rw [mul_div_assoc, mul_div_assoc (4 * (n : ℂ) ^ 2 - 1), b1, b2]
  field_simp

end Separation.TestLine
