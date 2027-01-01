/-
The change of the potential under the displacement as an analytic function with values in the algebra of the multipliers.
-/
import Separation.FamAlg
import Separation.FamShift

namespace Separation.Pot

open Set Filter Topology HalfStrip BoundedContinuousFunction Separation.Alg Separation.Shift

/-- A continuous function with a bound. -/
noncomputable def mk (f : ℝ × ℝ → ℝ) (hf : Continuous f) (C : ℝ) (h : ∀ p, |f p| ≤ C) : A := BoundedContinuousFunction.ofNormedAddCommGroup f hf C h

/-- The cut-off `1` for `s ≤ 2`, `0` for `s ≥ 3`. -/
noncomputable def psi (s : ℝ) : ℝ := 1 - Real.smoothTransition (s - 2)
/-- The cut-off `0` for `s ≤ 1/2`, `1` for `s ≥ 1`. -/
noncomputable def tht (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

lemma psi_cont : Continuous psi := continuous_const.sub (Real.smoothTransition.continuous.comp (by fun_prop))
lemma tht_cont : Continuous tht := Real.smoothTransition.continuous.comp (by fun_prop)
lemma psi_mem (s : ℝ) : 0 ≤ psi s ∧ psi s ≤ 1 := by
  have := Real.smoothTransition.nonneg (s - 2); have := Real.smoothTransition.le_one (s - 2); unfold psi; constructor <;> linarith
lemma tht_mem (s : ℝ) : 0 ≤ tht s ∧ tht s ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
lemma psi_one {s : ℝ} (h : s ≤ 2) : psi s = 1 := by rw [psi, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
lemma psi_zero {s : ℝ} (h : 3 ≤ s) : psi s = 0 := by rw [psi, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
lemma tht_one {s : ℝ} (h : 1 ≤ s) : tht s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma tht_zero {s : ℝ} (h : s ≤ 1 / 2) : tht s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `χ(s)`. -/
noncomputable def cX : A := mk (fun p => chi p.1) (chi_smooth.continuous.comp continuous_fst) 1 fun p => abs_le.2 ⟨by linarith [chi_nonneg p.1], chi_le _⟩
/-- `χ'(s)`. -/
noncomputable def cX' : A := mk (fun p => deriv chi p.1) (chi'_cont.comp continuous_fst) kk fun p => chi'_le _
/-- `sin t`. -/
noncomputable def sn : A := mk (fun p => Real.sin p.2) (by fun_prop) 1 fun p => Real.abs_sin_le_one _
/-- `cos t`. -/
noncomputable def cs : A := mk (fun p => Real.cos p.2) (by fun_prop) 1 fun p => Real.abs_cos_le_one _
/-- `e^(a s)`, cut off on the right. -/
noncomputable def eU (a : ℝ) (ha : 0 ≤ a) : A := mk (fun p => psi p.1 * Real.exp (a * p.1)) ((psi_cont.comp continuous_fst).mul (by fun_prop)) (Real.exp (a * 3)) fun p => by
  rw [abs_mul, abs_of_nonneg (psi_mem _).1, Real.abs_exp]
  rcases le_total p.1 3 with h | h
  · exact (mul_le_of_le_one_left (Real.exp_pos _).le (psi_mem _).2).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h ha))
  · rw [psi_zero h, zero_mul]; exact (Real.exp_pos _).le
/-- `e^(-a |s|)`. -/
noncomputable def eD (a : ℝ) (ha : 0 ≤ a) : A := mk (fun p => Real.exp (-(a * |p.1|))) (by fun_prop) 1 fun p => by
  rw [Real.abs_exp, Real.exp_le_one_iff]; have := abs_nonneg p.1; nlinarith
/-- `e^(-|s|)`, cut off on the left. -/
noncomputable def eT : A := mk (fun p => tht p.1 * Real.exp (-|p.1|)) ((tht_cont.comp continuous_fst).mul (by fun_prop)) 1 fun p => by
  rw [abs_mul, abs_of_nonneg (tht_mem _).1, Real.abs_exp]
  exact mul_le_one₀ (tht_mem _).2 (Real.exp_pos _).le (by rw [Real.exp_le_one_iff]; simp)

/-- `1 / φ'`. -/
noncomputable def bI (η : ℝ) : A := Ring.inverse (1 + η • cX')

/-- The growing and the decaying exponentials. -/
noncomputable def gr (a : ℝ) (ha : 0 ≤ a) (η : ℝ) : A :=
  eU a ha * (NormedSpace.exp (η • (a • (cX - 1))) - bI η) - eD a ha * (NormedSpace.exp (η • (-(a • (1 + cX)))) - bI η)

/-- `e^(-φ)`, cut off on the left. -/
noncomputable def ee (η : ℝ) : A := eT * NormedSpace.exp (η • (-cX))

/-- The denominators. -/
noncomputable def dd (z : ℝ) (η : ℝ) : A := 1 + ee η * ee η - z • (ee η * cs)

/-- `sinh φ / (cosh φ - (z/2) cos t)²`. -/
noncomputable def rr (z : ℝ) (η : ℝ) : A := (2 : ℝ) • (ee η * (1 - ee η * ee η) * (Ring.inverse (dd z η) * Ring.inverse (dd z η)))

/-- The change of the rational terms. -/
noncomputable def ra (z : ℝ) (η : ℝ) : A := sn * (rr z η - bI η * rr z 0)

/-- **The change of the potential.** -/
noncomputable def ww (m n lam ρ η : ℝ) : A :=
  (ρ * lam / 4) • (sn * gr 1 zero_le_one η) + (ρ ^ 2 / 8) • (sn * cs * gr 2 zero_le_two η) + ((1 - 4 * m ^ 2) / 2) • ra 2 η + ((4 * n ^ 2 - 1) / 2) • ra (-2) η

lemma an_c (z : ℝ) {F : ℝ → A} (h : AnalyticAt ℝ F 0) : AnalyticAt ℝ (fun η => z • F η) 0 := AnalyticAt.smul (f := fun _ : ℝ => z) analyticAt_const h

lemma an_one : AnalyticAt ℝ (fun η : ℝ => (1 : A) + η • cX') 0 := analyticAt_const.add (an_lin _)

lemma unit_one : IsUnit ((1 : A) + (0 : ℝ) • cX') := by rw [zero_smul, add_zero]; exact isUnit_one

lemma an_bI : AnalyticAt ℝ bI 0 := an_inv an_one unit_one

lemma bI_zero : bI 0 = 1 := by unfold bI; rw [zero_smul, add_zero, Ring.inverse_one]

lemma an_gr (a : ℝ) (ha : 0 ≤ a) : AnalyticAt ℝ (gr a ha) 0 :=
  (analyticAt_const.mul ((an_exp (an_lin _)).sub an_bI)).sub (analyticAt_const.mul ((an_exp (an_lin _)).sub an_bI))

lemma an_ee : AnalyticAt ℝ ee 0 := analyticAt_const.mul (an_exp (an_lin _))

lemma an_dd (z : ℝ) : AnalyticAt ℝ (dd z) 0 := (analyticAt_const.add (an_ee.mul an_ee)).sub (an_c z (an_ee.mul analyticAt_const))

lemma ee_apply (η : ℝ) (p : ℝ × ℝ) : ee η p = tht p.1 * Real.exp (-|p.1|) * Real.exp (-(η * chi p.1)) := by
  unfold ee
  rw [BoundedContinuousFunction.mul_apply, exp_apply]
  congr 2
  show η • (-(chi p.1)) = _
  rw [smul_eq_mul, mul_neg]

lemma dd_apply (z η : ℝ) (p : ℝ × ℝ) : dd z η p = 1 + ee η p * ee η p - z * (ee η p * Real.cos p.2) := rfl

lemma unit_dd {z : ℝ} (hz : |z| ≤ 2) : IsUnit (dd z 0) := by
  have e0 : Real.exp (-(1 / 2 : ℝ)) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  refine unit_of_low (κ := (1 - Real.exp (-(1 / 2 : ℝ))) ^ 2) (by have := sub_pos.2 e0; positivity) fun p => ?_
  rw [dd_apply]
  have h1 : 0 ≤ ee 0 p ∧ ee 0 p ≤ Real.exp (-(1 / 2 : ℝ)) := by
    rw [ee_apply, zero_mul, neg_zero, Real.exp_zero, mul_one]
    refine ⟨mul_nonneg (tht_mem _).1 (Real.exp_pos _).le, ?_⟩
    rcases le_total p.1 (1 / 2) with h | h
    · rw [tht_zero h, zero_mul]; exact (Real.exp_pos _).le
    · exact (mul_le_of_le_one_left (Real.exp_pos _).le (tht_mem _).2).trans (Real.exp_le_exp.2 (by rw [abs_of_nonneg (by linarith)]; linarith))
  have h2 : z * (ee 0 p * Real.cos p.2) ≤ 2 * ee 0 p := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h1.1]
    have := Real.abs_cos_le_one p.2
    have h3 : ee 0 p * |Real.cos p.2| ≤ ee 0 p := mul_le_of_le_one_right h1.1 this
    exact mul_le_mul hz h3 (mul_nonneg h1.1 (abs_nonneg _)) (by norm_num)
  nlinarith [h1.1, h1.2]

lemma an_rr {z : ℝ} (hz : |z| ≤ 2) : AnalyticAt ℝ (rr z) 0 := by
  have h := an_inv (an_dd z) (unit_dd hz)
  exact an_c 2 ((an_ee.mul (analyticAt_const.sub (an_ee.mul an_ee))).mul (h.mul h))

lemma an_ra {z : ℝ} (hz : |z| ≤ 2) : AnalyticAt ℝ (ra z) 0 := analyticAt_const.mul ((an_rr hz).sub (an_bI.mul analyticAt_const))

lemma abs2 : |(2 : ℝ)| ≤ 2 := by norm_num
lemma abs2' : |(-2 : ℝ)| ≤ 2 := by norm_num

lemma an_ww (m n lam ρ : ℝ) : AnalyticAt ℝ (ww m n lam ρ) 0 :=
  (((an_c _ (analyticAt_const.mul (an_gr 1 _))).add (an_c _ (analyticAt_const.mul (an_gr 2 _)))).add (an_c _ (an_ra abs2))).add (an_c _ (an_ra abs2'))

lemma ww_zero (m n lam ρ : ℝ) : ww m n lam ρ 0 = 0 := by
  have h1 : ∀ a ha, gr a ha 0 = 0 := fun a ha => by
    unfold gr; rw [bI_zero, zero_smul, zero_smul, NormedSpace.exp_zero]; simp
  have h2 : ∀ z, ra z 0 = 0 := fun z => by unfold ra; rw [bI_zero]; simp
  unfold ww; rw [h1, h1, h2, h2]; simp

lemma sum_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f₁ f₂ f₃ f₄ : ℝ → E} {t c₁ c₂ c₃ c₄ C₁ C₂ : ℝ} (h1 : DifferentiableAt ℝ f₁ t) (h2 : DifferentiableAt ℝ f₂ t)
    (h3 : DifferentiableAt ℝ f₃ t) (h4 : DifferentiableAt ℝ f₄ t) (b1 : |c₁| ≤ C₁) (b2 : |c₂| ≤ C₂) :
    ‖deriv (fun η => c₁ • f₁ η + c₂ • f₂ η + c₃ • f₃ η + c₄ • f₄ η) t‖ ≤ C₁ * ‖deriv f₁ t‖ + C₂ * ‖deriv f₂ t‖ + |c₃| * ‖deriv f₃ t‖ + |c₄| * ‖deriv f₄ t‖ := by
  have h := (((h1.hasDerivAt.const_smul c₁).add (h2.hasDerivAt.const_smul c₂)).add (h3.hasDerivAt.const_smul c₃)).add (h4.hasDerivAt.const_smul c₄)
  have e : deriv (fun η => c₁ • f₁ η + c₂ • f₂ η + c₃ • f₃ η + c₄ • f₄ η) t = _ := h.deriv
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right b1 (norm_nonneg _))
  · exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right b2 (norm_nonneg _))
  · exact norm_smul_le _ _
  · exact norm_smul_le _ _

/-- The derivative is bounded for bounded `ρ`. -/
lemma ww_bound (m n lam R : ℝ) : ∃ C, ∀ ρ, |ρ| ≤ R → ‖deriv (ww m n lam ρ) 0‖ ≤ C := by
  have a1 : AnalyticAt ℝ (fun η => sn * gr 1 zero_le_one η) 0 := analyticAt_const.mul (an_gr 1 _)
  have a2 : AnalyticAt ℝ (fun η => sn * cs * gr 2 zero_le_two η) 0 := analyticAt_const.mul (an_gr 2 _)
  refine ⟨_, fun ρ hρ => sum_deriv (C₁ := R * |lam| / 4) (C₂ := R ^ 2 / 8) a1.differentiableAt a2.differentiableAt (an_ra abs2).differentiableAt (an_ra abs2').differentiableAt ?_ ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; gcongr
  · rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; gcongr

end Separation.Pot
