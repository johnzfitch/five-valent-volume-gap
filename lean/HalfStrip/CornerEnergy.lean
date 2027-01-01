/-
The corner with two zero traces, part 1: the weights `W(y)`, a smooth version of `e^{2 φ(y)}` with `γ₁ ≤ φ' ≤ γ₂`, and the weighted estimate
for a nonnegative solution of a differential inequality on the line. All steps of the energy estimate are cases of this estimate.
-/
import Mathlib

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology

/-- A weight that grows at a rate between `2 γ₁` and `2 γ₂`. -/
structure IsWeight (γ₁ γ₂ K : ℝ) (W W' : ℝ → ℝ) : Prop where
  pos₁ : 0 < γ₁
  deriv : ∀ y, HasDerivAt W (W' y) y
  cont : Continuous W'
  pos : ∀ y, 0 < W y
  lower : ∀ y, 2 * γ₁ * W y ≤ W' y
  upper : ∀ y, W' y ≤ 2 * γ₂ * W y
  bound : ∀ y, W y ≤ K * Real.exp (2 * γ₁ * y)

theorem IsWeight.continuous {γ₁ γ₂ K : ℝ} {W W' : ℝ → ℝ} (h : IsWeight γ₁ γ₂ K W W') : Continuous W :=
  continuous_iff_continuousAt.2 fun y => (h.deriv y).continuousAt

/-- A continuous function that vanishes for `y ≥ c` and is `O(e^{γ y})` is integrable. -/
theorem integrable_of_exp {f : ℝ → ℝ} (hf : Continuous f) {c γ M : ℝ} (hγ : 0 < γ) (h0 : ∀ y, c ≤ y → f y = 0)
    (hM : ∀ y, |f y| ≤ M * Real.exp (γ * y)) : Integrable f := by
  have h1 : IntegrableOn f (Iic c) := by
    have h2 : IntegrableOn (fun y => M * Real.exp (γ * y)) (Iic c) := (integrableOn_exp_mul_Iic hγ c).const_mul M
    exact h2.mono' hf.aestronglyMeasurable (.of_forall hM)
  have h3 : IntegrableOn f (Ioi c) :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi c)).congr_fun (fun y hy => (h0 y (le_of_lt hy)).symm) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := c)]
  exact h1.union h3

theorem tendsto_of_exp {f : ℝ → ℝ} {c γ M : ℝ} (hγ : 0 < γ) (h0 : ∀ y, c ≤ y → f y = 0) (hM : ∀ y, |f y| ≤ M * Real.exp (γ * y)) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  constructor
  · refine squeeze_zero_norm hM ?_
    have : Tendsto (fun y : ℝ => γ * y) atBot atBot := tendsto_id.const_mul_atBot hγ
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul M
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop c).mono fun y hy => (h0 y hy).symm)

/-- `W D` for `D` that vanishes for `y ≥ c` and is `O(e^{-γ₁ y})`. -/
theorem IsWeight.mul_bound {γ₁ γ₂ K : ℝ} {W W' : ℝ → ℝ} (h : IsWeight γ₁ γ₂ K W W') {D : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y, |D y| ≤ M * Real.exp (-γ₁ * y)) (y : ℝ) : |W y * D y| ≤ K * M * Real.exp (γ₁ * y) := by
  rw [abs_mul, abs_of_pos (h.pos y)]
  calc W y * |D y| ≤ (K * Real.exp (2 * γ₁ * y)) * (M * Real.exp (-γ₁ * y)) :=
        mul_le_mul (h.bound y) (hM y) (abs_nonneg _) ((h.pos y).le.trans (h.bound y))
    _ = K * M * (Real.exp (2 * γ₁ * y) * Real.exp (-γ₁ * y)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem IsWeight.integrable {γ₁ γ₂ K : ℝ} {W W' : ℝ → ℝ} (h : IsWeight γ₁ γ₂ K W W') {D : ℝ → ℝ} (hD : Continuous D) {c M : ℝ}
    (h0 : ∀ y, c ≤ y → D y = 0) (hM : ∀ y, |D y| ≤ M * Real.exp (-γ₁ * y)) : Integrable fun y => W y * D y :=
  integrable_of_exp (c := c) (h.continuous.mul hD) h.pos₁ (fun y hy => by rw [h0 y hy, mul_zero]) (h.mul_bound hM)

/-- **The weighted estimate.** Let `D ≥ 0`, `D' = σ D + R` with `R² ≤ 4 D P`. If `W' + σ W` is at least `2 λ W`, or at most `-2 λ W`,
then `λ² ∫ W D ≤ ∫ W P`. -/
theorem IsWeight.estimate {γ₁ γ₂ K : ℝ} {W W' : ℝ → ℝ} (h : IsWeight γ₁ γ₂ K W W') {D R P : ℝ → ℝ} {c M σ l : ℝ}
    (hD : ∀ y, HasDerivAt D (σ * D y + R y) y) (hR : Continuous R) (hP : Continuous P) (hD0 : ∀ y, 0 ≤ D y) (hP0 : ∀ y, 0 ≤ P y)
    (hDc : ∀ y, c ≤ y → D y = 0) (hPc : ∀ y, c ≤ y → P y = 0) (hDM : ∀ y, D y ≤ M * Real.exp (-γ₁ * y))
    (hPM : ∀ y, P y ≤ M * Real.exp (-γ₁ * y)) (hRD : ∀ y, R y ^ 2 ≤ 4 * (D y * P y)) (hl : 0 < l)
    (hs : (∀ y, 2 * l * W y ≤ W' y + σ * W y) ∨ ∀ y, W' y + σ * W y ≤ -(2 * l * W y)) :
    l ^ 2 * ∫ y, W y * D y ≤ ∫ y, W y * P y := by
  have hDk : Continuous D := continuous_iff_continuousAt.2 fun y => (hD y).continuousAt
  have hDM' : ∀ y, |D y| ≤ M * Real.exp (-γ₁ * y) := fun y => by rw [abs_of_nonneg (hD0 y)]; exact hDM y
  have hPM' : ∀ y, |P y| ≤ M * Real.exp (-γ₁ * y) := fun y => by rw [abs_of_nonneg (hP0 y)]; exact hPM y
  have hR1 : ∀ y, |R y| ≤ l * D y + P y / l := fun y => by
    refine abs_le_of_sq_le_sq ((hRD y).trans ?_) (by have := hD0 y; have := hP0 y; positivity)
    have e : (l * D y + P y / l) ^ 2 - 4 * (D y * P y) = (l * D y - P y / l) ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg (l * D y - P y / l)]
  have hRc : ∀ y, c ≤ y → R y = 0 := fun y hy => by
    have := hR1 y; rw [hDc y hy, hPc y hy] at this; simpa using this
  have hRM : ∀ y, |R y| ≤ (l * M + M / l) * Real.exp (-γ₁ * y) := fun y => by
    refine (hR1 y).trans ?_
    calc _ ≤ l * (M * Real.exp (-γ₁ * y)) + (M * Real.exp (-γ₁ * y)) / l := by gcongr; exacts [hDM y, hPM y]
      _ = _ := by ring
  have iD := h.integrable hDk hDc hDM'
  have iP := h.integrable hP hPc hPM'
  have iR := h.integrable hR hRc hRM
  have iW : Integrable fun y => W' y * D y := by
    refine Integrable.mono' (iD.const_mul (2 * γ₂)) (h.cont.mul hDk).aestronglyMeasurable (.of_forall fun y => ?_)
    have h1 := h.pos y; have h2 := h.lower y; have h3 := h.pos₁
    have h4 : 0 ≤ W' y := le_trans (by positivity) h2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h4 (hD0 y)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.upper y) (hD0 y)
  have hz := tendsto_of_exp (f := fun y => W y * D y) (c := c) h.pos₁ (fun y hy => by rw [hDc y hy, mul_zero]) (h.mul_bound hDM')
  have hint := integral_of_hasDerivAt_of_tendsto (fun y => (h.deriv y).mul (hD y))
    ((iW.add ((iD.const_mul σ).add iR)).congr (.of_forall fun y => by simp only [Pi.add_apply]; ring)) hz.1 hz.2
  have e : ∫ y, (W' y + σ * W y) * D y = -∫ y, W y * R y := by
    have i1 : Integrable fun y => (W' y + σ * W y) * D y := (iW.add (iD.const_mul σ)).congr (.of_forall fun y => by simp only [Pi.add_apply]; ring)
    have : ∫ y, ((W' y + σ * W y) * D y + W y * R y) = 0 := by
      rw [sub_zero] at hint; rw [← hint]; exact integral_congr_ae (.of_forall fun y => by ring)
    rw [integral_add i1 iR] at this; linarith
  have i1 : Integrable fun y => (W' y + σ * W y) * D y := (iW.add (iD.const_mul σ)).congr (.of_forall fun y => by simp only [Pi.add_apply]; ring)
  have b1 : 2 * l * ∫ y, W y * D y ≤ |∫ y, W y * R y| := by
    rcases hs with hs | hs
    · have : ∫ y, 2 * l * (W y * D y) ≤ ∫ y, (W' y + σ * W y) * D y :=
        integral_mono (iD.const_mul _) i1 fun y => by simp only [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hs y) (hD0 y)
      rw [integral_const_mul, e] at this
      exact this.trans (neg_le_abs _)
    · have : ∫ y, (W' y + σ * W y) * D y ≤ ∫ y, -(2 * l) * (W y * D y) :=
        integral_mono i1 (iD.const_mul _) fun y => by
          have := mul_le_mul_of_nonneg_right (hs y) (hD0 y); simp only; linarith
      rw [integral_const_mul, e] at this
      exact le_trans (by linarith) (le_abs_self _)
  have b2 : |∫ y, W y * R y| ≤ l * (∫ y, W y * D y) + (∫ y, W y * P y) / l := by
    rw [← integral_const_mul, ← integral_div, ← integral_add (iD.const_mul _) (iP.div_const _)]
    refine abs_integral_le_integral_abs.trans (integral_mono iR.abs ((iD.const_mul _).add (iP.div_const _)) fun y => ?_)
    simp only [abs_mul, abs_of_pos (h.pos y)]
    calc W y * |R y| ≤ W y * (l * D y + P y / l) := mul_le_mul_of_nonneg_left (hR1 y) (h.pos y).le
      _ = _ := by ring
  have b3 : l * ∫ y, W y * D y ≤ (∫ y, W y * P y) / l := by linarith
  rw [le_div_iff₀ hl] at b3
  linarith

/-- The weight as a function of `p = s t = e^{-y}`. -/
noncomputable def wt (ε γ₁ γ₂ p : ℝ) : ℝ := (p ^ (2 * γ₂) + ε * p ^ (2 * γ₁))⁻¹

theorem isWeight_wt {ε γ₁ γ₂ : ℝ} (hε : 0 < ε) (h1 : 0 < γ₁) (h2 : γ₁ ≤ γ₂) :
    ∃ W', IsWeight γ₁ γ₂ ε⁻¹ (fun y => wt ε γ₁ γ₂ (Real.exp (-y))) W' := by
  have e : ∀ y, wt ε γ₁ γ₂ (Real.exp (-y)) = (Real.exp (-(2 * γ₂) * y) + ε * Real.exp (-(2 * γ₁) * y))⁻¹ := fun y => by
    rw [wt, ← Real.exp_mul, ← Real.exp_mul]; ring_nf
  have hd : ∀ a y : ℝ, HasDerivAt (fun y => Real.exp (-a * y)) (-a * Real.exp (-a * y)) y := fun a y => by
    have := ((hasDerivAt_id y).const_mul (-a)).exp
    simpa [mul_comm] using this
  have hp : ∀ y, 0 < Real.exp (-(2 * γ₂) * y) + ε * Real.exp (-(2 * γ₁) * y) := fun y => by positivity
  refine ⟨fun y => (2 * γ₂ * Real.exp (-(2 * γ₂) * y) + ε * (2 * γ₁ * Real.exp (-(2 * γ₁) * y))) /
    (Real.exp (-(2 * γ₂) * y) + ε * Real.exp (-(2 * γ₁) * y)) ^ 2, h1, fun y => ?_, ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · simp only [e]
    refine (((hd (2 * γ₂) y).add ((hd (2 * γ₁) y).const_mul ε)).inv (hp y).ne').congr_deriv ?_
    simp only [Pi.add_apply]; ring
  · exact Continuous.div (by fun_prop) (by fun_prop) fun y => (pow_pos (hp y) 2).ne'
  · rw [e]; exact inv_pos.2 (hp y)
  · simp only [e]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (hp y) (pow_pos (hp y) 2), pow_two, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hp y).le
    have := Real.exp_pos (-(2 * γ₂) * y)
    nlinarith
  · simp only [e]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (hp y) 2) (hp y), pow_two, ← mul_assoc (2 * γ₂) (_ + _) (_ + _)]
    refine mul_le_mul_of_nonneg_right ?_ (hp y).le
    have := mul_pos hε (Real.exp_pos (-(2 * γ₁) * y))
    nlinarith
  · simp only [e]
    have : ε⁻¹ * Real.exp (2 * γ₁ * y) = (ε * Real.exp (-(2 * γ₁) * y))⁻¹ := by
      rw [mul_inv, ← Real.exp_neg]; ring_nf
    rw [this]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_left (Real.exp_pos _).le)

end HalfStrip.Corner
