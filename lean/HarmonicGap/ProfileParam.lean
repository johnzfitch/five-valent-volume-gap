/-
The integrals `∫₀¹ xⁿ f(z²(1 - x²)) cos(2xzw) dx` and `∫₀¹ xⁿ f(z²(1 - x²)) sin(2xzw) dx`: their derivatives in `z` and `w`, and the
relations from integration by parts. The profile at the right end is such an integral with `U(1 + v)/4 = z²`, `U(1 - v)/4 = w²`.
-/
import Mathlib

namespace HarmonicGap.Param

open MeasureTheory Set intervalIntegral

/-- Differentiation under the integral over a bounded interval, for a jointly continuous derivative in one variable. -/
theorem hasDerivAt_integral {F F' : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) (hF' : Continuous fun p : ℝ × ℝ => F' p.1 p.2)
    (h : ∀ t x, HasDerivAt (fun t => F t x) (F' t x) t) (a b t : ℝ) :
    HasDerivAt (fun t => ∫ x in a..b, F t x) (∫ x in a..b, F' t x) t := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hF'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M)
    (Metric.closedBall_mem_nhds t one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact .of_forall fun s => (hF.comp (by fun_prop : Continuous fun x : ℝ => (s, x))).aestronglyMeasurable
  · exact (hF.comp (by fun_prop : Continuous fun x : ℝ => (t, x))).intervalIntegrable _ _
  · exact (hF'.comp (by fun_prop : Continuous fun x : ℝ => (t, x))).aestronglyMeasurable
  · exact .of_forall fun x hx s hs => hM (s, x) ⟨hs, uIoc_subset_uIcc hx⟩
  · exact intervalIntegrable_const
  · exact .of_forall fun x _ s _ => h s x

/-- The same for functions of two variables. -/
theorem hasFDerivAt_integral {F A B : ℝ × ℝ → ℝ → ℝ} (hF : Continuous fun p : (ℝ × ℝ) × ℝ => F p.1 p.2)
    (hA : Continuous fun p : (ℝ × ℝ) × ℝ => A p.1 p.2) (hB : Continuous fun p : (ℝ × ℝ) × ℝ => B p.1 p.2)
    (h : ∀ p x, HasFDerivAt (fun p => F p x) (A p x • ContinuousLinearMap.fst ℝ ℝ ℝ + B p x • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (a b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p => ∫ x in a..b, F p x)
      ((∫ x in a..b, A p x) • ContinuousLinearMap.fst ℝ ℝ ℝ + (∫ x in a..b, B p x) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hF' : Continuous fun q : (ℝ × ℝ) × ℝ => A q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + B q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (hA.smul continuous_const).add (hB.smul continuous_const)
  have hs (p : ℝ × ℝ) : Continuous fun x : ℝ => (p, x) := by fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hF'.continuousOn
  have := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (a := a) (b := b) (F := F)
    (F' := fun p x => A p x • ContinuousLinearMap.fst ℝ ℝ ℝ + B p x • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀ := p) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds p one_pos)
    (.of_forall fun s => (hF.comp (hs s)).aestronglyMeasurable) ((hF.comp (hs p)).intervalIntegrable _ _)
    (hF'.comp (hs p)).aestronglyMeasurable (.of_forall fun x hx s hs => hM (s, x) ⟨hs, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const (.of_forall fun x _ s _ => h s x)
  convert this using 1
  rw [intervalIntegral.integral_add, intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  · exact ((hA.comp (hs p)).smul continuous_const).intervalIntegrable _ _
  · exact ((hB.comp (hs p)).smul continuous_const).intervalIntegrable _ _

/-- `∫₀¹ xⁿ f(z²(1 - x²)) cos(2xzw) dx`. -/
noncomputable def C (f : ℝ → ℝ) (n : ℕ) (z w : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ n * f (z ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * z * w)

/-- `∫₀¹ xⁿ f(z²(1 - x²)) sin(2xzw) dx`. -/
noncomputable def S (f : ℝ → ℝ) (n : ℕ) (z w : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ n * f (z ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * z * w)

theorem continuous_C {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) : Continuous fun p : ℝ × ℝ => C f n p.1 p.2 :=
  continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := fun (p : ℝ × ℝ) x =>
    x ^ n * f (p.1 ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * p.1 * p.2)) (by unfold Function.uncurry; fun_prop) 0 1

theorem continuous_S {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) : Continuous fun p : ℝ × ℝ => S f n p.1 p.2 :=
  continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := fun (p : ℝ × ℝ) x =>
    x ^ n * f (p.1 ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * p.1 * p.2)) (by unfold Function.uncurry; fun_prop) 0 1

section

variable {f f' : ℝ → ℝ} (hf : ∀ a, HasDerivAt f (f' a) a) (hf' : Continuous f')

include hf in
theorem cont : Continuous f := continuous_iff_continuousAt.2 fun a => (hf a).continuousAt

include hf in
private theorem fderiv_arg (x : ℝ) (p : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => f (p.1 ^ 2 * (1 - x ^ 2)))
    ((f' (p.1 ^ 2 * (1 - x ^ 2)) * (2 * p.1 * (1 - x ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  have h1 : HasDerivAt (fun z : ℝ => f (z ^ 2 * (1 - x ^ 2))) (f' (p.1 ^ 2 * (1 - x ^ 2)) * (2 * p.1 * (1 - x ^ 2))) p.1 := by
    refine ((hf (p.1 ^ 2 * (1 - x ^ 2))).comp p.1 ((hasDerivAt_pow 2 p.1).mul_const (1 - x ^ 2))).congr_deriv ?_
    simp
  exact h1.comp_hasFDerivAt p hasFDerivAt_fst

private theorem fderiv_phase (x : ℝ) (p : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => 2 * x * p.1 * p.2)
    ((2 * x * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * x * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * x)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  refine this.congr_fderiv ?_
  ext <;> simp
  ring

include hf hf' in
theorem hasFDerivAt_C (n : ℕ) (p : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => C f n p.1 p.2)
    ((2 * p.1 * (C f' n p.1 p.2 - C f' (n + 2) p.1 p.2) - 2 * p.2 * S f (n + 1) p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(2 * p.1 * S f (n + 1) p.1 p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hc := cont hf
  have := hasFDerivAt_integral (F := fun p x => x ^ n * f (p.1 ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * p.1 * p.2))
    (A := fun p x => 2 * p.1 * (x ^ n * f' (p.1 ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * p.1 * p.2) -
      x ^ (n + 2) * f' (p.1 ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * p.1 * p.2)) -
      2 * p.2 * (x ^ (n + 1) * f (p.1 ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * p.1 * p.2)))
    (B := fun p x => -(2 * p.1 * (x ^ (n + 1) * f (p.1 ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * p.1 * p.2))))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun p x => by
      refine (((fderiv_arg hf x p).const_mul (x ^ n)).mul (fderiv_phase x p).cos).congr_fderiv ?_
      ext <;> simp <;> ring) 0 1 p
  refine this.congr_fderiv ?_
  congr 2
  · rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub]
    · rfl
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  · rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    rfl

include hf hf' in
theorem hasFDerivAt_S (n : ℕ) (p : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => S f n p.1 p.2)
    ((2 * p.1 * (S f' n p.1 p.2 - S f' (n + 2) p.1 p.2) + 2 * p.2 * C f (n + 1) p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * p.1 * C f (n + 1) p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hc := cont hf
  have := hasFDerivAt_integral (F := fun p x => x ^ n * f (p.1 ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * p.1 * p.2))
    (A := fun p x => 2 * p.1 * (x ^ n * f' (p.1 ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * p.1 * p.2) -
      x ^ (n + 2) * f' (p.1 ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * p.1 * p.2)) +
      2 * p.2 * (x ^ (n + 1) * f (p.1 ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * p.1 * p.2)))
    (B := fun p x => 2 * p.1 * (x ^ (n + 1) * f (p.1 ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * p.1 * p.2)))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun p x => by
      refine (((fderiv_arg hf x p).const_mul (x ^ n)).mul (fderiv_phase x p).sin).congr_fderiv ?_
      ext <;> simp <;> ring) 0 1 p
  refine this.congr_fderiv ?_
  congr 2
  · rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub]
    · rfl
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  · rw [intervalIntegral.integral_const_mul]
    rfl

include hf hf' in
/-- The derivative along a curve. -/
theorem hasDerivAt_C (n : ℕ) {z w : ℝ → ℝ} {z' w' t : ℝ} (hz : HasDerivAt z z' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t => C f n (z t) (w t)) ((2 * z t * (C f' n (z t) (w t) - C f' (n + 2) (z t) (w t)) -
      2 * w t * S f (n + 1) (z t) (w t)) * z' + -(2 * z t * S f (n + 1) (z t) (w t)) * w') t := by
  refine ((hasFDerivAt_C hf hf' n (z t, w t)).comp_hasDerivAt t (hz.prodMk hw)).congr_deriv ?_
  simp

include hf hf' in
theorem hasDerivAt_S (n : ℕ) {z w : ℝ → ℝ} {z' w' t : ℝ} (hz : HasDerivAt z z' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t => S f n (z t) (w t)) ((2 * z t * (S f' n (z t) (w t) - S f' (n + 2) (z t) (w t)) +
      2 * w t * C f (n + 1) (z t) (w t)) * z' + (2 * z t * C f (n + 1) (z t) (w t)) * w') t := by
  refine ((hasFDerivAt_S hf hf' n (z t, w t)).comp_hasDerivAt t (hz.prodMk hw)).congr_deriv ?_
  simp

include hf in
private theorem deriv_arg (z x : ℝ) : HasDerivAt (fun x : ℝ => f (z ^ 2 * (1 - x ^ 2))) (f' (z ^ 2 * (1 - x ^ 2)) * (-(2 * z ^ 2 * x))) x := by
  have := (hf (z ^ 2 * (1 - x ^ 2))).comp x (((hasDerivAt_pow 2 x).const_sub 1).const_mul (z ^ 2))
  refine this.congr_deriv ?_
  norm_num
  ring_nf
  simp

private theorem deriv_phase (z w x : ℝ) : HasDerivAt (fun x : ℝ => 2 * x * z * w) (2 * z * w) x := by
  have := (((hasDerivAt_id x).const_mul 2).mul_const z).mul_const w
  simpa using this

include hf hf' in
/-- Integration by parts with `x^(m+1) f cos`. -/
theorem parts_C (m : ℕ) (z w : ℝ) : f 0 * Real.cos (2 * z * w) =
    (m + 1) * C f m z w - 2 * z ^ 2 * C f' (m + 2) z w - 2 * z * w * S f (m + 1) z w := by
  have hc := cont hf
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x : ℝ => x ^ (m + 1) * f (z ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * z * w))
    (f' := fun x => ((m : ℝ) + 1) * (x ^ m * f (z ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * z * w)) -
      2 * z ^ 2 * (x ^ (m + 2) * f' (z ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * z * w)) -
      2 * z * w * (x ^ (m + 1) * f (z ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * z * w)))
    (fun x _ => by
      refine (((hasDerivAt_pow (m + 1) x).mul (deriv_arg hf z x)).mul (deriv_phase z w x).cos).congr_deriv ?_
      push_cast; simp; ring) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  · simp at this
    unfold C S
    linarith
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

include hf hf' in
/-- Integration by parts with `x^(m+1) f sin`. -/
theorem parts_S (m : ℕ) (z w : ℝ) : f 0 * Real.sin (2 * z * w) =
    (m + 1) * S f m z w - 2 * z ^ 2 * S f' (m + 2) z w + 2 * z * w * C f (m + 1) z w := by
  have hc := cont hf
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x : ℝ => x ^ (m + 1) * f (z ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * z * w))
    (f' := fun x => ((m : ℝ) + 1) * (x ^ m * f (z ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * z * w)) -
      2 * z ^ 2 * (x ^ (m + 2) * f' (z ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * z * w)) +
      2 * z * w * (x ^ (m + 1) * f (z ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * z * w)))
    (fun x _ => by
      refine (((hasDerivAt_pow (m + 1) x).mul (deriv_arg hf z x)).mul (deriv_phase z w x).sin).congr_deriv ?_
      push_cast; simp; ring) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  · simp at this
    unfold C S
    linarith
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

include hf hf' in
/-- Integration by parts with `f sin`. -/
theorem parts_S_zero (z w : ℝ) : f 0 * Real.sin (2 * z * w) = -(2 * z ^ 2 * S f' 1 z w) + 2 * z * w * C f 0 z w := by
  have hc := cont hf
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x : ℝ => f (z ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * z * w))
    (f' := fun x => -(2 * z ^ 2 * (x ^ 1 * f' (z ^ 2 * (1 - x ^ 2)) * Real.sin (2 * x * z * w))) +
      2 * z * w * (x ^ 0 * f (z ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * z * w)))
    (fun x _ => by
      refine ((deriv_arg hf z x).mul (deriv_phase z w x).sin).congr_deriv ?_
      ring) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at this
  · simp at this
    unfold C S
    simp
    linarith
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end

/-- A linear relation `z²(1 - x²) f₂ + f₁ = z²(1 - x²) f - c f - g` between the functions, integrated. -/
theorem ode_C {f f₁ f₂ g : ℝ → ℝ} (hf : Continuous f) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hg : Continuous g) {c : ℝ}
    (h : ∀ a, a * f₂ a + f₁ a = a * f a - c * f a - g a) (n : ℕ) (z w : ℝ) :
    z ^ 2 * (C f₂ n z w - C f₂ (n + 2) z w) + C f₁ n z w = z ^ 2 * (C f n z w - C f (n + 2) z w) - c * C f n z w - C g n z w := by
  have i (g : ℝ → ℝ) (hg : Continuous g) (n : ℕ) :
      IntervalIntegrable (fun x : ℝ => x ^ n * g (z ^ 2 * (1 - x ^ 2)) * Real.cos (2 * x * z * w)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold C
  rw [← intervalIntegral.integral_sub (i _ h₂ _) (i _ h₂ _), ← intervalIntegral.integral_sub (i _ hf _) (i _ hf _),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (((i _ h₂ _).sub (i _ h₂ _)).const_mul _) (i _ h₁ _),
    ← intervalIntegral.integral_sub (((i _ hf _).sub (i _ hf _)).const_mul _) ((i _ hf _).const_mul _),
    ← intervalIntegral.integral_sub ((((i _ hf _).sub (i _ hf _)).const_mul _).sub ((i _ hf _).const_mul _)) (i _ hg _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have := h (z ^ 2 * (1 - x ^ 2))
  linear_combination x ^ n * Real.cos (2 * x * z * w) * this

end HarmonicGap.Param
