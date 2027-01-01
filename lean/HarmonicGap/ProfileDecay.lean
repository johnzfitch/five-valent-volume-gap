/-
The bounds: `|P_k| ≤ C (1 + U)^(-1/2)`, `|P_0 - P_k| ≤ C U`, and the absolute convergence of the integral of the difference of masses.
-/
import HarmonicGap.ProfileEquation

namespace HarmonicGap.Decay

open MeasureTheory Set intervalIntegral Param Laguerre Equation

/-- `A ∫₀¹ e^(-A(1 - x²)) dx ≤ 1`. -/
theorem integral_exp_le {A : ℝ} (hA : 0 ≤ A) : A * ∫ x in (0 : ℝ)..1, Real.exp (-(A * (1 - x ^ 2))) ≤ 1 := by
  have h1 : ∫ x in (0 : ℝ)..1, Real.exp (-(A * (1 - x ^ 2))) ≤ ∫ x in (0 : ℝ)..1, Real.exp (-(A * (1 - x))) := by
    refine integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun x hx => Real.exp_le_exp.2 ?_
    have : A * (1 - x) ≤ A * (1 - x ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [hx.1, hx.2]) hA
    linarith
  have h2 := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := fun x : ℝ => Real.exp (-(A * (1 - x))))
    (f' := fun x => A * Real.exp (-(A * (1 - x))))
    (fun x _ => by
      refine ((((hasDerivAt_id x).const_sub 1).const_mul A).neg.exp).congr_deriv ?_
      simp only [id, Pi.neg_apply]; ring) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at h2
  calc _ ≤ A * ∫ x in (0 : ℝ)..1, Real.exp (-(A * (1 - x))) := by gcongr
    _ = 1 - Real.exp (-A) := by rw [h2]; simp
    _ ≤ 1 := by linarith [Real.exp_pos (-A)]

/-- The average of the exponential. -/
noncomputable def avg (z : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, Real.exp (-(z ^ 2 / 2 * (1 - x ^ 2)))

theorem avg_nonneg (z : ℝ) : 0 ≤ avg z := integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le

theorem sq_avg_le (z : ℝ) : z ^ 2 * avg z ≤ 2 := by
  have := integral_exp_le (A := z ^ 2 / 2) (by positivity)
  rw [avg]; linarith

theorem avg_le_one (z : ℝ) : avg z ≤ 1 := by
  have : avg z ≤ ∫ x in (0 : ℝ)..1, (1 : ℝ) :=
    integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const fun x hx =>
      Real.exp_le_one_iff.2 (by
        have : 0 ≤ z ^ 2 / 2 * (1 - x ^ 2) := mul_nonneg (by positivity) (by nlinarith [hx.1, hx.2])
        linarith)
  simpa using this

theorem mul_avg_le {z : ℝ} (hz : 0 ≤ z) : z * avg z ≤ 2 := by
  have h1 := sq_avg_le z
  have h2 := avg_le_one z
  have h3 := avg_nonneg z
  rcases le_total z 1 with h | h
  · nlinarith
  · nlinarith [mul_nonneg hz h3]

private theorem weight {f : ℝ → ℝ} {M : ℝ} (hf : ∀ a, 0 ≤ a → |f a| ≤ M * Real.exp (-(a / 2))) (n : ℕ) (z : ℝ) {t x : ℝ} (ht : |t| ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : ‖x ^ n * f (z ^ 2 * (1 - x ^ 2)) * t‖ ≤ M * Real.exp (-(z ^ 2 / 2 * (1 - x ^ 2))) := by
  have h1 := hf (z ^ 2 * (1 - x ^ 2)) (mul_nonneg (by positivity) (by nlinarith [hx.1, hx.2]))
  rw [show z ^ 2 * (1 - x ^ 2) / 2 = z ^ 2 / 2 * (1 - x ^ 2) by ring] at h1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx.1 n)]
  calc _ ≤ 1 * |f (z ^ 2 * (1 - x ^ 2))| * 1 := by gcongr; exact pow_le_one₀ hx.1 hx.2
    _ ≤ _ := by linarith

theorem abs_C_le {f : ℝ → ℝ} {M : ℝ} (hf : ∀ a, 0 ≤ a → |f a| ≤ M * Real.exp (-(a / 2))) (n : ℕ) (z w : ℝ) :
    |C f n z w| ≤ M * avg z := by
  rw [C, avg, ← intervalIntegral.integral_const_mul]
  exact norm_integral_le_of_norm_le zero_le_one (.of_forall fun x hx => weight hf n z (Real.abs_cos_le_one _) (Ioc_subset_Icc_self hx))
    (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem abs_S_le {f : ℝ → ℝ} {M : ℝ} (hf : ∀ a, 0 ≤ a → |f a| ≤ M * Real.exp (-(a / 2))) (n : ℕ) (z w : ℝ) :
    |S f n z w| ≤ M * avg z := by
  rw [S, avg, ← intervalIntegral.integral_const_mul]
  exact norm_integral_le_of_norm_le zero_le_one (.of_forall fun x hx => weight hf n z (Real.abs_sin_le_one _) (Ioc_subset_Icc_self hx))
    (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem sqrt_factor_le {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) : √((1 + v) / Real.pi) ≤ 1 := by
  refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  rw [one_pow, div_le_one Real.pi_pos]
  linarith [hv.2, Real.pi_gt_three]

theorem prof_decay (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ U, 0 ≤ U → ∀ v ∈ Icc (-1 : ℝ) 1, |prof k U v| ≤ K / √(1 + U) := by
  obtain ⟨M, hM, h⟩ := phi_bound k
  refine ⟨M * 5, by positivity, fun U hU v hv => ?_⟩
  have h1 : 0 ≤ 1 + v := by linarith [hv.1]
  set z := √(U * (1 + v) / 4)
  have hz : z ^ 2 = U * (1 + v) / 4 := Real.sq_sqrt (by positivity)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have ha := avg_nonneg z
  have hs : √((1 + v) / Real.pi) * √(1 + U) ≤ 1 + 2 * z := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : (1 + v) / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [hv.2, Real.pi_gt_three]
    have h3 : (1 + v) / Real.pi * U ≤ (1 + v) * U := by
      gcongr
      exact div_le_self h1 (by linarith [Real.pi_gt_three])
    nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.2 (by linarith)), prof_eq_C k hU hv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc _ = √((1 + v) / Real.pi) * √(1 + U) * |C (phi k) 0 z √(U * (1 - v) / 4)| := by ring
    _ ≤ (1 + 2 * z) * (M * avg z) := by gcongr; exact abs_C_le h 0 _ _
    _ = M * (avg z + 2 * (z * avg z)) := by ring
    _ ≤ _ := by gcongr; linarith [avg_le_one z, mul_avg_le hz0]

/-- The profiles agree at `U = 0`. -/
theorem prof_sub (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ U, 0 ≤ U → ∀ v ∈ Icc (-1 : ℝ) 1, |prof 0 U v - prof k U v| ≤ K * U := by
  obtain ⟨M, hM, h⟩ := phi1_bound 0
  obtain ⟨M', hM', h'⟩ := phi1_bound k
  have hb (a : ℝ) (ha : 0 ≤ a) : |phi 0 a - phi k a| ≤ (M + M') * a := by
    have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun a => phi 0 a - phi k a)
      (f' := fun a => phi1 0 a - phi1 k a) (C := M + M') (x := 0) (y := a)
      (fun x _ => ((hasDerivAt_phi 0 x).sub (hasDerivAt_phi k x)).hasDerivWithinAt)
      (fun x (hx : 0 ≤ x) => by
        have e : Real.exp (-(x / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        calc ‖phi1 0 x - phi1 k x‖ ≤ |phi1 0 x| + |phi1 k x| := abs_sub _ _
          _ ≤ M * Real.exp (-(x / 2)) + M' * Real.exp (-(x / 2)) := add_le_add (h x hx) (h' x hx)
          _ ≤ M * 1 + M' * 1 := by gcongr
          _ = _ := by ring) (mem_Ici.2 le_rfl) (mem_Ici.2 ha)
    simpa [phi_zero, abs_of_nonneg ha] using this
  refine ⟨M + M', by positivity, fun U hU v hv => ?_⟩
  have h1 : 0 ≤ 1 + v := by linarith [hv.1]
  have hz : √(U * (1 + v) / 4) ^ 2 = U * (1 + v) / 4 := Real.sq_sqrt (by positivity)
  have hc0 := continuous_phi 0
  have hck := continuous_phi k
  rw [prof_eq_C 0 hU hv, prof_eq_C k hU hv, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), C, C,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have : ‖∫ x in (0 : ℝ)..1, (x ^ 0 * phi 0 (√(U * (1 + v) / 4) ^ 2 * (1 - x ^ 2)) *
        Real.cos (2 * x * √(U * (1 + v) / 4) * √(U * (1 - v) / 4)) - x ^ 0 * phi k (√(U * (1 + v) / 4) ^ 2 * (1 - x ^ 2)) *
        Real.cos (2 * x * √(U * (1 + v) / 4) * √(U * (1 - v) / 4)))‖ ≤ (M + M') * U * |1 - 0| := by
    refine norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have h2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [pow_zero, one_mul, one_mul, ← sub_mul, norm_mul, hz]
    calc _ ≤ (M + M') * (U * (1 + v) / 4 * (1 - x ^ 2)) * 1 := by
          gcongr
          · exact hb _ (by positivity)
          · exact Real.abs_cos_le_one _
      _ ≤ (M + M') * (U * 1 * 1) * 1 := by
          rw [mul_div_assoc]
          gcongr
          · linarith [hv.2]
          · nlinarith [hx.1]
      _ = _ := by ring
  rw [sub_zero, abs_one, mul_one] at this
  calc _ ≤ 1 * ((M + M') * U) := mul_le_mul (sqrt_factor_le hv) this (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The mass (the definition of `Profile.lean`). -/
noncomputable def mass (k : ℕ) (U : ℝ) : ℝ := ∫ t in (0 : ℝ)..Real.pi, prof k U (-Real.cos t) ^ 2

theorem neg_cos_mem (t : ℝ) : -Real.cos t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [Real.cos_le_one t], by linarith [Real.neg_one_le_cos t]⟩

theorem mass_eq_ext (k : ℕ) {U : ℝ} (hU : 0 ≤ U) : mass k U = ∫ t in (0 : ℝ)..Real.pi, ext k U (-Real.cos t) ^ 2 := by
  rw [mass]
  exact intervalIntegral.integral_congr fun t _ => by simp only [prof_eq_ext k hU (neg_cos_mem t)]

theorem continuous_ext_cos (k : ℕ) : Continuous fun p : ℝ × ℝ => ext k p.1 (-Real.cos p.2) :=
  (continuous_ext k).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, -Real.cos p.2))

theorem continuousOn_mass (k : ℕ) : ContinuousOn (mass k) (Ici 0) := by
  have h := continuous_ext_cos k
  refine (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := fun U t => ext k U (-Real.cos t) ^ 2)
    (by unfold Function.uncurry; fun_prop) 0 Real.pi).continuousOn.congr fun U hU => mass_eq_ext k hU

theorem abs_mass_sub (k : ℕ) {U B : ℝ} (hU : 0 ≤ U) (h : ∀ v ∈ Icc (-1 : ℝ) 1, |prof 0 U v ^ 2 - prof k U v ^ 2| ≤ B) :
    |mass 0 U - mass k U| ≤ B * Real.pi := by
  have hi (k : ℕ) : IntervalIntegrable (fun t => ext k U (-Real.cos t) ^ 2) volume 0 Real.pi :=
    ((continuous_ext_cos k).comp (by fun_prop : Continuous fun t : ℝ => (U, t))).pow 2 |>.intervalIntegrable _ _
  rw [mass_eq_ext 0 hU, mass_eq_ext k hU, ← intervalIntegral.integral_sub (hi 0) (hi k)]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (C := B)
    (f := fun t => ext 0 U (-Real.cos t) ^ 2 - ext k U (-Real.cos t) ^ 2) fun t _ => by
      rw [← prof_eq_ext 0 hU (neg_cos_mem t), ← prof_eq_ext k hU (neg_cos_mem t)]
      exact h _ (neg_cos_mem t)
  rwa [sub_zero, abs_of_pos Real.pi_pos] at this

theorem integrable (k : ℕ) : IntegrableOn (fun U => (mass 0 U - mass k U) / U) (Ioi 0) := by
  obtain ⟨K₀, h0, H0⟩ := prof_decay 0
  obtain ⟨K₁, h1, H1⟩ := prof_decay k
  obtain ⟨K₂, h2, H2⟩ := prof_sub k
  have hc : ContinuousOn (fun U => (mass 0 U - mass k U) / U) (Ioi 0) :=
    ((((continuousOn_mass 0).sub (continuousOn_mass k)).mono Ioi_subset_Ici_self).div continuousOn_id fun x hx => (mem_Ioi.1 hx).ne')
  set K := (K₂ * (K₀ + K₁) + (K₀ ^ 2 + K₁ ^ 2)) * Real.pi
  have hK : 0 ≤ K := by positivity
  refine ((integrable_inv_one_add_sq.const_mul (2 * K)).integrableOn (s := Ioi 0)).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun U (hU : 0 < U) => ?_))
  have hb (k : ℕ) (K : ℝ) (hK : 0 ≤ K) (H : ∀ U, 0 ≤ U → ∀ v ∈ Icc (-1 : ℝ) 1, |prof k U v| ≤ K / √(1 + U)) (v : ℝ)
      (hv : v ∈ Icc (-1 : ℝ) 1) : |prof k U v| ≤ K ∧ prof k U v ^ 2 ≤ K ^ 2 / U := by
    have h := H U hU.le v hv
    refine ⟨h.trans (div_le_self hK (Real.one_le_sqrt.2 (by linarith))), ?_⟩
    calc prof k U v ^ 2 = |prof k U v| ^ 2 := (sq_abs _).symm
      _ ≤ (K / √(1 + U)) ^ 2 := by gcongr
      _ = K ^ 2 / (1 + U) := by rw [div_pow, Real.sq_sqrt (by linarith)]
      _ ≤ _ := by gcongr; linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hU, div_le_iff₀ hU, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rcases le_total U 1 with hU1 | hU1
  · have := abs_mass_sub k hU.le (B := K₂ * U * (K₀ + K₁)) fun v hv => by
      rw [sq_sub_sq, abs_mul, mul_comm]
      have a := (hb 0 K₀ h0 H0 v hv).1
      have b := (hb k K₁ h1 H1 v hv).1
      gcongr
      · exact H2 U hU.le v hv
      · exact (abs_add_le _ _).trans (add_le_add a b)
    have h3 : K₂ * U * (K₀ + K₁) * Real.pi ≤ K * U := by
      have : 0 ≤ (K₀ ^ 2 + K₁ ^ 2) * Real.pi * U := by positivity
      simp only [K]; linarith
    calc _ ≤ K * U * (1 + 1) := by gcongr; exact this.trans h3; nlinarith
      _ = _ := by ring
  · have := abs_mass_sub k hU.le (B := (K₀ ^ 2 + K₁ ^ 2) / U) fun v hv => by
      have a := (hb 0 K₀ h0 H0 v hv).2
      have b := (hb k K₁ h1 H1 v hv).2
      rw [add_div, abs_le]
      constructor <;> nlinarith [sq_nonneg (prof 0 U v), sq_nonneg (prof k U v)]
    have h3 : (K₀ ^ 2 + K₁ ^ 2) / U * Real.pi ≤ K / U := by
      rw [div_mul_eq_mul_div]
      gcongr
      have : 0 ≤ K₂ * (K₀ + K₁) * Real.pi := by positivity
      simp only [K]; linarith
    calc _ ≤ K / U * (2 * U ^ 2) := by gcongr; exact this.trans h3; nlinarith
      _ = _ := by field_simp

end HarmonicGap.Decay
