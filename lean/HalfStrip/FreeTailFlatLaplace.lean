/-
The Laplace transform `F = ∫_0^∞ e^{-ax} J₀(bx) dx`, `Re a > 0`: `(a² + b²) F² = 1` and `Re F ≥ 0`.
-/
import HalfStrip.FreeTailFlatBessel

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology
open scoped Interval

theorem sq_add_ne {a : ℂ} (ha : 0 < a.re) (r : ℝ) : a ^ 2 + (r : ℂ) ^ 2 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
    Complex.zero_im] at h1 h2
  have h3 : a.im = 0 := by
    have : a.re * a.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ha.ne'
    · exact h
  rw [h3] at h1
  nlinarith [mul_self_nonneg r, mul_pos ha ha]

theorem D_ne {a : ℂ} (ha : 0 < a.re) (b θ : ℝ) : a ^ 2 + (b : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2 ≠ 0 := by
  have := sq_add_ne ha (b * Real.sin θ)
  rwa [Complex.ofReal_mul, mul_pow] at this

/-- The average that gives the Laplace transform. -/
noncomputable def H (a : ℂ) (b : ℝ) : ℂ := ∫ θ in (0 : ℝ)..Real.pi, a / (a ^ 2 + (b : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2)

/-- The derivative of the integrand in `b`. -/
noncomputable def Hd (a : ℂ) (b θ : ℝ) : ℂ := -(2 * a * b * (Real.sin θ : ℂ) ^ 2) / (a ^ 2 + (b : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ 2

theorem continuous_Hd {a : ℂ} (ha : 0 < a.re) : Continuous (Function.uncurry (Hd a)) := by
  unfold Hd Function.uncurry
  refine Continuous.div (by fun_prop) (by fun_prop) fun p => pow_ne_zero 2 (D_ne ha _ _)

theorem hasDerivAt_H {a : ℂ} (ha : 0 < a.re) (b : ℝ) : HasDerivAt (H a) (∫ θ in (0 : ℝ)..Real.pi, Hd a b θ) b := by
  have hc := continuous_Hd ha
  have e : H a = fun b => H a 0 + ∫ β in (0 : ℝ)..b, ∫ θ in (0 : ℝ)..Real.pi, Hd a β θ := by
    funext b
    rw [intervalIntegral_intervalIntegral_swap
      ((hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))]
    have e1 : ∀ θ, ∫ β in (0 : ℝ)..b, Hd a β θ =
        a / (a ^ 2 + (b : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) - a / (a ^ 2 + ((0 : ℝ) : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) := by
      intro θ
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun β : ℝ => a / (a ^ 2 + (β : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2)) (fun β _ => ?_) ?_
      · have h1 : HasDerivAt (fun β : ℝ => (β : ℂ)) 1 β := Complex.ofRealCLM.hasDerivAt
        have h := (hasDerivAt_const β a).div (((h1.pow 2).mul_const ((Real.sin θ : ℂ) ^ 2)).const_add (a ^ 2)) (D_ne ha β θ)
        refine h.congr_deriv ?_
        rw [Hd]
        congr 1
        simp only [Nat.cast_ofNat]
        ring
      · exact (hc.comp (by fun_prop : Continuous fun β : ℝ => (β, θ))).intervalIntegrable _ _
    simp_rw [e1]
    rw [intervalIntegral.integral_sub]
    · simp only [H]
      ring
    all_goals
      refine Continuous.intervalIntegrable ?_ _ _
      exact Continuous.div (by fun_prop) (by fun_prop) fun θ => D_ne ha _ _
  rw [e]
  have hk : Continuous fun β => ∫ θ in (0 : ℝ)..Real.pi, Hd a β θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 Real.pi
  exact (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _) (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt).const_add _

theorem ode_alg {a b s c D : ℂ} (hD : D = a ^ 2 + b ^ 2 * s ^ 2) (h0 : D ≠ 0) (hs : c ^ 2 = 1 - s ^ 2) :
    (a ^ 2 + b ^ 2) * (-(2 * a * b * s ^ 2) / D ^ 2) + b * (a / D) =
      a * b * (((c * c + s * -s) * D - s * c * (b ^ 2 * (2 * s ^ (2 - 1) * c))) / D ^ 2) := by
  field_simp
  rw [hD]
  simp only [Nat.add_one_sub_one, pow_one]
  linear_combination (a * b * (-a ^ 2 + b ^ 2 * s ^ 2)) * hs

theorem H_ode {a : ℂ} (ha : 0 < a.re) (b : ℝ) : (a ^ 2 + (b : ℂ) ^ 2) * ∫ θ in (0 : ℝ)..Real.pi, Hd a b θ = -(b * H a b) := by
  have i1 : Continuous fun θ => Hd a b θ := (continuous_Hd ha).comp (by fun_prop : Continuous fun θ : ℝ => (b, θ))
  have i2 : Continuous fun θ : ℝ => a / (a ^ 2 + (b : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ => D_ne ha _ _
  have key : ∫ θ in (0 : ℝ)..Real.pi, ((a ^ 2 + (b : ℂ) ^ 2) * Hd a b θ + b * (a / (a ^ 2 + (b : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ => a * b * ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) / (a ^ 2 + (b : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2)))]
    · simp
    · intro θ _
      have h1 : HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ)) (Real.cos θ : ℂ) θ := (Real.hasDerivAt_sin θ).ofReal_comp
      have h2 : HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ)) ((-Real.sin θ : ℝ) : ℂ) θ := (Real.hasDerivAt_cos θ).ofReal_comp
      have h := ((h1.mul h2).div (((h1.pow 2).const_mul ((b : ℂ) ^ 2)).const_add (a ^ 2)) (D_ne ha b θ)).const_mul (a * b)
      refine h.congr_deriv ?_
      have hD := D_ne ha b θ
      have hs : (Real.cos θ : ℂ) ^ 2 = 1 - (Real.sin θ : ℂ) ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ
        rw [← Complex.ofReal_one, ← this]
        push_cast
        ring
      rw [Hd]
      simp only [Nat.cast_ofNat, Complex.ofReal_neg, Pi.mul_apply]
      exact (ode_alg rfl hD hs).symm
    · exact ((i1.const_mul _).add (i2.const_mul _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((i1.const_mul _).intervalIntegrable _ _) ((i2.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at key
  rw [H]
  linear_combination key

theorem H_sq {a : ℂ} (ha : 0 < a.re) (b : ℝ) : (a ^ 2 + (b : ℂ) ^ 2) * H a b ^ 2 = (Real.pi : ℂ) ^ 2 := by
  have h : ∀ b : ℝ, HasDerivAt (fun b : ℝ => (a ^ 2 + (b : ℂ) ^ 2) * H a b ^ 2) 0 b := by
    intro b
    have h1 : HasDerivAt (fun β : ℝ => (β : ℂ)) 1 b := Complex.ofRealCLM.hasDerivAt
    refine (((h1.pow 2).const_add (a ^ 2)).mul ((hasDerivAt_H ha b).pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    linear_combination (2 * H a b) * H_ode ha b
  have := is_const_of_deriv_eq_zero (fun b => (h b).differentiableAt) (fun b => (h b).deriv) b 0
  rw [this]
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  simp only [H, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul]
  field_simp

theorem H_re {a : ℂ} (ha : 0 < a.re) (b : ℝ) : 0 ≤ (H a b).re := by
  have i2 : Continuous fun θ : ℝ => a / (a ^ 2 + (b : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ => D_ne ha _ _
  have e : (H a b).re = ∫ θ in (0 : ℝ)..Real.pi, (a / (a ^ 2 + (b : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (i2.intervalIntegrable _ _)).symm
  rw [e]
  refine intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have hr : 0 ≤ b ^ 2 * Real.sin θ ^ 2 := by positivity
  generalize b ^ 2 * Real.sin θ ^ 2 = r at *
  rw [Complex.div_re, ← add_div]
  refine div_nonneg ?_ (Complex.normSq_nonneg _)
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have : a.re * (a.re * a.re - a.im * a.im + r) + a.im * (a.re * a.im + a.im * a.re + 0) = a.re * (a.re ^ 2 + a.im ^ 2 + r) := by ring
  rw [this]
  positivity

theorem integral_exp_cos {a : ℂ} (ha : 0 < a.re) (r : ℝ) :
    ∫ x in Ioi (0 : ℝ), Complex.exp (-a * x) * (Real.cos (r * x) : ℂ) = a / (a ^ 2 + (r : ℂ) ^ 2) := by
  have h1 : (-a + r * Complex.I).re < 0 := by simpa using ha
  have h2 : (-a - r * Complex.I).re < 0 := by simpa using ha
  have e : ∀ x : ℝ, Complex.exp (-a * x) * (Real.cos (r * x) : ℂ) =
      1 / 2 * (Complex.exp ((-a + r * Complex.I) * x) + Complex.exp ((-a - r * Complex.I) * x)) := by
    intro x
    rw [Complex.ofReal_cos, Complex.cos, show (-a + r * Complex.I) * x = -a * x + (r * x : ℝ) * Complex.I by push_cast; ring,
      show (-a - r * Complex.I) * x = -a * x + -(r * x : ℝ) * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_add (integrableOn_exp_mul_complex_Ioi h1 0) (integrableOn_exp_mul_complex_Ioi h2 0),
    integral_exp_mul_complex_Ioi h1, integral_exp_mul_complex_Ioi h2]
  have n1 : -a + r * Complex.I ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have n2 : -a - r * Complex.I ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have n3 := sq_add_ne ha r
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The Laplace transform of `J₀(bx)`. -/
theorem laplace_J0 {a : ℂ} (ha : 0 < a.re) (b : ℝ) :
    ∫ x in Ioi (0 : ℝ), Complex.exp (-a * x) * (J0 (b * x) : ℂ) = 1 / Real.pi * H a b := by
  have : IsFiniteMeasure (volume.restrict (Ι 0 Real.pi)) := ⟨by simp⟩
  have hi : Integrable (fun x : ℝ => Complex.exp (-a * x)) (volume.restrict (Ioi 0)) := integrableOn_exp_mul_complex_Ioi (by simpa using ha) 0
  have h : Integrable (Function.uncurry fun (θ : ℝ) (x : ℝ) => (Real.cos (b * x * Real.sin θ) : ℂ) * Complex.exp (-a * x))
      ((volume.restrict (Ι 0 Real.pi)).prod (volume.restrict (Ioi 0))) :=
    (hi.comp_snd _).bdd_mul (c := 1) (by fun_prop : Continuous fun q : ℝ × ℝ => (Real.cos (b * q.2 * Real.sin q.1) : ℂ)).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Complex.norm_real]; exact Real.abs_cos_le_one _)
  have e := intervalIntegral_integral_swap h
  have e1 : ∀ θ, ∫ x in Ioi (0 : ℝ), (Real.cos (b * x * Real.sin θ) : ℂ) * Complex.exp (-a * x) = a / (a ^ 2 + (b : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) := by
    intro θ
    have := integral_exp_cos ha (b * Real.sin θ)
    rw [Complex.ofReal_mul, mul_pow] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [mul_comm, show b * x * Real.sin θ = b * Real.sin θ * x by ring]
  simp_rw [e1] at e
  rw [H, e, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [J0, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  push_cast
  ring

end HalfStrip.FreeTail.Flat
