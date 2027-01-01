/-
"Two Reflections at Fixed Common Spin", the high end: the limit that gives the number `α` of `CAP.md`, Section 3.
-/
import TwoReflections.RightPeak

namespace TwoReflections.Right.Peak

open Complex MeasureTheory Set Filter Topology Sph

theorem vb_shift (t x y : ℝ) : vb 1 t x (Real.pi + y) = cexp (-(t / 2)) * (I * Complex.cosh ((x + y * I) / 2)) := by
  have e1 : cexp (Real.pi / 2 * I) = I := exp_pi_div_two_mul_I
  have e2 : cexp (-(Real.pi / 2 * I)) = -I := by rw [exp_neg, e1, inv_I]
  rw [vb, Complex.cosh, show ((x : ℂ) + (1 : ℝ) * ((Real.pi + y : ℝ) : ℂ) * I) / 2 = Real.pi / 2 * I + (x + y * I) / 2 by push_cast; ring, neg_add, exp_add, exp_add, e1, e2]
  ring

/-- The change of variables. -/
theorem mono_scaled (S : ℕ) (k p t : ℝ) : mono k p 0 S t * cexp (I * p * t) =
    (Real.cosh t * Real.exp (-t) : ℝ) * (cexp (-(I * k * Real.pi)) * I ^ S) * ∫ v, gg S k (zz S p) t v := by
  set h := Real.exp (-t) with hh
  have hpos : 0 < h := Real.exp_pos _
  set W : ℝ × ℝ → ℂ := fun v => wt k (zz S p) (ab 0 S) t v.1 v.2
  have hms : MeasurableSet (univ ×ˢ Ioc 0 (2 * Real.pi) : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioc
  have e1 : sph (wt k (zz S p) (ab 0 S)) t = ∫ v, (univ ×ˢ Ioc 0 (2 * Real.pi)).indicator W v := by
    rw [integral_indicator hms, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]; rfl
  have e2 : ∫ v, (univ ×ˢ Ioc 0 (2 * Real.pi)).indicator W v = (h ^ 2 : ℝ) • ∫ v : ℝ × ℝ, (univ ×ˢ Ioc 0 (2 * Real.pi)).indicator W (h • v + (0, Real.pi)) := by
    rw [Measure.integral_comp_smul volume (fun v => (univ ×ˢ Ioc 0 (2 * Real.pi)).indicator W (v + (0, Real.pi))) h, integral_add_right_eq_self]
    have : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [this, abs_of_pos (by positivity), smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have e3 : ∀ v : ℝ × ℝ, (univ ×ˢ Ioc 0 (2 * Real.pi)).indicator W (h • v + (0, Real.pi)) =
      (cexp (-(I * k * Real.pi)) * I ^ S * (cexp (-(t / 2)) ^ S * cexp (t * zz S p))) * gg S k (zz S p) t v := fun v => by
    obtain ⟨x, y⟩ := v
    rw [indicator_apply, gg]
    have c : (h • ((x, y) : ℝ × ℝ) + (0, Real.pi) ∈ (univ ×ˢ Ioc 0 (2 * Real.pi) : Set (ℝ × ℝ))) ↔ h * y ∈ Ioc (-Real.pi) Real.pi := by
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mem_prod, mem_univ, true_and, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [c]
    split_ifs with hy
    swap
    · simp
    have hP : (0 : ℝ) < big t x y := mul_pos (Real.exp_pos _) (size_pos _ _ _)
    have e4 : size t (h * x) (Real.pi + h * y) = h * big t x y := by
      rw [big, ← mul_assoc, hh, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have e5 : ((h * big t x y : ℝ) : ℂ) ^ (-(zz S p)) = cexp (t * zz S p) * (big t x y : ℂ) ^ (-(zz S p)) := by
      rw [ofReal_mul, mul_cpow_ofReal_nonneg hpos.le hP.le, cpow_def_of_ne_zero (ofReal_ne_zero.2 hpos.ne'), ← ofReal_log hpos.le, hh, Real.log_exp]
      congr 2; push_cast; ring
    simp only [W, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, add_zero, wt, ab, pow_zero, one_mul]
    rw [add_comm (h * y) Real.pi, e4, e5, vb_shift, show -(I * k * ((Real.pi + h * y : ℝ) : ℂ)) = -(I * k * Real.pi) + -(I * k * ((h * y : ℝ) : ℂ)) by push_cast; ring,
      exp_add, mul_pow, mul_pow]
    ring
  rw [mono, zero_add, e1, e2]
  simp only [e3]
  rw [integral_const_mul, real_smul, hh]
  have e6 : ((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (cexp (-(t / 2)) ^ S * cexp (t * zz S p)) * cexp (I * p * t) = ((Real.exp (-t) : ℝ) : ℂ) := by
    push_cast
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, zz]; congr 1; push_cast; ring
  rw [ofReal_mul, ← e6]; ring

theorem tendsto_h : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_neg_atTop_nhds_zero, .of_forall fun _ => (Real.exp_pos _).ne'⟩

theorem tendsto_big (x y : ℝ) : Tendsto (fun t => big t x y) atTop (𝓝 (2 + (x ^ 2 + y ^ 2) / 2)) := by
  -- `cosh X - cos Y = 2 sinh² (X/2) + 2 sin² (Y/2)`
  have hre : ∀ u : ℝ, Tendsto (fun h : ℝ => Real.sinh (h * u) / h) (𝓝[≠] 0) (𝓝 u) := fun u => by
    have h1 : HasDerivAt (fun h : ℝ => Real.sinh (h * u)) u 0 := by
      have h2 : HasDerivAt (fun h : ℝ => h * u) u 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const u
      simpa using h2.sinh
    exact h1.tendsto_slope.congr' (.of_forall fun h => by simp [slope_def_field])
  have him : ∀ u : ℝ, Tendsto (fun h : ℝ => Real.sin (h * u) / h) (𝓝[≠] 0) (𝓝 u) := fun u => by
    have h1 : HasDerivAt (fun h : ℝ => Real.sin (h * u)) u 0 := by
      have h2 : HasDerivAt (fun h : ℝ => h * u) u 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const u
      simpa using h2.sin
    exact h1.tendsto_slope.congr' (.of_forall fun h => by simp [slope_def_field])
  have k1 := (((hre (x / 2)).pow 2).const_mul 2).add (((him (y / 2)).pow 2).const_mul 2)
  have k2 := k1.comp tendsto_h
  have c0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have k3 : Tendsto (fun t => Real.cosh (Real.exp (-t) * x) + Real.cos (Real.exp (-t) * y)) atTop (𝓝 (1 + 1)) := by
    refine Tendsto.add ?_ ?_
    · have := (Real.continuous_cosh.tendsto 0).comp (by simpa using c0.mul_const x : Tendsto (fun t : ℝ => Real.exp (-t) * x) atTop (𝓝 0))
      rw [Real.cosh_zero] at this; exact this
    · have := (Real.continuous_cos.tendsto 0).comp (by simpa using c0.mul_const y : Tendsto (fun t : ℝ => Real.exp (-t) * y) atTop (𝓝 0))
      rw [Real.cos_zero] at this; exact this
  have k4 := k2.add k3
  rw [show 2 * (x / 2) ^ 2 + 2 * (y / 2) ^ 2 + (1 + 1) = 2 + (x ^ 2 + y ^ 2) / 2 by ring] at k4
  refine k4.congr fun t => ?_
  have e1 : Real.cosh (Real.exp (-t) * x) = 1 + 2 * Real.sinh (Real.exp (-t) * (x / 2)) ^ 2 := by
    rw [show Real.exp (-t) * x = 2 * (Real.exp (-t) * (x / 2)) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring
  have e2 : Real.cos (Real.exp (-t) * y) = 1 - 2 * Real.sin (Real.exp (-t) * (y / 2)) ^ 2 := by
    rw [show Real.exp (-t) * y = 2 * (Real.exp (-t) * (y / 2)) by ring, Real.cos_two_mul, Real.cos_sq']; ring
  have e3 := exp_scale t
  have e4 : Real.exp (2 * t) = 1 / Real.exp (-t) ^ 2 := by rw [eq_div_iff (by positivity)]; exact e3
  simp only [Function.comp]
  rw [big_eq, e4, e1, e2]
  field_simp
  ring

theorem tendsto_gg (S : ℕ) (k : ℝ) (z : ℂ) (v : ℝ × ℝ) : Tendsto (fun t => gg S k z t v) atTop (𝓝 (((2 + (v.1 ^ 2 + v.2 ^ 2) / 2 : ℝ) : ℂ) ^ (-z))) := by
  obtain ⟨x, y⟩ := v
  have c0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have cy : Tendsto (fun t : ℝ => Real.exp (-t) * y) atTop (𝓝 0) := by simpa using c0.mul_const y
  have cx : Tendsto (fun t : ℝ => Real.exp (-t) * x) atTop (𝓝 0) := by simpa using c0.mul_const x
  have h1 : Tendsto (fun t : ℝ => cexp (-(I * k * ((Real.exp (-t) * y : ℝ) : ℂ)))) atTop (𝓝 1) := by
    have : Continuous fun u : ℝ => cexp (-(I * k * (u : ℂ))) := by fun_prop
    have h := (this.tendsto 0).comp cy
    rw [show cexp (-(I * k * ((0 : ℝ) : ℂ))) = 1 by simp] at h; exact h
  have h2 : Tendsto (fun t : ℝ => Complex.cosh (((Real.exp (-t) * x : ℝ) + (Real.exp (-t) * y : ℝ) * I) / 2) ^ S) atTop (𝓝 1) := by
    have : Continuous fun u : ℝ × ℝ => Complex.cosh (((u.1 : ℂ) + (u.2 : ℂ) * I) / 2) ^ S := by fun_prop
    have h := (this.tendsto (0, 0)).comp (cx.prodMk_nhds cy)
    rw [show Complex.cosh ((((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) / 2) ^ S = 1 by simp] at h; exact h
  have hpos : 0 < 2 + (x ^ 2 + y ^ 2) / 2 := by positivity
  have h3 : Tendsto (fun t : ℝ => (big t x y : ℂ) ^ (-z)) atTop (𝓝 (((2 + (x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ) ^ (-z))) :=
    Tendsto.cpow ((continuous_ofReal.tendsto _).comp (tendsto_big x y)) tendsto_const_nhds (ofReal_mem_slitPlane.2 hpos)
  have h4 := (h1.mul h2).mul h3
  rw [one_mul, one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [cy.eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)] with t ht
  rw [gg, ite_eq_left (Ioo_subset_Ioc_self ht)]

/-- **The number `α`.** -/
theorem tendsto_alpha {S : ℕ} (hS : 1 ≤ S) (k p : ℝ) : Tendsto (fun t => mono k p 0 S t * cexp (I * p * t)) atTop
    (𝓝 (Real.pi * (cexp (-(I * k * Real.pi)) * I ^ S) * (2 ^ (1 - zz S p) / (zz S p - 1)))) := by
  have hz := zz_re' p S
  obtain ⟨K, hK⟩ := gg_bound hS k hz
  have h1S : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hmeas : ∀ t, AEStronglyMeasurable (gg S k (zz S p) t) volume := fun t => by
    have hb : Continuous fun v : ℝ × ℝ => (big t v.1 v.2 : ℂ) ^ (-zz S p) := by
      refine Continuous.cpow ?_ continuous_const fun v => ofReal_mem_slitPlane.2 (mul_pos (Real.exp_pos _) (size_pos _ _ _))
      unfold big size; fun_prop
    refine Measurable.aestronglyMeasurable (Measurable.ite ?_ ?_ measurable_const)
    · exact measurableSet_Ioc.preimage (by fun_prop : Measurable fun v : ℝ × ℝ => Real.exp (-t) * v.2)
    · refine ((Continuous.mul ?_ ?_).mul hb).measurable <;> fun_prop
  have lim := tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := fun t => gg S k (zz S p) t) (fun v => K * dom v) (.of_forall hmeas)
    ((eventually_ge_atTop 1).mono fun t ht => .of_forall (hK t ht)) (integrable_dom.const_mul K) (.of_forall fun v => tendsto_gg S k (zz S p) v)
  rw [plane (by rw [hz]; linarith)] at lim
  have hc : Tendsto (fun t : ℝ => ((Real.cosh t * Real.exp (-t) : ℝ) : ℂ)) atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
    refine (continuous_ofReal.tendsto _).comp ?_
    have h2 : Tendsto (fun t : ℝ => (1 + Real.exp (-t) ^ 2) / 2) atTop (𝓝 ((1 + 0 ^ 2) / 2)) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero.pow 2).const_add 1).div_const 2
    rw [show ((1 : ℝ) + 0 ^ 2) / 2 = 1 / 2 by norm_num] at h2
    refine h2.congr fun t => ?_
    have e2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    rw [Real.cosh_eq]; linear_combination (-1 / 2 : ℝ) * e2
  have fin := (hc.mul_const (cexp (-(I * k * Real.pi)) * I ^ S)).mul lim
  simp only [mono_scaled]
  convert fin using 2
  push_cast; ring

end TwoReflections.Right.Peak
