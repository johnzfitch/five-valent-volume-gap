/-
The Laguerre integral solves the integrated equation of the right end. With `U(1 + v)/4 = z²`, `U(1 - v)/4 = w²` the derivative in `U` and
then in `v` is computed under the integral over `x`, and the equation is a linear combination of integrations by parts in `x`.
-/
import HarmonicGap.ProfileParam
import HarmonicGap.ProfileLaguerre

namespace HarmonicGap.Equation

open MeasureTheory Set intervalIntegral Param Laguerre

/-- The profile (the definition of `Profile.lean`). -/
noncomputable def prof (k : ℕ) (U v : ℝ) : ℝ :=
  √((1 + v) / Real.pi) * (1 / 2 * ∫ x in (-1 : ℝ)..1, Real.exp (-(U * (1 + v) / 4 * (1 - x ^ 2))) *
    lag k (2 * (U * (1 + v) / 4 * (1 - x ^ 2))) * Real.cos (2 * x * √(U * (1 + v) / 4 * (U * (1 - v) / 4))))

theorem half_even {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ x, g (-x) = g x) : 1 / 2 * ∫ x in (-1 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, g x := by
  have h1 : ∫ x in (-1 : ℝ)..0, g x = ∫ x in (0 : ℝ)..1, g x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) g
    simp only [h, neg_zero] at this
    exact this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-1) 0) (hg.intervalIntegrable 0 1), h1]
  ring

theorem prof_eq_C (k : ℕ) {U v : ℝ} (hU : 0 ≤ U) (hv : v ∈ Icc (-1 : ℝ) 1) :
    prof k U v = √((1 + v) / Real.pi) * C (phi k) 0 √(U * (1 + v) / 4) √(U * (1 - v) / 4) := by
  have hX : 0 ≤ U * (1 + v) / 4 := by have := mul_nonneg hU (by linarith [hv.1] : 0 ≤ 1 + v); positivity
  have hc := continuous_phi k
  rw [prof]
  congr 1
  rw [C, ← half_even (by fun_prop) (fun x => by
    rw [show 2 * -x * √(U * (1 + v) / 4) * √(U * (1 - v) / 4) = -(2 * x * √(U * (1 + v) / 4) * √(U * (1 - v) / 4)) by ring, Real.cos_neg]
    simp)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [pow_zero, one_mul, phi, Real.sq_sqrt hX, Real.sqrt_mul hX, mul_assoc]

/-- The profile on the whole plane, in the variables of the integrals. -/
noncomputable def ext (k : ℕ) (U v : ℝ) : ℝ :=
  2 / √Real.pi * (√((1 + v) / 4) * C (phi k) 0 (√U * √((1 + v) / 4)) (√U * √((1 - v) / 4)))

theorem prof_eq_ext (k : ℕ) {U v : ℝ} (hU : 0 ≤ U) (hv : v ∈ Icc (-1 : ℝ) 1) : prof k U v = ext k U v := by
  have h1 : 0 ≤ (1 + v) / 4 := by linarith [hv.1]
  rw [prof_eq_C k hU hv, ext, mul_div_assoc, mul_div_assoc, Real.sqrt_mul hU, Real.sqrt_mul hU, ← mul_assoc]
  congr 1
  rw [show (1 + v) / Real.pi = 4 / Real.pi * ((1 + v) / 4) by ring, Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]

theorem continuous_ext (k : ℕ) : Continuous fun p : ℝ × ℝ => ext k p.1 p.2 := by
  have : Continuous fun p : ℝ × ℝ => C (phi k) 0 (√p.1 * √((1 + p.2) / 4)) (√p.1 * √((1 - p.2) / 4)) :=
    (continuous_C (continuous_phi k) 0).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ => (√p.1 * √((1 + p.2) / 4), √p.1 * √((1 - p.2) / 4)))
  unfold ext
  fun_prop

theorem ext_zero (k : ℕ) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) : ext k 0 v = √((1 + v) / Real.pi) := by
  rw [← prof_eq_ext k le_rfl hv, prof_eq_C k le_rfl hv]
  simp [C, phi_zero]

/-- The derivative in `U`, as a function of `√U`, `√((1 + v)/4)`, `√((1 - v)/4)`. -/
noncomputable def dU (k : ℕ) (s c e : ℝ) : ℝ :=
  c * (c ^ 2 * (C (phi1 k) 0 (s * c) (s * e) - C (phi1 k) 2 (s * c) (s * e)) - 2 * c * e * S (phi k) 1 (s * c) (s * e))

theorem continuous_dU (k : ℕ) : Continuous fun p : ℝ × ℝ × ℝ => dU k p.1 p.2.1 p.2.2 := by
  have hz : Continuous fun p : ℝ × ℝ × ℝ => (p.1 * p.2.1, p.1 * p.2.2) := by fun_prop
  have h1 := (continuous_C (continuous_phi1 k) 0).comp hz
  have h2 := (continuous_C (continuous_phi1 k) 2).comp hz
  have h3 := (continuous_S (continuous_phi k) 1).comp hz
  simp only [Function.comp_def] at h1 h2 h3
  unfold dU
  fun_prop

theorem hasDerivAt_U (k : ℕ) (c e : ℝ) {U : ℝ} (hU : 0 < U) :
    HasDerivAt (fun U => c * C (phi k) 0 (√U * c) (√U * e)) (dU k √U c e) U := by
  have hs := Real.hasDerivAt_sqrt hU.ne'
  have hs0 := (Real.sqrt_pos.2 hU).ne'
  refine ((hasDerivAt_C (hasDerivAt_phi k) (continuous_phi1 k) 0 (hs.mul_const c) (hs.mul_const e)).const_mul c).congr_deriv ?_
  rw [dU]
  field_simp
  ring

/-- The mixed derivative. -/
theorem hasDerivAt_v (k : ℕ) (s : ℝ) {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun v => dU k s √((1 + v) / 4) √((1 - v) / 4))
      ((s ^ 2 * v - (2 * k + 1)) / 4 * (√((1 + v) / 4) * C (phi k) 0 (s * √((1 + v) / 4)) (s * √((1 - v) / 4)))) v := by
  have hc0 : 0 < (1 + v) / 4 := by linarith [hv.1]
  have he0 : 0 < (1 - v) / 4 := by linarith [hv.2]
  have hc : HasDerivAt (fun v : ℝ => √((1 + v) / 4)) (1 / (8 * √((1 + v) / 4))) v := by
    refine ((((hasDerivAt_id v).const_add 1).div_const 4).sqrt hc0.ne').congr_deriv ?_
    simp only [id]
    field_simp; norm_num
  have he : HasDerivAt (fun v : ℝ => √((1 - v) / 4)) (-1 / (8 * √((1 - v) / 4))) v := by
    refine ((((hasDerivAt_id v).const_sub 1).div_const 4).sqrt he0.ne').congr_deriv ?_
    simp only [id]
    field_simp; norm_num
  have hz := hc.const_mul s
  have hw := he.const_mul s
  have hA0 := hasDerivAt_C (hasDerivAt_phi1 k) (continuous_phi2 k) 0 hz hw
  have hA2 := hasDerivAt_C (hasDerivAt_phi1 k) (continuous_phi2 k) 2 hz hw
  have hB := hasDerivAt_S (hasDerivAt_phi k) (continuous_phi1 k) 1 hz hw
  refine (hc.mul (((hc.pow 2).mul (hA0.sub hA2)).sub (((hc.const_mul 2).mul he).mul hB))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  have hv' : v = 2 * √((1 + v) / 4) ^ 2 - 2 * √((1 - v) / 4) ^ 2 := by rw [Real.sq_sqrt hc0.le, Real.sq_sqrt he0.le]; ring
  have hc1 := (Real.sqrt_pos.2 hc0).ne'
  have he1 := (Real.sqrt_pos.2 he0).ne'
  set c := √((1 + v) / 4)
  set e := √((1 - v) / 4)
  have r0 := ode_C (g := fun _ => 0) (continuous_phi k) (continuous_phi1 k) (continuous_phi2 k) continuous_const
    (fun a => by rw [phi_ode, sub_zero]) 0 (s * c) (s * e)
  have r0' : C (fun _ => 0) 0 (s * c) (s * e) = 0 := by simp [C]
  rw [r0'] at r0
  have p1 := parts_C (hasDerivAt_phi1 k) (continuous_phi2 k) 0 (s * c) (s * e)
  have p3 := parts_C (hasDerivAt_phi1 k) (continuous_phi2 k) 2 (s * c) (s * e)
  have q0 := parts_S_zero (hasDerivAt_phi k) (continuous_phi1 k) (s * c) (s * e)
  have q2 := parts_S (hasDerivAt_phi k) (continuous_phi1 k) 1 (s * c) (s * e)
  simp only [Nat.reduceAdd, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, one_mul] at r0 p1 p3 q0 q2 ⊢
  have p := p1.symm.trans p3
  have q := q0.symm.trans q2
  rw [← sub_eq_zero] at r0 p q ⊢
  have comb := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (c / 4 * ·) r0) (congrArg (c / 8 * ·) p))
    (congrArg ((e / 4 - c ^ 2 / (8 * e)) * ·) q)
  simp only [mul_zero, add_zero] at comb
  refine Eq.trans ?_ comb
  rw [show s ^ 2 * v = s ^ 2 * (2 * c ^ 2 - 2 * e ^ 2) by rw [← hv']]
  field_simp
  ring

/-- **Display (11)** in the integrated form. -/
theorem prof_equation (k : ℕ) {U v : ℝ} (hU : 0 ≤ U) (hv : v ∈ Icc (-1 : ℝ) 1) :
    prof k U v = √((1 + v) / Real.pi) +
      1 / 4 * ∫ p in Ioc 0 U ×ˢ Ioc (-1) v, (p.1 * p.2 - (2 * k + 1)) * prof k p.1 p.2 := by
  have hcont : Continuous fun p : ℝ × ℝ => (p.1 * p.2 - (2 * k + 1)) * ext k p.1 p.2 := by have := continuous_ext k; fun_prop
  have h1 : ∫ p in Ioc 0 U ×ˢ Ioc (-1) v, (p.1 * p.2 - (2 * k + 1)) * prof k p.1 p.2 =
      ∫ u in (0 : ℝ)..U, ∫ y in (-1 : ℝ)..v, (u * y - (2 * k + 1)) * ext k u y := by
    rw [setIntegral_congr_fun (g := fun p : ℝ × ℝ => (p.1 * p.2 - (2 * k + 1)) * ext k p.1 p.2) (measurableSet_Ioc.prod measurableSet_Ioc)
      (fun p hp => by
        dsimp only
        rw [prof_eq_ext k hp.1.1.le ⟨hp.2.1.le, hp.2.2.trans hv.2⟩]), Measure.volume_eq_prod, setIntegral_prod, integral_of_le hU]
    · simp only [integral_of_le hv.1]
    · exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hd : Continuous fun p : ℝ × ℝ => dU k √p.1 √((1 + p.2) / 4) √((1 - p.2) / 4) :=
    (continuous_dU k).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (√p.1, √((1 + p.2) / 4), √((1 - p.2) / 4)))
  have h2 (u : ℝ) (hu : 0 ≤ u) : ∫ y in (-1 : ℝ)..v, (u * y - (2 * k + 1)) * ext k u y =
      4 * (2 / √Real.pi * dU k √u √((1 + v) / 4) √((1 - v) / 4)) := by
    have := integral_eq_sub_of_hasDerivAt_of_le hv.1
      ((hd.comp (by fun_prop : Continuous fun y : ℝ => (u, y))).continuousOn)
      (fun y hy => hasDerivAt_v k √u ⟨hy.1, hy.2.trans_le hv.2⟩) (by
        have h : Continuous fun y => 1 / (4 * (2 / √Real.pi)) * ((u * y - (2 * k + 1)) * ext k u y) :=
          continuous_const.mul (hcont.comp (by fun_prop : Continuous fun y : ℝ => (u, y)))
        refine (h.congr fun y => ?_).intervalIntegrable _ _
        have := Real.pi_pos
        rw [ext, Real.sq_sqrt hu]
        field_simp)
    simp only [Function.comp_def] at this
    rw [show dU k √u √((1 + -1) / 4) √((1 - -1) / 4) = 0 by simp [dU], sub_zero, Real.sq_sqrt hu] at this
    rw [← this, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [ext]
    ring
  have h3 := integral_eq_sub_of_hasDerivAt_of_le hU
    (f := fun u => ext k u v) (f' := fun u => 2 / √Real.pi * dU k √u √((1 + v) / 4) √((1 - v) / 4))
    ((continuous_ext k).comp (by fun_prop : Continuous fun u : ℝ => (u, v))).continuousOn
    (fun u hu => (hasDerivAt_U k _ _ hu.1).const_mul _)
    ((continuous_const.mul (hd.comp (by fun_prop : Continuous fun u : ℝ => (u, v)))).intervalIntegrable _ _)
  rw [h1, intervalIntegral.integral_congr (fun u hu => h2 u (by rw [uIcc_of_le hU] at hu; exact hu.1)),
    intervalIntegral.integral_const_mul, h3, prof_eq_ext k hU hv, ext_zero k hv]
  ring

theorem continuousOn_prof (k : ℕ) : ContinuousOn (fun p : ℝ × ℝ => prof k p.1 p.2) (Ici 0 ×ˢ Icc (-1) 1) :=
  (continuous_ext k).continuousOn.congr fun _ hp => prof_eq_ext k hp.1 hp.2

/-- A continuous solution of the homogeneous equation is zero: compare with `e^(CU)`. -/
theorem eq_zero (k : ℕ) {d : ℝ × ℝ → ℝ} (hd : ContinuousOn d (Ici 0 ×ˢ Icc (-1) 1))
    (h : ∀ U, 0 ≤ U → ∀ v ∈ Icc (-1 : ℝ) 1, d (U, v) = 1 / 4 * ∫ p in Ioc 0 U ×ˢ Ioc (-1) v, (p.1 * p.2 - (2 * k + 1)) * d p)
    {p : ℝ × ℝ} (hp : p ∈ Ici (0 : ℝ) ×ˢ Icc (-1 : ℝ) 1) : d p = 0 := by
  obtain ⟨R, v₀⟩ := p
  have hR : 0 ≤ R := hp.1
  set K : ℝ := R + 2 * k + 1
  have hK : 0 < K := by positivity
  have hsub : Icc 0 R ×ˢ Icc (-1 : ℝ) 1 ⊆ Ici 0 ×ˢ Icc (-1) 1 := prod_mono Icc_subset_Ici_self le_rfl
  obtain ⟨q, hq, hmax⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 R ×ˢ Icc (-1 : ℝ) 1)).exists_isMaxOn
    ⟨(R, v₀), ⟨hR, le_rfl⟩, hp.2⟩ ((hd.mono hsub).abs.mul (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-(K * p.1))).continuousOn)
  set N := |d q| * Real.exp (-(K * q.1))
  have hN : 0 ≤ N := by positivity
  have hb (p : ℝ × ℝ) (hp : p ∈ Icc 0 R ×ˢ Icc (-1 : ℝ) 1) : |d p| ≤ N * Real.exp (K * p.1) := by
    have h1 : |d p| * Real.exp (-(K * p.1)) ≤ N := hmax hp
    calc |d p| = |d p| * Real.exp (-(K * p.1)) * Real.exp (K * p.1) := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := by gcongr
  have hq1 : 0 ≤ q.1 := hq.1.1
  have key : |d q| ≤ N * Real.exp (K * q.1) / 2 := by
    have hi : ∫ p in Ioc 0 q.1 ×ˢ Ioc (-1) q.2, (K * N * Real.exp (K * p.1)) * 1 =
        N * (Real.exp (K * q.1) - 1) * (q.2 + 1) := by
      rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun u : ℝ => K * N * Real.exp (K * u)) (fun _ : ℝ => (1 : ℝ)),
        ← integral_of_le hq1, ← integral_of_le hq.2.1, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hK.ne', integral_exp]
      rw [mul_zero, Real.exp_zero, smul_eq_mul, smul_eq_mul, mul_one]
      field_simp
      ring
    have hle : ‖∫ p in Ioc 0 q.1 ×ˢ Ioc (-1) q.2, (p.1 * p.2 - (2 * k + 1)) * d p‖ ≤
        ∫ p in Ioc 0 q.1 ×ˢ Ioc (-1) q.2, (K * N * Real.exp (K * p.1)) * 1 := by
      refine norm_integral_le_of_norm_le ?_ ((ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2 (.of_forall fun p hp => ?_))
      · exact ((by fun_prop : Continuous fun p : ℝ × ℝ => (K * N * Real.exp (K * p.1)) * 1).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      · have h1 : 0 ≤ p.1 := hp.1.1.le
        have h2 : p.1 ≤ R := hp.1.2.trans hq.1.2
        have h3 : -1 ≤ p.2 := hp.2.1.le
        have h4 : p.2 ≤ 1 := hp.2.2.trans hq.2.2
        have h5 := hb p ⟨⟨h1, h2⟩, h3, h4⟩
        have h6 : |p.1 * p.2 - (2 * k + 1)| ≤ K := by
          have hk : (0 : ℝ) ≤ k := k.cast_nonneg
          rw [abs_le]
          constructor <;> simp only [K] <;> nlinarith
        rw [Real.norm_eq_abs, abs_mul, mul_one, mul_assoc]
        exact mul_le_mul h6 h5 (abs_nonneg _) hK.le
    rw [hi, Real.norm_eq_abs] at hle
    have h1 := h q.1 hq1 q.2 hq.2
    rw [Prod.mk.eta] at h1
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h2 : N * (Real.exp (K * q.1) - 1) * (q.2 + 1) ≤ N * Real.exp (K * q.1) * 2 := by
      have h3 := hq.2.1
      have h4 := hq.2.2
      have h5 : 0 ≤ Real.exp (K * q.1) - 1 := by linarith [Real.one_le_exp (mul_nonneg hK.le hq1)]
      exact mul_le_mul (by gcongr; linarith) (by linarith) (by linarith) (by positivity)
    linarith
  have hN0 : N ≤ N / 2 := by
    calc N ≤ N * Real.exp (K * q.1) / 2 * Real.exp (-(K * q.1)) := by simp only [N] at key ⊢; gcongr
      _ = N / 2 * (Real.exp (K * q.1) * Real.exp (-(K * q.1))) := by ring
      _ = N / 2 := by rw [← Real.exp_add]; simp
  have hN1 : N = 0 := by linarith
  have := hb (R, v₀) ⟨⟨hR, le_rfl⟩, hp.2⟩
  rw [hN1, zero_mul] at this
  exact abs_nonpos_iff.1 this

end HarmonicGap.Equation
