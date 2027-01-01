/-
The lower bound of `form_limit`, part 8: the estimate of the moments at `s = T` for the frequencies outside the list of the right end.
-/
import FreeEnd.LowerRight

namespace FreeEnd.Lower.Trace

open FreeEnd.Lower.Right MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Lower.Calc FreeEnd.Lower.Pot FreeEnd.Lower.Energy Filter Topology

variable {m dn : ℕ} {lam : ℤ} {X c : ℝ} {F : ℝ × ℝ → ℝ}

/-- Near `U = 0` the dual solution is close to its initial value. -/
theorem lipschitz {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ 2 A) :
    ∃ C, 0 ≤ C ∧ ∀ U ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 Real.pi, |A (U, t) - A (0, t)| ≤ C * U := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 Real.pi)
    (hA.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨|C|, abs_nonneg _, fun U hU t ht => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := A) (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 Real.pi) (C := |C|)
    (fun x _ => hA.differentiable (by norm_num) x) (fun x hx => (hC x hx).trans (le_abs_self C)) ((convex_Icc _ _).prod (convex_Icc _ _))
    (x := (0, t)) (y := (U, t)) ⟨⟨le_rfl, zero_le_one⟩, ht⟩ ⟨hU, ht⟩
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs, abs_of_nonneg hU.1]

/-- The moment of `F_t` against the pulled back solution is small. -/
theorem moment (m dn : ℕ) (lam : ℤ) (X : ℝ) {A : ℝ × ℝ → ℝ} (hA : IsRight lam A) (hA1 : ¬Even dn → ∀ U, 0 ≤ U → A (U, Real.pi) = 0) {CA : ℝ}
    (hCA : ∀ U, 0 ≤ U → ∀ t ∈ Icc 0 Real.pi, |A (U, t)| ≤ CA / √(1 + U)) :
    ∃ D, 0 ≤ D ∧ ∀ c F, Good m dn lam X c F → ∀ T, 1 ≤ T → T ≤ len c → |∫ t in (0 : ℝ)..Real.pi, Ft F (T, t) * pull A c (T, t)| ≤
      D * √((len c - T + 2) * (1 / len c + len c * Real.exp (-T) ^ 2)) := by
  set B := 9 * (|1 - 4 * (m : ℝ) ^ 2| + |4 * ((dn : ℝ) / 2) ^ 2 - 1|) with hB
  have hpi := Real.pi_pos
  refine ⟨√((2 * X ^ 2 + 2 * B ^ 2) * (Real.pi * CA ^ 2)), Real.sqrt_nonneg _, fun c F h T hT1 hT => ?_⟩
  have hL := h.len_pos
  have hF := h.two
  have ha := contDiff_pull hA.1 c
  obtain ⟨S₀, hS₀, hS⟩ := core_supp h.core
  set S := max S₀ T + 1 with hSd
  have hTS : T ≤ S := by have := le_max_right S₀ T; linarith
  have hS1 : S₀ < S := by have := le_max_left S₀ T; linarith
  set J : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..Real.pi, Ft F (s, t) * pull A c (s, t) with hJ
  have c1 := mixed_continuous hF
  have c2 := mixed_continuous ha
  have c3 := hF.continuous
  have c4 := ha.continuous
  have c5 := continuous_lop lam c hF
  have hJ' : ∀ s ∈ uIcc T S, HasDerivAt J (∫ t in (0 : ℝ)..Real.pi, 1 / 2 * (lop lam c F (s, t) * pull A c (s, t))) s := fun s hs => by
    rw [uIcc_of_le hTS] at hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have h1 := green hF ha (s := s) (h.core.2.2.2.2.1 s hs0) (by
      by_cases he : Even dn
      · exact .inl (h.core.2.2.2.2.2 he s hs0)
      · exact .inr fun x => hA1 he _ (mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le))
    refine h1.congr_deriv (intervalIntegral.integral_congr fun t ht => ?_)
    rw [uIcc_of_le hpi.le] at ht
    have h2 := mixed_pull hA c s ht
    simp only [lop]
    linear_combination (-(1 / 2) * F (s, t)) * h2
  have hJS : J S = 0 := by
    have h1 : ∀ t ∈ Ioo 0 Real.pi, Ft F (S, t) = 0 := fun t ht => by
      rw [show Ft F (S, t) = deriv (fun t => F (S, t)) t from (hasDerivAt_snd hF S t).deriv.symm]
      have h4 : (fun t => F (S, t)) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
        exact hS (S, x) ⟨hS₀.trans hS1, hx⟩ hS1
      rw [h4.deriv_eq, deriv_const]
    simp only [hJ]
    rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [h1 t ht, zero_mul]
  have cJ : Continuous fun s => ∫ t in (0 : ℝ)..Real.pi, 1 / 2 * (lop lam c F (s, t) * pull A c (s, t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  have hsub : Ioc T S ×ˢ Ioo 0 Real.pi ⊆ strip := prod_mono (fun x hx => (by linarith [hx.1] : (0 : ℝ) < x)) subset_rfl
  have hBm : MeasurableSet (Ioc T S ×ˢ Ioo 0 Real.pi) := measurableSet_Ioc.prod measurableSet_Ioo
  have cpt : ∀ f : ℝ × ℝ → ℝ, Continuous f → IntegrableOn f (Ioc T S ×ˢ Ioo 0 Real.pi) := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have box : ∀ f : ℝ × ℝ → ℝ, Continuous f → ∫ p in Ioc T S ×ˢ Ioo 0 Real.pi, f p = ∫ s in T..S, ∫ t in (0 : ℝ)..Real.pi, f (s, t) := fun f hf => by
    have hi := cpt f hf
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [setIntegral_prod _ hi, intervalIntegral.integral_of_le hTS]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]
  have e1 : J T = -(1 / 2) * ∫ p in Ioc T S ×ˢ Ioo 0 Real.pi, lop lam c F p * pull A c p := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hJ' (cJ.intervalIntegrable _ _)
    simp_rw [intervalIntegral.integral_const_mul] at h1
    rw [hJS, ← box (fun p => lop lam c F p * pull A c p) (by fun_prop)] at h1
    linarith
  have ml : ∀ f : ℝ × ℝ → ℝ, Continuous f → MemLp f 2 (volume.restrict (Ioc T S ×ˢ Ioo 0 Real.pi)) := fun f hf =>
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (cpt _ (hf.pow 2))
  have h2 := cs_mul (ml _ c5) (ml _ c4)
  have b1 : ∫ p in Ioc T S ×ˢ Ioo 0 Real.pi, lop lam c F p ^ 2 ≤ (2 * X ^ 2 + 2 * B ^ 2) * (1 / len c + len c * Real.exp (-T) ^ 2) := by
    have i1 := h.int_g.mono_set hsub
    have i2 := h.int_F.mono_set hsub
    calc _ ≤ ∫ p in Ioc T S ×ˢ Ioo 0 Real.pi, (2 * stripL m (dn / 2) lam c F p ^ 2 + 2 * (B * Real.exp (-T)) ^ 2 * F p ^ 2) := by
          refine setIntegral_mono_on (cpt _ (c5.pow 2)) ((i1.const_mul _).add (i2.const_mul _)) hBm fun p hp => ?_
          have e3 := abs_V0_le m (dn / 2) (p := p) (by linarith [hp.1.1])
          have e4 : |potential m (dn / 2) 0 0 p| ≤ B * Real.exp (-T) :=
            e3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hp.1.1])) (by positivity))
          have e5 : potential m (dn / 2) 0 0 p ^ 2 ≤ (B * Real.exp (-T)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e4 2
          have e6 := stripL_eq_lop m (dn / 2) lam c F p
          have e7 : lop lam c F p = stripL m (dn / 2) lam c F p - potential m (dn / 2) 0 0 p * F p := by linarith
          rw [e7]
          nlinarith [sq_nonneg (stripL m (dn / 2) lam c F p + potential m (dn / 2) 0 0 p * F p), mul_le_mul_of_nonneg_right e5 (sq_nonneg (F p))]
      _ = 2 * (∫ p in Ioc T S ×ˢ Ioo 0 Real.pi, stripL m (dn / 2) lam c F p ^ 2) +
            2 * (B * Real.exp (-T)) ^ 2 * ∫ p in Ioc T S ×ˢ Ioo 0 Real.pi, F p ^ 2 := by
          rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ 2 * (X ^ 2 / len c) + 2 * (B * Real.exp (-T)) ^ 2 * len c := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) (mul_le_mul_of_nonneg_left ?_ (by positivity))
          · exact (setIntegral_mono_set h.int_g (.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE).trans h.img
          · exact (setIntegral_mono_set h.int_F (.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE).trans h.mass
      _ ≤ _ := by
          have k1 : 0 ≤ X ^ 2 * (len c * Real.exp (-T) ^ 2) := by positivity
          have k2 : 0 ≤ B ^ 2 * (1 / len c) := by positivity
          have k3 : X ^ 2 / len c = X ^ 2 * (1 / len c) := by ring
          rw [k3]; nlinarith
  have b2 : ∫ p in Ioc T S ×ˢ Ioo 0 Real.pi, pull A c p ^ 2 ≤ Real.pi * CA ^ 2 * (len c - T + 2) := by
    rw [box (fun p => pull A c p ^ 2) (c4.pow 2)]
    have pos : ∀ s, 0 < 1 + c ^ 2 * Real.cosh s := fun s => by have := Real.cosh_pos s; positivity
    have cd : Continuous fun s => 1 / (1 + c ^ 2 * Real.cosh s) := continuous_const.div (by fun_prop) fun s => (pos s).ne'
    calc _ ≤ ∫ s in T..S, Real.pi * CA ^ 2 * (1 / (1 + c ^ 2 * Real.cosh s)) := by
          refine intervalIntegral.integral_mono_on hTS
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _ : Continuous _).intervalIntegrable _ _)
            ((cd.const_mul _).intervalIntegrable _ _) fun s _ => ?_
          have k1 : ∀ t ∈ Icc 0 Real.pi, pull A c (s, t) ^ 2 ≤ CA ^ 2 * (1 / (1 + c ^ 2 * Real.cosh s)) := fun t ht => by
            have k2 := hCA (c ^ 2 * Real.cosh s) (mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le) t ht
            have k3 := pow_le_pow_left₀ (abs_nonneg _) k2 2
            rw [sq_abs, div_pow, Real.sq_sqrt (pos s).le] at k3
            rw [mul_one_div]; exact k3
          have := intervalIntegral.integral_mono_on (μ := volume) hpi.le ((by fun_prop : Continuous fun t => pull A c (s, t) ^ 2).intervalIntegrable _ _)
            intervalIntegrable_const k1
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
          linarith
      _ ≤ _ := by
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (decay h.pos hT S hTS) (by positivity)
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ?_
  change J T ^ 2 ≤ _
  rw [e1, mul_pow]
  have h3 : (0 : ℝ) ≤ ∫ p in Ioc T S ×ˢ Ioo 0 Real.pi, pull A c p ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h4 := h2.trans (mul_le_mul b1 b2 h3 (by positivity))
  nlinarith [sq_nonneg (∫ p in Ioc T S ×ˢ Ioo 0 Real.pi, lop lam c F p * pull A c p)]

/-- Integration by parts in `t`. -/
theorem _root_.FreeEnd.Lower.Energy.Good.parts (h : Good m dn lam X c F) {R : ℕ} (hRd : R % 2 = dn % 2) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in (0 : ℝ)..Real.pi, Ft F (s, t) * Real.cos (R / 2 * t) = R / 2 * ∫ t in (0 : ℝ)..Real.pi, F (s, t) * Real.sin (R / 2 * t) := by
  have hF := h.two
  have c1 : Continuous fun t => Ft F (s, t) := by have := continuous_Ft hF; fun_prop
  have c3 := hF.continuous
  have d : ∀ t : ℝ, HasDerivAt (fun t => Real.cos (R / 2 * t)) (-(R / 2 * Real.sin (R / 2 * t))) t := fun t => by
    have := ((hasDerivAt_id t).const_mul ((R : ℝ) / 2)).cos
    exact this.congr_deriv (by simp; ring)
  have h3 := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := Real.pi) (u := fun t => F (s, t)) (v := fun t => Real.cos (R / 2 * t))
    (u' := fun t => Ft F (s, t)) (v' := fun t => -(R / 2 * Real.sin (R / 2 * t))) (fun t _ => hasDerivAt_snd hF s t) (fun t _ => d t)
    (c1.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have h4 : F (s, Real.pi) * Real.cos (R / 2 * Real.pi) = 0 := by
    by_cases he : Even dn
    · rw [h.core.2.2.2.2.2 he s hs, zero_mul]
    · obtain ⟨k, hk⟩ : ∃ k, R = 2 * k + 1 := ⟨R / 2, by rw [Nat.even_iff] at he; omega⟩
      have h5 : (R : ℝ) / 2 * Real.pi = (2 * ((k : ℤ) : ℝ) + 1) * Real.pi / 2 := by rw [hk]; push_cast; ring
      rw [h5, Real.cos_eq_zero_iff.2 ⟨k, rfl⟩, mul_zero]
  have i1 : IntervalIntegrable (fun t => Ft F (s, t) * Real.cos (R / 2 * t)) volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => F (s, t) * -(R / 2 * Real.sin (R / 2 * t))) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [h4, h.core.2.2.2.2.1 s hs, zero_mul, sub_zero, intervalIntegral.integral_add i1 i2] at h3
  have h5 : ∫ t in (0 : ℝ)..Real.pi, F (s, t) * -(R / 2 * Real.sin (R / 2 * t)) = -(R / 2) * ∫ t in (0 : ℝ)..Real.pi, F (s, t) * Real.sin (R / 2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [h5] at h3
  linarith

/-- **The right traces.** -/
theorem right_trace (m : ℕ) (hpar : (lam - dn) % 2 = 0) (X : ℝ) {R : ℕ} (hR0 : 0 < R) (hRd : R % 2 = dn % 2) (hR : ¬rightFree lam R) :
    ∃ C, 0 ≤ C ∧ ∀ c F, Good m dn lam X c F → ∀ T, 1 ≤ T → T ≤ len c → |∫ t in (0 : ℝ)..Real.pi, F (T, t) * Real.sin (R / 2 * t)| ≤
      C * (√((len c - T + 2) * (1 / len c + len c * Real.exp (-T) ^ 2)) + Real.exp (T - len c)) := by
  obtain ⟨A, hA, hA1, hA0, CA, hCA⟩ := right_dual hR0 (by omega) hR
  obtain ⟨D, hD0, hD⟩ := moment m dn lam X hA (fun he => hA1 (by rw [Nat.even_iff] at he; rw [Int.odd_iff]; omega)) hCA
  obtain ⟨C₁, hC₁0, hC₁⟩ := lipschitz hA.1
  obtain ⟨Z, hZ0, hZ⟩ := energy m dn lam X
  have hpi := Real.pi_pos
  have hr : (0 : ℝ) < R / 2 := half_pos (by exact_mod_cast hR0)
  refine ⟨2 / R * (D + C₁ * √(Real.pi * Z)), by positivity, fun c F h T hT1 hT => ?_⟩
  have h1 := hD c F h T hT1 hT
  have hF := h.two
  have c1 : Continuous fun t => Ft F (T, t) := by have := continuous_Ft hF; fun_prop
  have c2 : Continuous fun t => pull A c (T, t) := by have := (contDiff_pull hA.1 c).continuous; fun_prop
  have c3 := hF.continuous
  have hU : c ^ 2 * Real.cosh T ≤ Real.exp (T - len c) := by
    rw [← sq_mul_exp h.pos]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.2 (by linarith : -T ≤ T)]
  have hU0 : 0 ≤ c ^ 2 * Real.cosh T := mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le
  have hU1 : c ^ 2 * Real.cosh T ≤ 1 := hU.trans (Real.exp_le_one_iff.2 (by linarith))
  have h2 := h.parts hRd (s := T) (by linarith)
  -- the difference of the solution from its initial value
  have h3 : |∫ t in (0 : ℝ)..Real.pi, Ft F (T, t) * (Real.cos (R / 2 * t) - pull A c (T, t))| ≤ C₁ * √(Real.pi * Z) * Real.exp (T - len c) := by
    have k1 : |∫ t in (0 : ℝ)..Real.pi, Ft F (T, t) * (Real.cos (R / 2 * t) - pull A c (T, t))| ≤
        ∫ t in (0 : ℝ)..Real.pi, C₁ * Real.exp (T - len c) * |Ft F (T, t)| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hpi.le (.of_forall fun t ht => ?_) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      have k2 := hC₁ _ ⟨hU0, hU1⟩ t ⟨ht.1.le, ht.2⟩
      rw [hA0 t ⟨ht.1.le, ht.2⟩, abs_sub_comm] at k2
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (k2.trans (mul_le_mul_of_nonneg_left hU hC₁0)) (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at k1
    have k3 : ∫ t in (0 : ℝ)..Real.pi, |Ft F (T, t)| ≤ √(Real.pi * Z) := by
      refine Real.le_sqrt_of_sq_le ((cs c1.abs hpi.le).trans (mul_le_mul_of_nonneg_left ?_ hpi.le))
      simp only [sq_abs]
      exact hZ c F h T ⟨by linarith, by linarith⟩
    refine k1.trans ((mul_le_mul_of_nonneg_left k3 (by positivity)).trans (le_of_eq (by ring)))
  have h4 : R / 2 * ∫ t in (0 : ℝ)..Real.pi, F (T, t) * Real.sin (R / 2 * t) = (∫ t in (0 : ℝ)..Real.pi, Ft F (T, t) * pull A c (T, t)) +
      ∫ t in (0 : ℝ)..Real.pi, Ft F (T, t) * (Real.cos (R / 2 * t) - pull A c (T, t)) := by
    have i1 : IntervalIntegrable (fun t => Ft F (T, t) * pull A c (T, t)) volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => Ft F (T, t) * (Real.cos (R / 2 * t) - pull A c (T, t))) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [← h2, ← intervalIntegral.integral_add i1 i2]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have h5 : R / 2 * |∫ t in (0 : ℝ)..Real.pi, F (T, t) * Real.sin (R / 2 * t)| ≤
      D * √((len c - T + 2) * (1 / len c + len c * Real.exp (-T) ^ 2)) + C₁ * √(Real.pi * Z) * Real.exp (T - len c) := by
    have k1 := congrArg abs h4
    rw [abs_mul, abs_of_pos hr] at k1
    rw [k1]
    exact (abs_add_le _ _).trans (add_le_add h1 h3)
  have h6 : |∫ t in (0 : ℝ)..Real.pi, F (T, t) * Real.sin (R / 2 * t)| ≤ 2 / R *
      (D * √((len c - T + 2) * (1 / len c + len c * Real.exp (-T) ^ 2)) + C₁ * √(Real.pi * Z) * Real.exp (T - len c)) := by
    have : (0 : ℝ) < R := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ this]; linarith
  refine h6.trans ?_
  rw [mul_assoc (2 / (R : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have n1 : 0 ≤ D * Real.exp (T - len c) := by positivity
  have n2 : 0 ≤ C₁ * √(Real.pi * Z) * √((len c - T + 2) * (1 / len c + len c * Real.exp (-T) ^ 2)) := by positivity
  linarith

end FreeEnd.Lower.Trace
