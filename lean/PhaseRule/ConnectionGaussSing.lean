/-
Tools for `connection`: the singular coefficient of the unperturbed solution on the left at the corner `w = 0`.
-/
import PhaseRule.ConnectionGaussExt

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- `T(z) = 2^{-z} Γ(1 + z) / (Γ(A) Γ(B))`. -/
noncomputable def Tz (m : ℕ) (n : ℝ) (z : ℂ) : ℂ :=
  exp (-(z * Real.log 2)) * (Gamma (1 + z) / (Gamma ((1 + z + m + n) / 2) * Gamma ((1 + z + m - n) / 2)))

/-- The constant in front of `T(z)`. -/
noncomputable def cL (m : ℕ) : ℂ := exp (-((m + 1 / 2) * Real.log 2)) * (if m = 0 then 2 else 4 ^ m * Gamma m)

theorem cL_ne_zero (m : ℕ) : cL m ≠ 0 := by
  unfold cL
  refine mul_ne_zero (exp_ne_zero _) ?_
  split_ifs with h
  · norm_num
  · refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Gamma_ne_zero_of_re_pos ?_)
    rw [natCast_re]; exact_mod_cast Nat.pos_of_ne_zero h

/-- The variable `u` on the real axis. -/
noncomputable def ur (x : ℝ) : ℝ := 4 * Real.exp (-x) / (1 + Real.exp (-x)) ^ 2

theorem uu_real (x : ℝ) : uu x = (ur x : ℂ) := by unfold uu ur; push_cast; rfl

theorem one_sub_ur (x : ℝ) : 1 - ur x = ((1 - Real.exp (-x)) / (1 + Real.exp (-x))) ^ 2 := by
  have := Real.exp_pos (-x)
  unfold ur; field_simp; ring

theorem exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)

theorem ur_mem {x : ℝ} (hx : 0 < x) : 0 < ur x ∧ ur x < 1 := by
  have h1 := Real.exp_pos (-x)
  have h2 := exp_neg_lt_one hx
  refine ⟨by unfold ur; positivity, ?_⟩
  have h3 : 0 < 1 - ur x := by
    rw [one_sub_ur]
    exact pow_pos (div_pos (by linarith) (by linarith)) 2
  linarith

theorem norm_uu_real {x : ℝ} (hx : 0 < x) : ‖uu x‖ < 1 := by
  rw [uu_real, Complex.norm_of_nonneg (ur_mem hx).1.le]; exact (ur_mem hx).2

theorem analytic_real {f : ℂ → ℂ} {x : ℝ} (h : AnalyticAt ℂ f x) : AnalyticAt ℝ (fun x : ℝ => f x) x :=
  AnalyticAt.comp (g := f) (f := ofRealCLM) (x := x) (h.restrictScalars (𝕜 := ℝ)) (ofRealCLM.analyticAt x)

/-- The formula holds on the whole positive axis. -/
theorem fl_real (m : ℕ) (n lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) {x : ℝ} (hx : 0 < x) : fl m n lam z x = gs m n z x := by
  obtain ⟨h1, h2⟩ := fl_spec m n lam hz
  have hcu : ContinuousOn uu RH := fun w hw => (hasDerivAt_uu hw).continuousAt.continuousWithinAt
  have hO : IsOpen (RH ∩ uu ⁻¹' Metric.ball 0 1) := hcu.isOpen_inter_preimage isOpen_RH Metric.isOpen_ball
  have a1 : AnalyticOnNhd ℝ (fun x : ℝ => fl m n lam z x) (Ioi 0) := fun x hx => analytic_real (h1.1.analyticAt (isOpen_RH.mem_nhds (real_mem hx)))
  have a2 : AnalyticOnNhd ℝ (fun x : ℝ => gs m n z x) (Ioi 0) := fun x hx => by
    refine analytic_real (DifferentiableOn.analyticAt (s := RH ∩ uu ⁻¹' Metric.ball 0 1) (fun w hw => ?_) (hO.mem_nhds ⟨real_mem hx, ?_⟩))
    · exact (hasDerivAt_gs m n z hw.1 (by simpa using hw.2)).differentiableAt.differentiableWithinAt
    · simpa using norm_uu_real hx
  refine a1.eqOn_of_preconnected_of_eventuallyEq a2 isPreconnected_Ioi (show (3 : ℝ) ∈ Ioi 0 by norm_num) ?_ hx
  filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < 3 by norm_num)] with y hy
  exact h2 (show 2 < (y : ℂ).re by rwa [ofReal_re])

theorem tendsto_q : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous fun x : ℝ => Real.exp (-x) := by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem tendsto_slope : Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) (𝓝[>] 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  refine h2.congr fun x => ?_
  simp [div_eq_inv_mul]

theorem tendsto_ur : Tendsto ur (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (tendsto_q.const_mul 4).div ((tendsto_q.const_add 1).pow 2) (by norm_num)
    norm_num at h
    exact h
  · filter_upwards [self_mem_nhdsWithin] with x hx using (ur_mem hx).2

/-- The smooth factor. -/
theorem tendsto_smooth (m : ℕ) (z : ℂ) : Tendsto (fun x : ℝ => exp (-(z / 2) * x) * (1 + exp (-(x : ℂ))) ^ (-z - m - 1 / 2 : ℂ)) (𝓝[>] 0)
    (𝓝 (exp (-(z * Real.log 2)) * exp (-((m + 1 / 2) * Real.log 2)))) := by
  have h2 : (1 : ℂ) + exp (-((0 : ℝ) : ℂ)) = 2 := by norm_num
  have h : ContinuousAt (fun x : ℝ => exp (-(z / 2) * x) * (1 + exp (-(x : ℂ))) ^ (-z - m - 1 / 2 : ℂ)) 0 := by
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.cpow (by fun_prop) continuousAt_const ?_)
    rw [h2]; exact ofNat_mem_slitPlane 2
  have h3 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine h3.trans_eq ?_
  rw [h2, cpow_def_of_ne_zero two_ne_zero]
  have h4 : log 2 = (Real.log 2 : ℝ) := by rw [ofReal_log (by norm_num)]; norm_num
  rw [h4]
  simp only [ofReal_zero, mul_zero, exp_zero, one_mul]
  rw [← exp_add]; congr 1; ring

/-- The singular coefficient. -/
theorem fl_sing (m : ℕ) (n lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) : SingularAt m (fl m n lam z) (cL m * Tz m n z) := by
  have hC : ∀ n : ℕ, 1 + z ≠ -n := fun n h => ne_neg hz n (by rw [h]; ring)
  have hsm := tendsto_smooth m z
  have hq2 : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) (𝓝[>] 0) (𝓝 2) := by have := tendsto_q.const_add 1; norm_num at this; exact this
  have hcp : ∀ x : ℝ, 0 < x → (1 - exp (-(x : ℂ))) ^ (m + 1 / 2 : ℂ) = (((1 - Real.exp (-x)) ^ ((m : ℝ) + 1 / 2) : ℝ) : ℂ) := fun x hx => by
    rw [ofReal_cpow (by linarith [exp_neg_lt_one hx])]; push_cast; rfl
  unfold SingularAt
  by_cases hm : m = 0
  · subst hm
    have hg := (gauss_log (A := (1 + z + (0 : ℕ) + n) / 2) (B := (1 + z + (0 : ℕ) - n) / 2) (C := 1 + z) (by push_cast; ring) hC).comp tendsto_ur
    have hl : Tendsto (fun x : ℝ => Real.log (1 - ur x) / Real.log x) (𝓝[>] 0) (𝓝 2) := by
      have h1 : Tendsto (fun x : ℝ => Real.log ((1 - Real.exp (-x)) / x / (1 + Real.exp (-x)))) (𝓝[>] 0) (𝓝 (Real.log (1 / 2))) :=
        (tendsto_slope.div hq2 two_ne_zero).log (by norm_num)
      have h2 := (h1.div_atBot Real.tendsto_log_nhdsGT_zero).const_add 1 |>.const_mul 2
      norm_num at h2
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have h3 := exp_neg_lt_one hx.1
      have h4 := Real.exp_pos (-x)
      have h5 : Real.log x ≠ 0 := (Real.log_neg hx.1 hx.2).ne
      have h6 : (1 - Real.exp (-x)) / (1 + Real.exp (-x)) = x * ((1 - Real.exp (-x)) / x / (1 + Real.exp (-x))) := by
        have := hx.1.ne'
        field_simp
      have h7 : 0 < (1 - Real.exp (-x)) / x / (1 + Real.exp (-x)) := div_pos (div_pos (by linarith) hx.1) (by linarith)
      rw [one_sub_ur, h6, Real.log_pow, Real.log_mul hx.1.ne' h7.ne']
      push_cast; field_simp
    have hr : Tendsto (fun x : ℝ => ((1 - Real.exp (-x)) / x) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_slope.rpow_const (p := 1 / 2) (Or.inl one_ne_zero)
    have key := (hsm.mul ((continuous_ofReal.tendsto _).comp (hr.mul hl))).mul hg
    refine (key.congr' ?_).trans_eq ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hx0 := hx.1
      have h3 := exp_neg_lt_one hx0
      have h5 : Real.log x ≠ 0 := (Real.log_neg hx0 hx.2).ne
      obtain ⟨u0, u1⟩ := ur_mem hx0
      have h6 : Real.log (1 - ur x) ≠ 0 := (Real.log_neg (by linarith) (by linarith)).ne
      have h7 : x ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
      rw [fl_real 0 n lam hz hx0, gs, pf, hcp x hx0, uu_real]
      simp only [Function.comp, if_true]
      change _ * (psum (gco 0 n z) (ur x) / _) = _
      rw [Real.div_rpow (by linarith) hx0.le]
      simp only [Nat.cast_zero, sub_zero, zero_add]
      generalize psum (gco 0 n z) (ur x) = Y
      generalize exp (-(z / 2) * x) * (1 + exp (-(x : ℂ))) ^ _ = P
      have c5 : ((Real.log x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h5
      have c6 : ((Real.log (1 - ur x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h6
      have c7 : ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h7
      simp only [ofReal_mul, ofReal_div, ofReal_neg]
      field_simp
    · simp only [cL, Tz, if_true]
      push_cast; ring
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
    have hg := (gauss_singular (A := (1 + z + m + n) / 2) (B := (1 + z + m - n) / 2) (C := 1 + z) hm1 (by ring) hC).comp tendsto_ur
    have hr : Tendsto (fun x : ℝ => (1 + Real.exp (-x)) ^ (2 * m) * ((1 - Real.exp (-x)) / x) ^ (1 / 2 - (m : ℝ))) (𝓝[>] 0) (𝓝 (2 ^ (2 * m) * 1)) := by
      refine (hq2.pow _).mul ?_
      simpa using tendsto_slope.rpow_const (p := 1 / 2 - (m : ℝ)) (Or.inl one_ne_zero)
    have key := (hsm.mul ((continuous_ofReal.tendsto _).comp hr)).mul hg
    refine (key.congr' ?_).trans_eq ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hx0 := hx.1
      have h3 := exp_neg_lt_one hx0
      have h4 : 0 < 1 - Real.exp (-x) := by linarith
      have h4' : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
      rw [fl_real m n lam hz hx0, gs, pf, hcp x hx0, uu_real]
      simp only [Function.comp, if_neg hm, one_mul]
      change _ * (_ * psum (gco m n z) (ur x)) = _
      have e : (1 + Real.exp (-x)) ^ (2 * m) * ((1 - Real.exp (-x)) / x) ^ (1 / 2 - (m : ℝ)) * (1 - ur x) ^ m =
          (1 - Real.exp (-x)) ^ ((m : ℝ) + 1 / 2) / x ^ (1 / 2 - (m : ℝ)) := by
        rw [one_sub_ur, Real.div_rpow h4.le hx0.le, ← pow_mul, div_pow]
        have e1 : (1 - Real.exp (-x)) ^ ((m : ℝ) + 1 / 2) = (1 - Real.exp (-x)) ^ (1 / 2 - (m : ℝ)) * (1 - Real.exp (-x)) ^ (2 * m) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add h4]; congr 1; push_cast; ring
        rw [e1]
        have := (Real.rpow_pos_of_pos hx0 (1 / 2 - (m : ℝ))).ne'
        field_simp
      have e' := congrArg (fun r : ℝ => (r : ℂ)) e
      simp only [ofReal_mul, ofReal_div] at e'
      generalize psum (gco m n z) (ur x) = Y
      generalize exp (-(z / 2) * x) * (1 + exp (-(x : ℂ))) ^ _ = P
      rw [ofReal_mul, mul_div_right_comm, mul_div_assoc, ← e', ofReal_pow (1 - ur x)]
      ring
    · simp only [cL, Tz, if_neg hm]
      push_cast
      rw [pow_mul]; norm_num; ring

/-- The unperturbed family on the left. -/
theorem left_family (m : ℕ) (n lam : ℝ) : LeftModel m n lam (fl m n lam) fun z => cL m * Tz m n z :=
  ⟨fun _ hz => ⟨(fl_spec m n lam hz).1, fl_mult m n lam hz, fun _ hs => fl_mean m n lam hz hs, fl_sing m n lam hz⟩, fl_dat m n lam⟩

end PhaseRule.Connection
