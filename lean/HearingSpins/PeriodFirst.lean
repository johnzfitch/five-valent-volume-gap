/-
"Hearing the Four Outer Spins" (`phase/inverse.tex`), Proposition 4.1, second part: the first order in `ρ` of a branch of `Δ(E, ρ) = 2 cos πκ`. The moment of
`cosh w` in a product of two solutions at `ρ = 0` comes from the equation of third order for the product, tested with `sinh w`.
-/
import HearingSpins.PeriodFree
import HearingSpins.PeriodDeriv

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.Connection Asymptotics

variable {m n lam ρ : ℝ} {E κ : ℂ}

theorem sin_ne (hκ : ∀ z : ℤ, κ ≠ z) : sin (Real.pi * κ) ≠ 0 := by
  rw [Ne, sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  exact hκ k (mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) (by rw [hk]; ring))

/-- The branch exists. -/
theorem exists_branch (m n lam : ℝ) (hκ : ∀ z : ℤ, κ ≠ z) :
    ∃ E : ℝ → ℂ, Tendsto E (𝓝[>] 0) (𝓝 (κ ^ 2 / 4)) ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), TR m n lam one_pos ρ (E ρ) = 2 * cos (Real.pi * κ) := by
  have hκ0 : κ ≠ 0 := by simpa using hκ 0
  set a : ℂ := 2 * (-sin (Real.pi * κ) * Real.pi) with ha
  have ha0 : a ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero (neg_ne_zero.2 (sin_ne hκ)) (ofReal_ne_zero.2 Real.pi_ne_zero))
  have hd : HasStrictDerivAt (fun z : ℂ => 2 * cos (Real.pi * z)) a κ := by
    have h1 : HasStrictDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) Real.pi κ := by simpa using (hasStrictDerivAt_id κ).const_mul (Real.pi : ℂ)
    exact (h1.ccos).const_mul 2
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  -- the model map is close to its derivative
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (κ, κ), ‖2 * cos (Real.pi * q.1) - 2 * cos (Real.pi * q.2) - a * (q.1 - q.2)‖ ≤ ‖a‖ / 4 * ‖q.1 - q.2‖ := by
    have := hd.isLittleO.def (show 0 < ‖a‖ / 4 by positivity)
    refine this.mono fun q hq => ?_
    simpa [mul_comm] using hq
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set Z := ‖κ‖ + 1
  obtain ⟨C, hC, hT⟩ := TR_bounds m n lam (Z ^ 2 / 4) one_pos
  -- the size of the displacement
  set c := 2 * C / ‖a‖ + 1
  have hc : 0 < c := by positivity
  have key : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ z : ℂ, ‖z - κ‖ ≤ c * ρ ∧ TR m n lam one_pos ρ (z ^ 2 / 4) = 2 * cos (Real.pi * κ) := by
    have l1 : Tendsto (fun ρ : ℝ => c * ρ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ρ : ℝ => c * ρ) (𝓝 0) (𝓝 (c * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun ρ : ℝ => C * Z * ρ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ρ : ℝ => C * Z * ρ) (𝓝 0) (𝓝 (C * Z * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have l3 : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [l1.eventually (gt_mem_nhds (lt_min hr (lt_min (norm_pos_iff.2 hκ0) one_pos))), l2.eventually (gt_mem_nhds (show 0 < ‖a‖ / 4 by positivity)),
      l3.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin] with ρ b1 b2 b3 b4
    have b0 : 0 < ρ := b4
    have hball : ∀ z ∈ Metric.closedBall κ (c * ρ), z ≠ 0 ∧ ‖z‖ ≤ Z ∧ z ∈ Metric.ball κ r := fun z hz => by
      have h3 : ‖z - κ‖ ≤ c * ρ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
      have h4 := b1.trans_le (min_le_right _ _)
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        rw [zero_sub, norm_neg] at h3
        exact absurd (h3.trans_lt (h4.trans_le (min_le_left _ _))) (lt_irrefl _)
      · have h5 := norm_add_le (z - κ) κ
        rw [sub_add_cancel] at h5
        have := h4.trans_le (min_le_right _ _)
        simp only [Z]; linarith
      · rw [Metric.mem_ball, dist_eq_norm]; exact h3.trans_lt (b1.trans_le (min_le_left _ _))
    have hE : ∀ z : ℂ, ‖z‖ ≤ Z → ‖z ^ 2 / 4‖ ≤ Z ^ 2 / 4 := fun z hz => by
      rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by simp]; gcongr
    let F : ℂ → ℂ := fun z => TR m n lam one_pos ρ (z ^ 2 / 4)
    have hF : ApproximatesLinearOn F ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 a ha0) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) (Metric.closedBall κ (c * ρ)) (‖a‖₊ / 2) := by
      intro x hx y hy
      obtain ⟨x1, x2, x3⟩ := hball x hx
      obtain ⟨y1, y2, y3⟩ := hball y hy
      obtain ⟨-, -, t3⟩ := hT ρ (x ^ 2 / 4) (y ^ 2 / 4) b0.le b3.le (hE x x2) (hE y y2)
      rw [trace_free m n lam x1, trace_free m n lam y1] at t3
      have h5 := h2 (x, y) (by rw [← ball_prod_same]; exact ⟨x3, y3⟩)
      have h6 : ‖x ^ 2 / 4 - y ^ 2 / 4‖ ≤ Z * ‖x - y‖ := by
        rw [show x ^ 2 / 4 - y ^ 2 / 4 = (x + y) / 4 * (x - y) by ring, norm_mul]
        gcongr
        rw [norm_div, show ‖(4 : ℂ)‖ = 4 by simp]
        have := norm_add_le x y
        have : 0 ≤ Z := by positivity
        linarith
      have h7 : C * (ρ * ‖x ^ 2 / 4 - y ^ 2 / 4‖) ≤ ‖a‖ / 4 * ‖x - y‖ := by
        calc _ ≤ C * (ρ * (Z * ‖x - y‖)) := by gcongr
          _ = C * Z * ρ * ‖x - y‖ := by ring
          _ ≤ _ := by gcongr
      have e : F x - F y - ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 a ha0) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) (x - y) =
          (TR m n lam one_pos ρ (x ^ 2 / 4) - TR m n lam one_pos ρ (y ^ 2 / 4) - (2 * cos (Real.pi * x) - 2 * cos (Real.pi * y))) +
            (2 * cos (Real.pi * x) - 2 * cos (Real.pi * y) - a * (x - y)) := by
        simp [F]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat]
      linarith
    have hs := hF.surjOn_closedBall_of_nonlinearRightInverse
      (ContinuousLinearMap.NonlinearRightInverse.mk (fun y => a⁻¹ * y) ‖a‖₊⁻¹ (fun y => by simp) fun y => by simp; field_simp) (ε := c * ρ) (by positivity) subset_rfl
    obtain ⟨z, hz, hz'⟩ := hs (a := 2 * cos (Real.pi * κ)) (by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      obtain ⟨t1, -, -⟩ := hT ρ (κ ^ 2 / 4) (κ ^ 2 / 4) b0.le b3.le (hE κ (by simp [Z])) (hE κ (by simp [Z]))
      rw [trace_free m n lam hκ0] at t1
      refine t1.trans (le_of_eq_of_le (b := C * ρ) rfl ?_)
      simp only [NNReal.coe_inv, coe_nnnorm, inv_inv, NNReal.coe_div, NNReal.coe_ofNat]
      have e : (‖a‖ - ‖a‖ / 2) * (c * ρ) = C * ρ + ‖a‖ / 2 * ρ := by simp only [c]; field_simp; ring
      rw [e]; have : 0 ≤ ‖a‖ / 2 * ρ := by positivity
      linarith)
    exact ⟨z, by rwa [Metric.mem_closedBall, dist_eq_norm] at hz, hz'⟩
  let z : ℝ → ℂ := fun ρ => Classical.epsilon fun z : ℂ => ‖z - κ‖ ≤ c * ρ ∧ TR m n lam one_pos ρ (z ^ 2 / 4) = 2 * cos (Real.pi * κ)
  have hz : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ‖z ρ - κ‖ ≤ c * ρ ∧ TR m n lam one_pos ρ (z ρ ^ 2 / 4) = 2 * cos (Real.pi * κ) := key.mono fun ρ hρ => Classical.epsilon_spec hρ
  refine ⟨fun ρ => z ρ ^ 2 / 4, ?_, hz.mono fun ρ h => h.2⟩
  have hl : Tendsto (fun ρ : ℝ => c * ρ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ρ : ℝ => c * ρ) (𝓝 0) (𝓝 (c * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto z (𝓝[>] 0) (𝓝 κ) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hz.mono fun ρ h => h.1) hl)
  exact (h3.pow 2).div_const 4

/-! ### The moment of `cosh w` -/

/-- For a product of two solutions at `ρ = 0` with inverse multipliers: `(κ² - 1) ⟨cosh w · f g⟩ = (n² - m²) ⟨f g⟩`. -/
theorem moment {f g : ℂ → ℂ} {μ μ' : ℂ} (hμμ : μ * μ' = 1) (hf : Sol (qL m n lam 0 (κ ^ 2 / 4)) f) (hg : Sol (qL m n lam 0 (κ ^ 2 / 4)) g) (mf : HasMultiplier μ f)
    (mg : HasMultiplier μ' g) :
    (κ ^ 2 - 1) * avg (fun w => f w * (cosh w * g w)) 2 = (n ^ 2 - m ^ 2) * avg (fun w => f w * g w) 2 := by
  -- the primitive `h p'' - h' p' + h'' p - 4 Q h p` for `p = f g`, `h = sinh`
  set Q := qL m n lam 0 (κ ^ 2 / 4) with hQ
  let Φ : ℂ → ℂ := fun w => sinh w * (2 * Q w * (f w * g w) + 2 * (deriv f w * deriv g w)) - cosh w * (deriv f w * g w + f w * deriv g w) + sinh w * (f w * g w) -
    4 * Q w * sinh w * (f w * g w)
  have hne : ∀ w ∈ RH, cosh w - 1 ≠ 0 ∧ cosh w + 1 ≠ 0 := fun w hw => cosh_ne hw
  have hder : ∀ w ∈ RH, HasDerivAt Φ (-((κ ^ 2 - 1) * (f w * (cosh w * g w)) + (m ^ 2 - n ^ 2) * (f w * g w))) w := fun w hw => by
    obtain ⟨n1, n2⟩ := hne w hw
    have df := hd1 hf.1 hw
    have dg := hd1 hg.1 hw
    have d2f := hd2 hf.1 hw
    have d2g := hd2 hg.1 hw
    rw [hf.2 w hw] at d2f
    rw [hg.2 w hw] at d2g
    have ds := hasDerivAt_sinh w
    have dc := hasDerivAt_cosh w
    have dQ : HasDerivAt Q (((1 - 4 * m ^ 2) * sinh w / (cosh w - 1) ^ 2 + (4 * n ^ 2 - 1) * sinh w / (cosh w + 1) ^ 2) / 8) w := by
      have e : Q = fun w => (-((1 - 4 * m ^ 2 : ℂ) * (cosh w - 1)⁻¹) - (4 * n ^ 2 - 1 : ℂ) * (cosh w + 1)⁻¹) / 8 + κ ^ 2 / 4 := by
        funext w; simp only [hQ, qL, coeff]; push_cast; ring
      rw [e]
      have h1 := ((((dc.sub_const 1).fun_inv n1).const_mul (1 - 4 * m ^ 2 : ℂ)).fun_neg.fun_sub (((dc.add_const 1).fun_inv n2).const_mul (4 * n ^ 2 - 1 : ℂ))).div_const 8 |>.add_const (κ ^ 2 / 4)
      refine h1.congr_deriv ?_
      field_simp; ring
    have h1 := (((ds.fun_mul (((dQ.const_mul 2).fun_mul (df.fun_mul dg)).fun_add ((d2f.fun_mul d2g).const_mul 2))).fun_sub (dc.fun_mul ((d2f.fun_mul dg).fun_add (df.fun_mul d2g)))).fun_add
      (ds.fun_mul (df.fun_mul dg))).fun_sub (((dQ.const_mul 4).fun_mul ds).fun_mul (df.fun_mul dg))
    have hs2 : sinh w ^ 2 = cosh w ^ 2 - 1 := by linear_combination -(cosh_sq w)
    have eQ : Q w = (-(1 - 4 * m ^ 2 : ℂ) / (cosh w - 1) - (4 * n ^ 2 - 1 : ℂ) / (cosh w + 1)) / 8 + κ ^ 2 / 4 := by simp only [hQ, qL, coeff]; push_cast; ring
    set dq : ℂ := ((1 - 4 * m ^ 2) * sinh w / (cosh w - 1) ^ 2 + (4 * n ^ 2 - 1) * sinh w / (cosh w + 1) ^ 2) / 8 with hdq
    have e1 : dq * sinh w = ((1 - 4 * m ^ 2) * (cosh w + 1) / (cosh w - 1) + (4 * n ^ 2 - 1) * (cosh w - 1) / (cosh w + 1)) / 8 := by
      have e2 : dq * sinh w = ((1 - 4 * m ^ 2) * sinh w ^ 2 / (cosh w - 1) ^ 2 + (4 * n ^ 2 - 1) * sinh w ^ 2 / (cosh w + 1) ^ 2) / 8 := by rw [hdq]; ring
      rw [e2, hs2, show cosh w ^ 2 - 1 = (cosh w - 1) * (cosh w + 1) by ring]
      field_simp
    have e3 : cosh w - 2 * (dq * sinh w) - 4 * Q w * cosh w = -((κ ^ 2 - 1) * cosh w + (m ^ 2 - n ^ 2)) := by
      rw [e1, eQ]; field_simp; ring
    refine h1.congr_deriv ?_
    linear_combination (f w * g w) * e3
  have hper : ∀ w ∈ RH, Φ (w + 2 * Real.pi * I) = Φ w := fun w hw => by
    have p1 : cosh (w + 2 * Real.pi * I) = cosh w := by
      rw [show (2 * Real.pi * I : ℂ) = (2 * Real.pi : ℝ) * I by push_cast; ring, cosh_add, cosh_mul_I, sinh_mul_I]; simp
    have p2 : sinh (w + 2 * Real.pi * I) = sinh w := by
      rw [show (2 * Real.pi * I : ℂ) = (2 * Real.pi : ℝ) * I by push_cast; ring, sinh_add, cosh_mul_I, sinh_mul_I]; simp
    have p3 : Q (w + 2 * Real.pi * I) = Q w := qL_per m n lam 0 _ w
    have p4 : deriv f (w + 2 * Real.pi * I) = μ * deriv f w := mult_deriv mf hw
    have p5 : deriv g (w + 2 * Real.pi * I) = μ' * deriv g w := mult_deriv mg hw
    simp only [Φ]
    rw [p1, p2, p3, p4, p5, mf w hw, mg w hw]
    linear_combination (sinh w * (2 * Q w * (f w * g w) + 2 * (deriv f w * deriv g w)) - cosh w * (deriv f w * g w + f w * deriv g w) + sinh w * (f w * g w) -
      4 * Q w * sinh w * (f w * g w)) * hμμ
  have cA : ContinuousOn (fun w => f w * (cosh w * g w)) RH := hf.1.continuousOn.mul ((by fun_prop : Continuous fun w : ℂ => cosh w).continuousOn.mul hg.1.continuousOn)
  have cB : ContinuousOn (fun w => f w * g w) RH := hf.1.continuousOn.mul hg.1.continuousOn
  have h0 := avg_zero (X₀ := 0) (s := 2) two_pos (((cA.const_smul (κ ^ 2 - 1)).add (cB.const_smul ((m : ℂ) ^ 2 - n ^ 2))).neg) (fun w hw => hder w hw) hper
  have iA : IntervalIntegrable (fun t : ℝ => (κ ^ 2 - 1) * (f (((2 : ℝ) : ℂ) + t * I) * (cosh (((2 : ℝ) : ℂ) + t * I) * g (((2 : ℝ) : ℂ) + t * I)))) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((cA.comp_continuous (by fun_prop) line_mem).const_mul _).intervalIntegrable _ _
  have iB : IntervalIntegrable (fun t : ℝ => ((m : ℂ) ^ 2 - n ^ 2) * (f (((2 : ℝ) : ℂ) + t * I) * g (((2 : ℝ) : ℂ) + t * I))) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((cB.comp_continuous (by fun_prop) line_mem).const_mul _).intervalIntegrable _ _
  have h1 : (κ ^ 2 - 1) * avg (fun w => f w * (cosh w * g w)) 2 + ((m : ℂ) ^ 2 - n ^ 2) * avg (fun w => f w * g w) 2 = 0 := by
    unfold avg at h0 ⊢
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add iA iB, ← neg_eq_zero, ← intervalIntegral.integral_neg]
    exact h0
  linear_combination h1

end HearingSpins.Period
