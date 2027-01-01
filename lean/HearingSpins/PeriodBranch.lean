/-
"Hearing the Four Outer Spins" (`phase/inverse.tex`), Proposition 4.1, second part: `E = κ² / 4 + t τ / (κ² - 1) + O(t²)`, `t = ρ / 4`, on each branch of
`Δ(E, ρ) = 2 cos πκ` that starts at `κ² / 4`.
-/
import HearingSpins.PeriodOrder

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.Connection Asymptotics

variable {m n lam : ℝ} {E κ : ℂ}

/-- For solutions with inverse multipliers of two equations, the average of the difference of the coefficients vanishes. -/
theorem coeff_mean {q q' f g : ℂ → ℂ} {μ μ' : ℂ} (hμμ : μ * μ' = 1) (hq : ContinuousOn q RH) (hq' : ContinuousOn q' RH) (hf : Sol q f) (hg : Sol q' g)
    (mf : HasMultiplier μ f) (mg : HasMultiplier μ' g) : avg (fun w => (q w - q' w) * (f w * g w)) 2 = 0 := by
  refine avg_zero (X₀ := 0) (s := 2) (Φ := fun w => deriv f w * g w - f w * deriv g w) two_pos ((hq.sub hq').mul (hf.1.continuousOn.mul hg.1.continuousOn)) (fun w hw => ?_) fun w hw => ?_
  · have := ((hd2 hf.1 hw).mul (hd1 hg.1 hw)).sub ((hd1 hf.1 hw).mul (hd2 hg.1 hw))
    refine this.congr_deriv ?_
    rw [hf.2 w hw, hg.2 w hw]; ring
  · have p4 : deriv f (w + 2 * Real.pi * I) = μ * deriv f w := mult_deriv mf hw
    have p5 : deriv g (w + 2 * Real.pi * I) = μ' * deriv g w := mult_deriv mg hw
    rw [p4, p5, mf w hw, mg w hw]
    linear_combination (deriv f w * g w - f w * deriv g w) * hμμ

theorem avg_add {F G : ℂ → ℂ} (hF : ContinuousOn F RH) (hG : ContinuousOn G RH) : avg (fun w => F w + G w) 2 = avg F 2 + avg G 2 := by
  have h : ∀ {F : ℂ → ℂ}, ContinuousOn F RH → IntervalIntegrable (fun t : ℝ => F (((2 : ℝ) : ℂ) + t * I)) MeasureTheory.volume 0 (2 * Real.pi) := fun {F} hF =>
    (hF.comp_continuous (f := fun t : ℝ => ((2 : ℝ) : ℂ) + t * I) (by fun_prop) line_mem).intervalIntegrable _ _
  exact intervalIntegral.integral_add (h hF) (h hG)

theorem avg_mul (a : ℂ) (F : ℂ → ℂ) : avg (fun w => a * F w) 2 = a * avg F 2 := intervalIntegral.integral_const_mul _ _

/-- **The first order of a branch.** -/
theorem first_order (m n lam : ℝ) (hκ : ∀ z : ℤ, κ ≠ z) {E : ℝ → ℂ} (hE : Tendsto E (𝓝[>] 0) (𝓝 (κ ^ 2 / 4)))
    (htr : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), TR m n lam one_pos ρ (E ρ) = 2 * cos (Real.pi * κ)) :
    (fun ρ => E ρ - κ ^ 2 / 4 - ρ / 4 * ((lam / 2 * (m + n) * (m - n) : ℝ) / (κ ^ 2 - 1))) =O[𝓝[>] 0] fun ρ => ρ ^ 2 := by
  have hκ0 : κ ≠ 0 := by simpa using hκ 0
  have hκ1 : κ ^ 2 - 1 ≠ 0 := by
    have h1 : κ - 1 ≠ 0 := sub_ne_zero.2 (by simpa using hκ 1)
    have h2 : κ + 1 ≠ 0 := fun h => hκ (-1) (by push_cast; linear_combination h)
    rw [show κ ^ 2 - 1 = (κ - 1) * (κ + 1) by ring]; exact mul_ne_zero h1 h2
  set E₀ := κ ^ 2 / 4 with hE₀
  set μ := exp (Real.pi * I * κ) with hμ
  set μ' := exp (-(Real.pi * I * κ)) with hμ'
  have hμμ : μ * μ' = 1 := by rw [hμ, hμ', ← exp_add, add_neg_cancel, exp_zero]
  have hμ0 : μ' ≠ 0 := exp_ne_zero _
  have hcos : 2 * cos (Real.pi * κ) = μ + μ' := by
    rw [two_cos, show (Real.pi * κ * I : ℂ) = Real.pi * I * κ by ring, show (-(Real.pi * κ) * I : ℂ) = -(Real.pi * I * κ) by ring]
  have hne : μ ≠ μ' := fun h => sin_ne hκ (by
    have h1 : exp (Real.pi * κ * I) - exp (-(Real.pi * κ) * I) = 0 := by
      rw [show (Real.pi * κ * I : ℂ) = Real.pi * I * κ by ring, show (-(Real.pi * κ) * I : ℂ) = -(Real.pi * I * κ) by ring]; exact sub_eq_zero.2 h
    have h2 : 2 * I * sin (Real.pi * κ) = 0 := by rw [Complex.sin]; linear_combination h1 + (exp (-(Real.pi * κ) * I) - exp (Real.pi * κ * I)) * I_sq
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
  have ht0 : TR m n lam one_pos 0 E₀ = μ + μ' := by rw [hE₀, trace_free m n lam hκ0, hcos]
  obtain ⟨e, he⟩ := exists_dir hne ht0
  obtain ⟨g, hg, mg, hg0⟩ := exists_multiplier (m := m) (n := n) (lam := lam) (ρ := 0) (E := E₀) one_pos hμ0 (by rw [ht0, eq_inv_of_mul_eq_one_left hμμ]; ring)
  let y : (ℝ × ℂ) → ℂ → ℂ := fun p => eig m n lam e (p, μ')
  have hy0 : Sol (qL m n lam 0 E₀) (y (0, E₀)) := eig_sol e ((0, E₀), μ')
  have my0 : HasMultiplier μ (y (0, E₀)) := eig_mult hμμ ht0
  -- the average of the product at `ρ = 0` does not vanish
  set A₀ := avg (fun w => y (0, E₀) w * g w) 2 with hA₀
  have hA : A₀ ≠ 0 := by
    have hq := qL_diff m n lam 0 E₀
    have d2 := real_mem two_pos
    have hd : HasDerivAt (fun z : ℂ => z ^ 2 / 4) (κ / 2) κ := ((hasDerivAt_pow 2 κ).div_const 4).congr_deriv (by norm_num; ring)
    have hev : ∀ᶠ z in 𝓝 κ, TR m n lam one_pos 0 (z ^ 2 / 4) = 2 * cos (Real.pi * z) := (eventually_ne_nhds hκ0).mono fun z hz => trace_free m n lam hz one_pos
    have h1 := energy_deriv_of hd hev e hg mg
    have hw := wronskian_ne_zero hq hy0 hg my0 mg hne d2 (data_ne hq hy0 (real_mem one_pos) d2 (by
      obtain ⟨d3, d4⟩ := eig_data (m := m) (n := n) (lam := lam) e ((0, E₀), μ')
      simp only [y]; rw [d3, d4]; exact he)) (data_ne hq hg (real_mem one_pos) d2 hg0)
    intro h0
    have h2 : κ / 2 * A₀ = Real.pi * (deriv (y (0, E₀)) ((2 : ℝ) : ℂ) * g ((2 : ℝ) : ℂ) - y (0, E₀) ((2 : ℝ) : ℂ) * deriv g ((2 : ℝ) : ℂ)) := h1
    rw [h0, mul_zero] at h2
    have h3 := (mul_eq_zero.1 h2.symm).resolve_left (ofReal_ne_zero.2 Real.pi_ne_zero)
    exact hw (by linear_combination -h3)
  have hmom := moment (m := m) (n := n) (lam := lam) hμμ hy0 hg my0 mg
  set A₁ := avg (fun w => y (0, E₀) w * (cosh w * g w)) 2 with hA₁
  set A₂ := avg (fun w => y (0, E₀) w * (cosh w ^ 2 * g w)) 2 with hA₂
  -- bounds on the box
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := box_props
  obtain ⟨C₁, hC₁, k1⟩ := coeff_lip b1 m n lam E₀
  obtain ⟨C₂, hC₂, k2⟩ := eig_lip m n lam e E₀ μ'
  obtain ⟨B, hB⟩ := b1.exists_bound_of_continuousOn (hg.1.continuousOn.mono b3)
  set C := C₁ * C₂ * |B| * (2 * Real.pi) + ‖A₂‖ with hC
  have hC0 : 0 ≤ C := by positivity
  set c : ℂ := lam / 8 * A₁ with hc
  have hp : Tendsto (fun ρ : ℝ => (ρ, E ρ)) (𝓝[>] 0) (𝓝 (0, E₀)) := (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hE
  have hN : Tendsto (fun ρ : ℝ => dist0 E₀ (ρ, E ρ)) (𝓝[>] 0) (𝓝 0) := (dist0_tendsto E₀).comp hp
  -- the first order with a quadratic error
  have key : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ‖(E ρ - E₀) * A₀ + ρ * c‖ ≤ C * dist0 E₀ (ρ, E ρ) ^ 2 := by
    filter_upwards [htr, hp.eventually k2, hN.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin] with ρ a1 a2 a3 a4
    have hρ : 0 < ρ := a4
    have hNρ := dist0_nonneg E₀ (ρ, E ρ)
    set N := dist0 E₀ (ρ, E ρ) with hNdef
    have hρN : |ρ| ≤ N := by rw [hNdef]; unfold dist0; linarith [norm_nonneg (E ρ - E₀)]
    have hy : Sol (qL m n lam ρ (E ρ)) (y (ρ, E ρ)) := eig_sol e ((ρ, E ρ), μ')
    have my : HasMultiplier μ (y (ρ, E ρ)) := eig_mult hμμ (by rw [a1, hcos])
    have cq := (qL_diff m n lam ρ (E ρ)).continuousOn
    have cq0 := (qL_diff m n lam 0 E₀).continuousOn
    have h1 := coeff_mean hμμ cq cq0 hy hg my mg
    have cc : ContinuousOn (fun w : ℂ => cosh w) RH := (by fun_prop : Continuous fun w : ℂ => cosh w).continuousOn
    have cy := hy.1.continuousOn
    have cy0 := hy0.1.continuousOn
    have cg := hg.1.continuousOn
    -- split off the change of the solution
    have h2 : avg (fun w => (qL m n lam ρ (E ρ) w - qL m n lam 0 E₀ w) * (y (0, E₀) w * g w)) 2 =
        -avg (fun w => (qL m n lam ρ (E ρ) w - qL m n lam 0 E₀ w) * ((y (ρ, E ρ) w - y (0, E₀) w) * g w)) 2 := by
      have k := avg_add (F := fun w => (qL m n lam ρ (E ρ) w - qL m n lam 0 E₀ w) * (y (0, E₀) w * g w))
        (G := fun w => (qL m n lam ρ (E ρ) w - qL m n lam 0 E₀ w) * ((y (ρ, E ρ) w - y (0, E₀) w) * g w)) ((cq.sub cq0).mul (cy0.mul cg)) ((cq.sub cq0).mul ((cy.sub cy0).mul cg))
      rw [eq_neg_iff_add_eq_zero, ← h1, ← k]
      congr 1; funext w; ring
    have h3 : avg (fun w => (qL m n lam ρ (E ρ) w - qL m n lam 0 E₀ w) * (y (0, E₀) w * g w)) 2 = (E ρ - E₀) * A₀ + ρ * c + ρ ^ 2 / 16 * A₂ := by
      have k3 := avg_add (F := fun w => (E ρ - E₀) * (y (0, E₀) w * g w)) (G := fun w => (ρ : ℂ) * (lam / 8) * (y (0, E₀) w * (cosh w * g w)))
        (continuousOn_const.mul (cy0.mul cg)) (continuousOn_const.mul (cy0.mul (cc.mul cg)))
      have k4 := avg_add (F := fun w => (E ρ - E₀) * (y (0, E₀) w * g w) + (ρ : ℂ) * (lam / 8) * (y (0, E₀) w * (cosh w * g w)))
        (G := fun w => (ρ : ℂ) ^ 2 / 16 * (y (0, E₀) w * (cosh w ^ 2 * g w)))
        ((continuousOn_const.mul (cy0.mul cg)).add (continuousOn_const.mul (cy0.mul (cc.mul cg)))) (continuousOn_const.mul (cy0.mul ((cc.pow 2).mul cg)))
      rw [hc, ← mul_assoc, hA₀, hA₁, hA₂, ← avg_mul, ← avg_mul, ← avg_mul, ← k3, ← k4]
      congr 1; funext w; unfold qL coeff; push_cast; ring
    have h4 : ‖avg (fun w => (qL m n lam ρ (E ρ) w - qL m n lam 0 E₀ w) * ((y (ρ, E ρ) w - y (0, E₀) w) * g w)) 2‖ ≤ C₁ * N * (C₂ * N * |B|) * |2 * Real.pi - 0| := by
      unfold avg
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le (by positivity)] at ht
      have hbx := b6 t ⟨ht.1.le, ht.2⟩
      rw [norm_mul, norm_mul]
      have j1 := k1 (ρ, E ρ) (hρN.trans a3.le) _ hbx
      have j2 := a2 _ hbx
      have j3 := (hB _ hbx).trans (le_abs_self B)
      gcongr
    have h5 : (E ρ - E₀) * A₀ + ρ * c = -avg (fun w => (qL m n lam ρ (E ρ) w - qL m n lam 0 E₀ w) * ((y (ρ, E ρ) w - y (0, E₀) w) * g w)) 2 - ρ ^ 2 / 16 * A₂ := by
      linear_combination h2 - h3
    have h6 : ‖(ρ : ℂ) ^ 2 / 16 * A₂‖ ≤ N ^ 2 * ‖A₂‖ := by
      rw [norm_mul, norm_div, norm_pow, norm_real, Real.norm_eq_abs, show ‖(16 : ℂ)‖ = 16 by simp]
      gcongr
      calc |ρ| ^ 2 / 16 ≤ |ρ| ^ 2 := div_le_self (by positivity) (by norm_num)
        _ ≤ N ^ 2 := by gcongr
    rw [h5]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    refine (add_le_add h4 h6).trans (le_of_eq ?_)
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), hC]; ring
  -- the displacement is `O(ρ)`
  have hAn : 0 < ‖A₀‖ := norm_pos_iff.2 hA
  set D := 2 * ‖c‖ / ‖A₀‖ + 1
  have hsmall : Tendsto (fun ρ : ℝ => C * dist0 E₀ (ρ, E ρ)) (𝓝[>] 0) (𝓝 0) := by simpa using hN.const_mul C
  have hlin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), dist0 E₀ (ρ, E ρ) ≤ (1 + D) * ρ := by
    filter_upwards [key, hsmall.eventually (gt_mem_nhds (show 0 < ‖A₀‖ / 2 by positivity)), self_mem_nhdsWithin] with ρ a1 a2 a4
    have hρ : 0 < ρ := a4
    have hNρ := dist0_nonneg E₀ (ρ, E ρ)
    have e1 : dist0 E₀ (ρ, E ρ) = ρ + ‖E ρ - E₀‖ := by unfold dist0; rw [abs_of_pos hρ]
    have h1 : ‖(E ρ - E₀) * A₀‖ ≤ ‖(E ρ - E₀) * A₀ + ρ * c‖ + ‖(ρ : ℂ) * c‖ := by
      have := norm_sub_le ((E ρ - E₀) * A₀ + ρ * c) (ρ * c); rwa [add_sub_cancel_right] at this
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hρ] at h1
    have h2 : C * dist0 E₀ (ρ, E ρ) ^ 2 ≤ ‖A₀‖ / 2 * (ρ + ‖E ρ - E₀‖) := by
      rw [← e1, pow_two, ← mul_assoc]; gcongr
    have h3 : ‖E ρ - E₀‖ * ‖A₀‖ ≤ (D * ρ) * ‖A₀‖ := by
      have e2 : D * ρ * ‖A₀‖ = 2 * ‖c‖ * ρ + ‖A₀‖ * ρ := by simp only [D]; field_simp
      rw [e2]; linarith
    have h4 := le_of_mul_le_mul_right h3 hAn
    rw [e1]; linarith
  refine IsBigO.of_bound (C * (1 + D) ^ 2 / ‖A₀‖) ?_
  filter_upwards [key, hlin, self_mem_nhdsWithin] with ρ a1 a2 a4
  have hρ : 0 < ρ := a4
  have hNρ := dist0_nonneg E₀ (ρ, E ρ)
  have e1 : (E ρ - E₀ - ρ / 4 * ((lam / 2 * (m + n) * (m - n) : ℝ) / (κ ^ 2 - 1))) * A₀ = (E ρ - E₀) * A₀ + ρ * c := by
    have e2 : A₁ = (n ^ 2 - m ^ 2) * A₀ / (κ ^ 2 - 1) := by rw [eq_div_iff hκ1]; linear_combination hmom
    rw [hc, e2]; push_cast; field_simp; ring
  rw [show C * (1 + D) ^ 2 / ‖A₀‖ * ‖ρ ^ 2‖ = C * (1 + D) ^ 2 * ‖ρ ^ 2‖ / ‖A₀‖ by ring, le_div_iff₀ hAn, ← norm_mul, e1, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ 2)]
  calc _ ≤ C * dist0 E₀ (ρ, E ρ) ^ 2 := a1
    _ ≤ C * ((1 + D) * ρ) ^ 2 := by gcongr
    _ = _ := by ring

end HearingSpins.Period
