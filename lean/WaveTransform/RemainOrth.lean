/-
Theorem 8.1, part 10: `κ(y) G₀` is orthogonal to the zero modes up to `O(e^{-Y/2})`. The function `∂_σ F` at zero energy solves the equation up to a function of `y` times `sin (dt)`.
-/
import WaveTransform.RemainCut

namespace WaveTransform.ROrth

open Set Filter Topology MeasureTheory PrescribedMean ZeroWaves ZeroWaves.Ser ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Wall ZeroWaves.OvC RKer RLim RProf RPot RCut
open scoped ContDiff

variable {E : End}

theorem pot_le {d : ℕ} {A : ℝ} (L : Lead E d A) : ∃ C, 0 ≤ C ∧ ∀ p : ℝ × ℝ, 1 ≤ p.1 → |E.pot p| ≤ C * Real.exp (-p.1) := by
  obtain ⟨C, hC, h⟩ := expand L
  refine ⟨C + |A|, by positivity, fun p hp => ?_⟩
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast L.pos
  have h1 := h p hp
  have h2 : |A * (Real.exp (-(d * p.1)) * Real.sin (d * p.2))| ≤ |A| * Real.exp (-p.1) := by
    rw [abs_mul, abs_mul, Real.abs_exp]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)).trans (Real.exp_le_exp.2 (by nlinarith))
  have h3 : Real.exp (-((d + 1) * p.1)) ≤ Real.exp (-p.1) := Real.exp_le_exp.2 (by nlinarith)
  have h4 := mul_le_mul_of_nonneg_left h3 hC
  have := abs_sub_abs_le_abs_sub (E.pot p) (A * (Real.exp (-(d * p.1)) * Real.sin (d * p.2)))
  linarith

theorem sq3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-- The primitive of `κ' r`. -/
theorem prim {h : X} {η : ℝ → ℝ} {c e d Y C : ℝ} (P : Prof h η c e) (hY : 1 ≤ Y) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hb : ∀ y ≥ 1, |r y| ≤ C * y) :
    ∃ N : ℝ → ℝ, ContDiff ℝ ∞ N ∧ (∀ y, deriv N y = -qq d Y η y * r y) ∧ (∀ y ≤ Y + c, N y = 0) ∧ ∀ y, |N y| ≤ C * ∫ y, |qq d Y η y| * |y| := by
  have hs : ContDiff ℝ ∞ fun y => -qq d Y η y * r y := (P.qq_smooth Y).neg.mul hr
  have hz : ∀ y, y ≤ Y + c → qq d Y η y = 0 := fun y hy => P.qq_zero Y fun h => absurd h.1 (not_lt.2 hy)
  have hd : ∀ y, HasDerivAt (fun y => ∫ x in (Y + c)..y, -qq d Y η x * r x) (-qq d Y η y * r y) y := fun y => (hs.continuous.integral_hasStrictDerivAt _ y).hasDerivAt
  have h0 : ∀ y ≤ Y + c, ∫ x in (Y + c)..y, -qq d Y η x * r x = 0 := fun y hy => by
    rw [intervalIntegral.integral_of_ge hy, setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hz x hx.2]; ring, neg_zero]
  have hi : Integrable fun y => |qq d Y η y| * |y| := by
    refine Continuous.integrable_of_hasCompactSupport (by have := (P.qq_smooth (d := d) Y).continuous; fun_prop) (HasCompactSupport.intro (isCompact_Icc (a := Y + c) (b := Y + e)) fun x hx => ?_)
    rw [P.qq_zero Y fun h => hx (Ioo_subset_Icc_self h)]; simp
  have hC : 0 ≤ C := by have := (abs_nonneg _).trans (hb 1 le_rfl); linarith
  refine ⟨_, contDiff_infty_iff_deriv.2 ⟨fun y => (hd y).differentiableAt, by rw [funext fun y => (hd y).deriv]; exact hs⟩, fun y => (hd y).deriv, h0, fun y => ?_⟩
  rcases le_total y (Y + c) with hy | hy
  · rw [h0 y hy, abs_zero]; exact mul_nonneg hC (integral_nonneg fun _ => by positivity)
  · rw [intervalIntegral.integral_of_le hy]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (hs.continuous.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (hi.const_mul C).integrableOn measurableSet_Ioc fun x hx => ?_).trans
      (setIntegral_le_integral (hi.const_mul C) (ae_of_all _ fun x => by simp only [Pi.zero_apply]; positivity))
    have h1 : 1 ≤ x := by linarith [hx.1, P.pos]
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ x)]
    calc _ ≤ |qq d Y η x| * (C * x) := mul_le_mul_of_nonneg_left (hb x h1) (abs_nonneg _)
      _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem orth (hE : E.Adm) {d : ℕ} {A : ℝ} (L : Lead E d A) {θ : ℕ → ℝ → ℝ} (hP : ∀ R, E.Freq R → Good.Ph E R (θ R))
    (hU : IsWaveFamily E (fun R σ => (Fs (pa E) R (θ R) l0 σ, Gs (pa E) R (θ R) l0 σ)) θ) :
    ∃ C, 0 ≤ C ∧ ∀ {h : X} {η : ℝ → ℝ} {c e : ℝ}, Prof h η c e → ∀ Y ≥ 1, ∀ w : Cyl E.rad, w =ᵐ[volume.restrict (cyl E.rad)] (fun p => kap d Y h p.1 * Gs (pa E) (2 * d) (θ (2 * d)) l0 0 p) →
      ∀ z ∈ zeroModes E.graph, |inner ℝ z w| ≤ C * Real.exp (-(Y / 2)) * ‖z‖ * ‖h‖ := by
  have hd : (0 : ℝ) < d := by exact_mod_cast L.pos
  obtain ⟨s, C, hs, hC, -, -, hF⟩ := RZero.facts L (hP _ L.freq) (hU.phase_analytic _ L.freq)
  obtain ⟨V, hV, hVb⟩ := pot_le L
  obtain ⟨M, hM, hMb⟩ := RCut.moment hd
  obtain ⟨m, hm, hslow⟩ := Eig.slow
  set k := cst * d with hk
  have hk0 : 0 ≤ k := by rw [hk, cst]; positivity
  set D := 3 * Real.pi * (4 * C ^ 2 + cst ^ 2 * V ^ 2 * (C * M) ^ 2 + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨√D, Real.sqrt_nonneg _, fun {h η c e} P Y hY w hw z hz => ?_⟩
  set κ := kap d Y h with hκ
  set q := qq d Y η with hq
  have hfac : Fac E κ (Y + c) (Y + e) := RCut.Prof.fac P hY
  have hc0 := P.pos
  have hκ' : ∀ y, deriv κ y = -q y := RCut.Prof.deriv_kap P Y
  have hqz : ∀ y, y ∉ Ioo (Y + c) (Y + e) → q y = 0 := fun y hy => P.qq_zero Y hy
  have hR := L.freq
  have hint : E.Integral := (hR.2).1 ⟨d, by ring⟩
  -- the integer of the slow cutoff
  obtain ⟨n, hn⟩ := exists_nat_ge (max (Y + e) (4 * k ^ 2 * m ^ 2 * (C * M * Y) ^ 2 * Real.exp Y))
  have hn1 : Y + e ≤ n := (le_max_left _ _).trans hn
  have hn2 : 4 * k ^ 2 * m ^ 2 * (C * M * Y) ^ 2 * Real.exp Y ≤ n := (le_max_right _ _).trans hn
  have hn3 : (1 : ℝ) ≤ n := by linarith [P.lt]
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨χ, χs, χ1, χn, χf, χd, χz⟩ := hslow n (by exact_mod_cast hn3)
  -- the bound for one energy
  have step : ∀ σ ∈ Ioo (0 : ℝ) 1, ∃ u : Cyl E.rad, u =ᵐ[volume.restrict (cyl E.rad)] (fun p => κ p.1 * Gs (pa E) (2 * d) (θ (2 * d)) l0 σ p) ∧
      |inner ℝ z u| ≤ √D * Real.exp (-(Y / 2)) * ‖z‖ * ‖h‖ := by
    intro σ hσ
    obtain ⟨r, r1, r2, r3⟩ := hF σ hσ
    obtain ⟨N, N1, N2, N3, N4⟩ := prim P hY r1 r2
    have hN : ∀ y, |N y| ≤ C * M * Y * ‖h‖ := fun y => (N4 y).trans (by have := mul_le_mul_of_nonneg_left (hMb P Y hY) hC; linarith)
    have hcut : CutW.CutP E σ (Fs (pa E) (2 * d) (θ (2 * d)) l0 σ) (Gs (pa E) (2 * d) (θ (2 * d)) l0 σ) := CutW.cut_ne (hP _ hR) hR hσ.1.ne'
    obtain ⟨⟨x, hx, x1, x2⟩, u, -, u1, -, -⟩ := cutP hcut hfac
    refine ⟨u, u1, ?_⟩
    have ht : Tst E (fun y => χ y * N y) (Y + c) (2 * n + 1) := ⟨χs.mul N1, by linarith [P.lt], hfac.mem, fun y hy => by
      rcases le_or_gt y (Y + c) with h1 | h1
      · simp only [N3 y h1, mul_zero]
      · simp only [χf y (by by_contra h2; exact hy ⟨h1, by linarith [not_le.1 h2]⟩), zero_mul]⟩
    have ha : ContDiff ℝ ∞ fun t : ℝ => Real.sin (d * t) := by fun_prop
    obtain ⟨v1, v2, w1, w2⟩ := Wall.vec ht ha
    have hv : (v1, v2) ∈ E.graph := mem_graph ht ha (by simp) (fun _ => Real.sin_nat_mul_pi d) w1 w2
    have z1 : inner ℝ z x.2 = 0 := by rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ z).1 hz _ ⟨x, hx, rfl⟩
    have z2 : inner ℝ z v2 = 0 := by rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ z).1 hz _ ⟨(v1, v2), hv, rfl⟩
    set ev := u - σ⁻¹ • x.2 + cst • v2 with hev
    have hzu : inner ℝ z u = inner ℝ z ev := by rw [hev, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, z1, z2]; ring
    -- the radial majorant
    let f1 : ℝ → ℝ := fun y => 2 * C * Real.exp (-(3 / 4 * Y)) * |η (y - Y)|
    let f2 : ℝ → ℝ := (Icc (n : ℝ) (2 * n)).indicator fun _ => 2 * k * (m / n) * (C * M * Y * ‖h‖)
    let f3 : ℝ → ℝ := (Ioi Y).indicator fun y => cst * V * (C * M * Y * ‖h‖) * Real.exp (-y)
    have i1 : Integrable fun y => f1 y ^ 2 := by
      have : Integrable fun y => η (y - Y) ^ 2 := (P.memLp.integrable_sq).comp_sub_right Y
      refine (this.const_mul ((2 * C * Real.exp (-(3 / 4 * Y))) ^ 2)).congr (ae_of_all _ fun y => ?_)
      simp only [f1]; rw [mul_pow (2 * C * Real.exp (-(3 / 4 * Y))), sq_abs]
    have j1 : ∫ y, f1 y ^ 2 = (2 * C * Real.exp (-(3 / 4 * Y))) ^ 2 * ‖h‖ ^ 2 := by
      rw [← P.shift_sq Y, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => by simp only [f1]; rw [mul_pow (2 * C * Real.exp (-(3 / 4 * Y))), sq_abs])
    have e2 : (fun y => f2 y ^ 2) = (Icc (n : ℝ) (2 * n)).indicator fun _ => (2 * k * (m / n) * (C * M * Y * ‖h‖)) ^ 2 := by
      funext y; simp only [f2, indicator]; split_ifs <;> simp
    have i2 : Integrable fun y => f2 y ^ 2 := by
      rw [e2, integrable_indicator_iff measurableSet_Icc]; exact integrableOn_const (by simp)
    have j2 : ∫ y, f2 y ^ 2 = n * (2 * k * (m / n) * (C * M * Y * ‖h‖)) ^ 2 := by
      rw [e2, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
    have e3 : (fun y => f3 y ^ 2) = (Ioi Y).indicator fun y => (cst * V * (C * M * Y * ‖h‖)) ^ 2 * Real.exp (-(2 * y)) := by
      funext y; simp only [f3, indicator]; split_ifs
      · rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      · simp
    have i3 : Integrable fun y => f3 y ^ 2 := by
      rw [e3, integrable_indicator_iff measurableSet_Ioi]; exact (int_exp_on two_pos Y).const_mul _
    have j3 : ∫ y, f3 y ^ 2 = (cst * V * (C * M * Y * ‖h‖)) ^ 2 * (Real.exp (-(2 * Y)) / 2) := by
      rw [e3, integral_indicator measurableSet_Ioi, integral_const_mul, int_exp two_pos]
    have f1m : Measurable f1 := by have := P.smooth.continuous; fun_prop
    have f2m : Measurable f2 := measurable_const.indicator measurableSet_Icc
    have f3m : Measurable f3 := (by fun_prop : Measurable fun y : ℝ => cst * V * (C * M * Y * ‖h‖) * Real.exp (-y)).indicator measurableSet_Ioi
    have i4 : Integrable fun y => (f1 y + f2 y + f3 y) ^ 2 := by
      refine (((i1.add i2).add i3).const_mul 3).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq3 _ _ _
    have hN0 : 0 ≤ C * M * Y * ‖h‖ := (abs_nonneg _).trans (hN 0)
    have hcst : 0 ≤ cst := by rw [cst]; positivity
    have maj : ∀ᵐ p ∂volume.restrict (cyl E.rad), |ev p| ≤ f1 p.1 + f2 p.1 + f3 p.1 := by
      filter_upwards [Lp.coeFn_add (u - σ⁻¹ • x.2) (cst • v2), Lp.coeFn_sub u (σ⁻¹ • x.2), Lp.coeFn_smul σ⁻¹ x.2, Lp.coeFn_smul cst v2, u1, x2, w2, ae_restrict_mem (CutW.meas E)]
        with p a1 a2 a3 a4 a5 a6 a7 hp
      have g1 : 0 ≤ f1 p.1 := by simp only [f1]; positivity
      have g2 : 0 ≤ f2 p.1 := indicator_nonneg (fun _ _ => by positivity) _
      have g3 : 0 ≤ f3 p.1 := indicator_nonneg (fun _ _ => by positivity) _
      have hs' : deriv (fun t : ℝ => Real.sin (d * t)) p.2 = d * Real.cos (d * p.2) := by
        have : HasDerivAt (fun t : ℝ => Real.sin (d * t)) (Real.cos (d * p.2) * d) p.2 := by simpa using ((hasDerivAt_id p.2).const_mul (d : ℝ)).sin
        rw [this.deriv, mul_comm]
      have hχN : deriv (fun y => χ y * N y) p.1 = deriv χ p.1 * N p.1 + χ p.1 * (-q p.1 * r p.1) := by
        have h1 := ((χs.differentiable (by simp) p.1).hasDerivAt).mul ((N1.differentiable (by simp) p.1).hasDerivAt)
        rw [N2] at h1; exact h1.deriv
      have hχq : χ p.1 * (-q p.1 * r p.1) = -q p.1 * r p.1 := by
        by_cases h1 : p.1 ∈ Ioo (Y + c) (Y + e)
        · rw [χn _ (h1.2.le.trans hn1), one_mul]
        · rw [hqz _ h1]; ring
      have val : ev p = 2 * q p.1 * (σ⁻¹ * dt (Fs (pa E) (2 * d) (θ (2 * d)) l0 σ) p - r p.1 * (cst * d * Real.cos (d * p.2))) + 2 * k * (deriv χ p.1 * N p.1) * Real.cos (d * p.2) +
          cst * (E.pot p * (χ p.1 * N p.1 * Real.sin (d * p.2))) := by
        rw [hev, a1, Pi.add_apply, a2, Pi.sub_apply, a3, a4, Pi.smul_apply, Pi.smul_apply, a5, a6, a7, op_tst ht ha hp, hs', hχN, hχq, hκ', smul_eq_mul, smul_eq_mul, hk]
        have := hσ.1.ne'
        field_simp; ring
      have t1 : |2 * q p.1 * (σ⁻¹ * dt (Fs (pa E) (2 * d) (θ (2 * d)) l0 σ) p - r p.1 * (cst * d * Real.cos (d * p.2)))| ≤ f1 p.1 := by
        by_cases h1 : p.1 ∈ Ioo (Y + c) (Y + e)
        · have h2 := r3 p (by linarith [h1.1])
          have h3 : |σ⁻¹ * dt (Fs (pa E) (2 * d) (θ (2 * d)) l0 σ) p - r p.1 * (cst * d * Real.cos (d * p.2))| ≤ C * Real.exp (-(3 / 4 * p.1)) := by
            have e : σ⁻¹ * dt (Fs (pa E) (2 * d) (θ (2 * d)) l0 σ) p - r p.1 * (cst * d * Real.cos (d * p.2)) =
                σ⁻¹ * (dt (Fs (pa E) (2 * d) (θ (2 * d)) l0 σ) p - σ * (r p.1 * (cst * d * Real.cos (d * p.2)))) := by have := hσ.1.ne'; field_simp
            rw [e, abs_mul, abs_of_pos (inv_pos.2 hσ.1), inv_mul_le_iff₀ hσ.1]; exact h2
          have h4 : Real.exp (-(3 / 4 * p.1)) ≤ Real.exp (-(3 / 4 * Y)) := Real.exp_le_exp.2 (by linarith [h1.1])
          have h5 : |q p.1| ≤ |η (p.1 - Y)| := by
            rw [hq, qq, abs_mul, Real.abs_exp]
            exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by have : 0 ≤ (d : ℝ) * (p.1 - Y) := mul_nonneg hd.le (by linarith [h1.1]); linarith))
          rw [abs_mul, abs_mul, abs_two]
          calc _ ≤ 2 * |η (p.1 - Y)| * (C * Real.exp (-(3 / 4 * Y))) :=
                mul_le_mul (by linarith) (h3.trans (mul_le_mul_of_nonneg_left h4 hC)) (abs_nonneg _) (by positivity)
            _ = _ := by simp only [f1]; ring
        · rw [hqz _ h1]; simpa using g1
      have t2 : |2 * k * (deriv χ p.1 * N p.1) * Real.cos (d * p.2)| ≤ f2 p.1 := by
        by_cases h1 : p.1 ∈ Icc (n : ℝ) (2 * n)
        · simp only [f2, indicator_of_mem h1]
          rw [abs_mul, abs_mul, abs_mul (deriv χ p.1), abs_of_nonneg (by positivity : 0 ≤ 2 * k)]
          refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
          rw [mul_assoc (2 * k)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (χd _) (hN _) (abs_nonneg _) (by positivity)) (by positivity)
        · rw [χz _ h1]; simpa using g2
      have t3 : |cst * (E.pot p * (χ p.1 * N p.1 * Real.sin (d * p.2)))| ≤ f3 p.1 := by
        rcases le_or_gt p.1 Y with h1 | h1
        · rw [N3 _ (by linarith)]; simpa using g3
        · simp only [f3, indicator_of_mem (mem_Ioi.2 h1)]
          have h2 : |χ p.1 * N p.1 * Real.sin (d * p.2)| ≤ C * M * Y * ‖h‖ := by
            rw [abs_mul, abs_mul]
            refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ((mul_le_of_le_one_left (abs_nonneg _) (χ1 _)).trans (hN _))
          rw [abs_mul, abs_mul, abs_of_nonneg hcst]
          have h3 := mul_le_mul (hVb p (by linarith)) h2 (abs_nonneg _) (by positivity)
          calc _ ≤ cst * (V * Real.exp (-p.1) * (C * M * Y * ‖h‖)) := mul_le_mul_of_nonneg_left h3 hcst
            _ = _ := by ring
      rw [val]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)
    have hev2 : ‖ev‖ ^ 2 ≤ D * Real.exp (-Y) * ‖h‖ ^ 2 := by
      refine (radial i4 maj).trans ?_
      have k1 : ∫ y, (f1 y + f2 y + f3 y) ^ 2 ≤ 3 * ((∫ y, f1 y ^ 2) + (∫ y, f2 y ^ 2) + ∫ y, f3 y ^ 2) := by
        have i12 : Integrable fun y => f1 y ^ 2 + f2 y ^ 2 := i1.add i2
        rw [← integral_add i1 i2, ← integral_add i12 i3, ← integral_const_mul]
        exact integral_mono i4 (((i1.add i2).add i3).const_mul 3) fun y => sq3 _ _ _
      have hY2 : Y ^ 2 ≤ Real.exp Y := by
        have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ Y / 2)
        have h2 : Y ≤ Real.exp (Y / 2) := by nlinarith [sq_nonneg (Y - 2)]
        have h3 : Real.exp Y = Real.exp (Y / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [h3]; exact pow_le_pow_left₀ (by linarith) h2 2
      have hee : Real.exp Y * Real.exp (-Y) = 1 := by rw [← Real.exp_add]; simp
      have m1 : (2 * C * Real.exp (-(3 / 4 * Y))) ^ 2 * ‖h‖ ^ 2 ≤ 4 * C ^ 2 * (Real.exp (-Y) * ‖h‖ ^ 2) := by
        have : Real.exp (-(3 / 4 * Y)) ^ 2 ≤ Real.exp (-Y) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * C ^ 2 * ‖h‖ ^ 2)
        linarith
      have m2 : n * (2 * k * (m / n) * (C * M * Y * ‖h‖)) ^ 2 ≤ Real.exp (-Y) * ‖h‖ ^ 2 := by
        have e : n * (2 * k * (m / n) * (C * M * Y * ‖h‖)) ^ 2 = (4 * k ^ 2 * m ^ 2 * (C * M * Y) ^ 2 * Real.exp Y) / n * (Real.exp (-Y) * ‖h‖ ^ 2) := by
          rw [show 4 * k ^ 2 * m ^ 2 * (C * M * Y) ^ 2 * Real.exp Y / n * (Real.exp (-Y) * ‖h‖ ^ 2) = 4 * k ^ 2 * m ^ 2 * (C * M * Y) ^ 2 / n * ‖h‖ ^ 2 * (Real.exp Y * Real.exp (-Y)) by ring, hee]
          field_simp; ring
        rw [e]; exact mul_le_of_le_one_left (by positivity) ((div_le_one hn0).2 hn2)
      have m3 : (cst * V * (C * M * Y * ‖h‖)) ^ 2 * (Real.exp (-(2 * Y)) / 2) ≤ cst ^ 2 * V ^ 2 * (C * M) ^ 2 * (Real.exp (-Y) * ‖h‖ ^ 2) := by
        have e : Real.exp (-(2 * Y)) = Real.exp (-Y) * Real.exp (-Y) := by rw [← Real.exp_add]; congr 1; ring
        have h1 : Y ^ 2 * Real.exp (-(2 * Y)) ≤ Real.exp (-Y) := by
          rw [e]; have := mul_le_mul_of_nonneg_right hY2 (by positivity : 0 ≤ Real.exp (-Y) * Real.exp (-Y)); rw [← mul_assoc (Real.exp Y), hee, one_mul] at this; exact this
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ cst ^ 2 * V ^ 2 * (C * M) ^ 2 * ‖h‖ ^ 2)
        have h3 : 0 ≤ cst ^ 2 * V ^ 2 * (C * M) ^ 2 * ‖h‖ ^ 2 * (Y ^ 2 * Real.exp (-(2 * Y))) := by positivity
        nlinarith
      rw [j1, j2, j3] at k1
      have k2 := mul_le_mul_of_nonneg_left k1 Real.pi_pos.le
      refine k2.trans ?_
      have k3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add m1 m2) m3) (by positivity : 0 ≤ 3 * Real.pi)
      rw [hD]; linarith
    have hev3 : ‖ev‖ ≤ √D * Real.exp (-(Y / 2)) * ‖h‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hev2.trans (le_of_eq ?_))
      rw [mul_pow, mul_pow, Real.sq_sqrt hD0, ← Real.exp_nat_mul]; congr 3; push_cast; ring
    rw [hzu]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hev3 (norm_nonneg z)
    linarith
  -- the limit of zero energy
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K := ∫ x, |Real.exp (-(d * x)) * h x| ∂mu with hK
  have hK0 : 0 ≤ K := integral_nonneg fun _ => abs_nonneg _
  set δ := (ε / ((K + 1) * (‖z‖ + 1))) ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨σ, ⟨i, hi⟩, hσ⟩ := ((RZero.conv hE hU hR (Y + e) hδ0).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨u, u1, hu⟩ := step σ hσ
  have hdif : ‖w - u‖ ≤ (K + 1) * (ε / ((K + 1) * (‖z‖ + 1))) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, ← hδ]
    have h1 : ‖w - u‖ ^ 2 = ∫ p in cyl E.rad, (w - u : Cyl E.rad) p ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun p => by simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
    have mJ : MeasurableSet (cyl (E.rad ∩ Iio (Y + e))) := ((rad_meas E).inter measurableSet_Iio).prod measurableSet_Ioo
    have hsub : cyl (E.rad ∩ Iio (Y + e)) ⊆ cyl E.rad := fun p hp => ⟨hp.1.1, hp.2⟩
    have h2 : ∫ p in cyl E.rad, (w - u : Cyl E.rad) p ^ 2 = ∫ p in cyl (E.rad ∩ Iio (Y + e)), (w - u : Cyl E.rad) p ^ 2 := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (CutW.meas E).nullMeasurableSet hsub ?_
      have h3 := (ae_restrict_iff' (CutW.meas E)).1 ((Lp.coeFn_sub w u).and (hw.and u1))
      filter_upwards [h3] with p hp hp'
      obtain ⟨a1, a2, a3⟩ := hp hp'.1
      have : Y + e ≤ p.1 := by by_contra h; exact hp'.2 ⟨⟨hp'.1.1, not_le.1 h⟩, hp'.1.2⟩
      rw [a1, Pi.sub_apply, a2, a3, hfac.far _ this]; simp
    rw [h1, h2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (sq_nonneg (K + 1)))
    rw [← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp (w - u)).integrable_sq.mono_measure (Measure.restrict_mono hsub le_rfl)) (i.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub w u), ae_restrict_of_ae_restrict_of_subset hsub hw, ae_restrict_of_ae_restrict_of_subset hsub u1] with p a1 a2 a3
    rw [a1, Pi.sub_apply, a2, a3, ← mul_sub, mul_pow]
    have h4 : κ p.1 ^ 2 ≤ (K + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((kap_le hd Y h p.1).trans (by linarith)) 2
    have h5 : (Gs (pa E) (2 * d) (θ (2 * d)) l0 0 p - Gs (pa E) (2 * d) (θ (2 * d)) l0 σ p) ^ 2 ≤ (Fs (pa E) (2 * d) (θ (2 * d)) l0 σ p - Fs (pa E) (2 * d) (θ (2 * d)) l0 0 p) ^ 2 +
        (Gs (pa E) (2 * d) (θ (2 * d)) l0 σ p - Gs (pa E) (2 * d) (θ (2 * d)) l0 0 p) ^ 2 := by nlinarith [sq_nonneg (Fs (pa E) (2 * d) (θ (2 * d)) l0 σ p - Fs (pa E) (2 * d) (θ (2 * d)) l0 0 p)]
    exact mul_le_mul h4 h5 (sq_nonneg _) (sq_nonneg _)
  have h1 : inner ℝ z w = inner ℝ z u + inner ℝ z (w - u) := by rw [inner_sub_right]; ring
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add hu ((abs_real_inner_le_norm _ _).trans ?_))
  refine (mul_le_mul_of_nonneg_left hdif (norm_nonneg _)).trans ?_
  have h2 : ‖z‖ * ((K + 1) * (ε / ((K + 1) * (‖z‖ + 1)))) = ε * (‖z‖ / (‖z‖ + 1)) := by
    have : K + 1 ≠ 0 := by positivity
    field_simp
  rw [h2]
  exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))

end WaveTransform.ROrth
