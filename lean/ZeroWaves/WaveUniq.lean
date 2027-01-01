/-
"Which Wave at Zero?" (`masses.tex`), uniqueness of the waves, part 5: a solution that decays at `y = ∞` is zero, if the energy is not zero.
-/
import ZeroWaves.WaveSlice

namespace ZeroWaves.Uniq

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Rg ZeroWaves.Fun

variable {E : End}

/-- The potential decays, uniformly in the angle. -/
theorem pot_decay {y₁ : ℝ} (h : y₁ ∈ E.rad) : ∃ C, 0 ≤ C ∧ ∀ y ≥ y₁, ∀ t : ℝ, |E.pot (y, t)| ≤ C * Real.exp (-y) := by
  obtain ⟨K, h1, h2⟩ := Ser.exists_Gd h
  have hK := h1.pos
  obtain ⟨M, hM, h3⟩ := Ser.pa_bound h1
  have hd : 0 < 1 - Real.exp (-y₁) * K := by linarith
  refine ⟨4 * (M * K / (1 - Real.exp (-y₁) * K)), by positivity, fun y hy t => ?_⟩
  have hn : ‖Complex.exp (-(y + t * Complex.I))‖ = Real.exp (-y) := by rw [Complex.norm_exp]; simp
  have h4 := Series.psum_bound hM hK h3 h2 (ξ := Complex.exp (-(y + t * Complex.I))) (by
    rw [hn]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hK.le)
  rw [Ser.pa_zero, sub_zero, hn] at h4
  rw [Ser.pot_eq E (rad_up h hy) t, abs_mul, abs_of_pos (four_pos)]
  linarith [(Complex.abs_im_le_norm (PhaseRule.Connection.psum (Ser.pa E) (Complex.exp (-(y + t * Complex.I))))).trans h4]

theorem row {I : Set ℝ} {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (I ×ˢ Icc 0 Real.pi)) {y : ℝ} (hy : y ∈ I) : ContinuousOn (fun t => f (y, t)) (Icc 0 Real.pi) :=
  hf.comp (by fun_prop) fun _ ht => ⟨hy, ht⟩

theorem ii {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 Real.pi)) : IntervalIntegrable f volume 0 Real.pi :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le Real.pi_pos.le])

/-- The derivative of an integral over the angle. -/
theorem deriv_int {I : Set ℝ} (hI : IsOpen I) {f fy : ℝ × ℝ → ℝ} (hf : ContinuousOn f (I ×ˢ Icc 0 Real.pi)) (hfy : ContinuousOn fy (I ×ˢ Icc 0 Real.pi))
    (hd : ∀ y ∈ I, ∀ t ∈ Icc 0 Real.pi, HasDerivAt (fun y => f (y, t)) (fy (y, t)) y) {y : ℝ} (hy : y ∈ I) :
    HasDerivAt (fun y => ∫ t in (0 : ℝ)..Real.pi, f (y, t)) (∫ t in (0 : ℝ)..Real.pi, fy (y, t)) y := by
  obtain ⟨ε, hε, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hI.mem_nhds hy)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall y ε).prod (isCompact_Icc (a := 0) (b := Real.pi))).exists_bound_of_continuousOn (hfy.mono (prod_mono hs le_rfl))
  have hu : uIoc 0 Real.pi ⊆ Icc 0 Real.pi := by rw [uIoc_of_le Real.pi_pos.le]; exact Ioc_subset_Icc_self
  have am : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g (I ×ˢ Icc 0 Real.pi) → ∀ z ∈ I, AEStronglyMeasurable (fun t => g (z, t)) (volume.restrict (uIoc 0 Real.pi)) := fun hg z hz =>
    ((row hg hz).mono hu).aestronglyMeasurable measurableSet_uIoc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y t => f (y, t)) (F' := fun y t => fy (y, t)) (bound := fun _ => M) (Metric.closedBall_mem_nhds y hε)
    (by filter_upwards [hI.mem_nhds hy] with z hz using am hf z hz) (ii (row hf hy)) (am hfy y hy) (Eventually.of_forall fun t ht z hz => hM (z, t) ⟨hz, hu ht⟩)
    intervalIntegrable_const (Eventually.of_forall fun t ht z hz => hd z (hs hz) t (hu ht))).2

/-- **A solution that decays is zero.** -/
theorem uniq {σ : ℝ} (hσ : σ ≠ 0) {F G : ℝ × ℝ → ℝ} (hU : IsPairSolution E σ (F, G)) (hs : ∃ C, ∀ y ≥ 1, sobolev (F, G) y ≤ C * Real.exp (-y)) :
    ∀ p ∈ E.rad ×ˢ Icc 0 Real.pi, F p = 0 ∧ G p = 0 := by
  classical
  have hp := Real.pi_pos
  have hp0 := hp.le
  have hO := rad_open E
  obtain ⟨Fy, Ft, Fyt, hF⟩ := reg_of_smooth hO hU.smooth.1
  obtain ⟨Gy, Gt, Gyt, hG⟩ := reg_of_smooth hO hU.smooth.2
  replace hF : Reg E.rad F Fy Ft Fyt := hF
  replace hG : Reg E.rad G Gy Gt Gyt := hG
  obtain ⟨w1, w2, w3⟩ := Wall.walls hU hF hG
  have eqF : ∀ p ∈ cyl E.rad, 2 * Fyt p + E.pot p * F p = σ * G p := fun p hp => by rw [← hF.op hO _ hp]; exact (hU.equation p hp).1
  have eqG : ∀ p ∈ cyl E.rad, 2 * Gyt p + E.pot p * G p = σ * F p := fun p hp => by rw [← hG.op hO _ hp]; exact (hU.equation p hp).2
  obtain ⟨m, m0, m1, m2, m3, m4⟩ : ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ m * m * Real.pi = m ∧ (E.Integral → m * Real.pi = 1) ∧ (¬E.Integral → m = 0) := by
    by_cases hc : E.Integral
    · exact ⟨Real.pi⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]), by field_simp, fun _ => by field_simp, fun h => absurd hc h⟩
    · exact ⟨0, le_rfl, zero_le_one, by simp, fun h => absurd h hc, fun _ => rfl⟩
  let J : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..Real.pi, G (y, t)
  let J' : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..Real.pi, Gy (y, t)
  let D : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..Real.pi, (F (y, t) ^ 2 + G (y, t) ^ 2)
  let D' : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..Real.pi, (2 * (F (y, t) * Fy (y, t)) + 2 * (G (y, t) * Gy (y, t)))
  let e : ℝ → ℝ := fun y => D y - m * J y ^ 2
  let e' : ℝ → ℝ := fun y => D' y - m * (2 * (J y * J' y))
  have dJ : ∀ y ∈ E.rad, HasDerivAt J (J' y) y := fun y hy => deriv_int hO hG.c hG.cy hG.dy hy
  have dD : ∀ y ∈ E.rad, HasDerivAt D (D' y) y := fun y hy =>
    deriv_int hO (f := fun p => F p ^ 2 + G p ^ 2) (fy := fun p => 2 * (F p * Fy p) + 2 * (G p * Gy p)) ((hF.c.pow 2).add (hG.c.pow 2))
      (((hF.c.mul hF.cy).const_mul 2).add ((hG.c.mul hG.cy).const_mul 2)) (fun y hy t ht => (((hF.dy y hy t ht).pow 2).add ((hG.dy y hy t ht).pow 2)).congr_deriv (by simp; ring)) hy
  have de : ∀ y ∈ E.rad, HasDerivAt e (e' y) y := fun y hy => ((dD y hy).sub (((dJ y hy).pow 2).const_mul m)).congr_deriv (by simp only [e', Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]; ring)
  let pr : ℝ → ℝ := fun t => (projIcc 0 Real.pi hp0 t : ℝ)
  have cpr : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have prm : ∀ t, pr t ∈ Icc 0 Real.pi := fun t => (projIcc 0 Real.pi hp0 t).2
  have pre : ∀ t ∈ Icc 0 Real.pi, pr t = t := fun t ht => by simp only [pr]; rw [projIcc_of_mem hp0 ht]
  have cp : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 Real.pi) → Continuous fun t => g (pr t) := fun hg => hg.comp_continuous cpr prm
  have cg : ∀ {a b : ℝ → ℝ}, (∀ t ∈ Icc 0 Real.pi, a t = b t) → ∫ t in (0 : ℝ)..Real.pi, a t = ∫ t in (0 : ℝ)..Real.pi, b t := fun h =>
    intervalIntegral.integral_congr fun t ht => h t (by rwa [uIcc_of_le hp0] at ht)
  -- the energy as a sum of squares
  have esq : ∀ y ∈ E.rad, e y = (∫ t in (0 : ℝ)..Real.pi, F (y, pr t) ^ 2) + ∫ t in (0 : ℝ)..Real.pi, (G (y, pr t) - m * J y) ^ 2 := fun y hy => by
    have rF := row hF.c hy
    have rG := row hG.c hy
    have h1 : ∫ t in (0 : ℝ)..Real.pi, F (y, pr t) ^ 2 = ∫ t in (0 : ℝ)..Real.pi, F (y, t) ^ 2 := cg fun t ht => by rw [pre t ht]
    have c1 : ContinuousOn (fun t => G (y, t) ^ 2) (Icc 0 Real.pi) := rG.pow 2
    have c2 : ContinuousOn (fun t => 2 * (m * J y) * G (y, t)) (Icc 0 Real.pi) := rG.const_mul _
    have c3 : ContinuousOn (fun t => G (y, t) ^ 2 - 2 * (m * J y) * G (y, t)) (Icc 0 Real.pi) := c1.sub c2
    have h2 : ∫ t in (0 : ℝ)..Real.pi, (G (y, pr t) - m * J y) ^ 2 = (∫ t in (0 : ℝ)..Real.pi, G (y, t) ^ 2) - 2 * (m * J y) * J y + Real.pi * (m * J y) ^ 2 := by
      rw [cg (a := fun t => (G (y, pr t) - m * J y) ^ 2) (b := fun t => (G (y, t) ^ 2 - 2 * (m * J y) * G (y, t)) + (m * J y) ^ 2) fun t ht => by rw [pre t ht]; ring,
        intervalIntegral.integral_add (ii c3) intervalIntegrable_const, intervalIntegral.integral_sub (ii c1) (ii c2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [h1, h2]
    have : D y = (∫ t in (0 : ℝ)..Real.pi, F (y, t) ^ 2) + ∫ t in (0 : ℝ)..Real.pi, G (y, t) ^ 2 := intervalIntegral.integral_add (ii (rF.pow 2)) (ii (rG.pow 2))
    simp only [e, this]
    linear_combination (-(J y) ^ 2) * m2
  have e0 : ∀ y ∈ E.rad, 0 ≤ e y := fun y hy => by
    rw [esq y hy]
    exact add_nonneg (intervalIntegral.integral_nonneg hp0 fun _ _ => sq_nonneg _) (intervalIntegral.integral_nonneg hp0 fun _ _ => sq_nonneg _)
  -- decay
  have elim : Tendsto e atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hs
    have h1 : Tendsto (fun y => C * Real.exp (-y)) atTop (𝓝 0) := by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 1] with y hy using e0 y (rad_pos (by linarith))
    · filter_upwards [eventually_ge_atTop 1] with y hy
      have hy' : y ∈ E.rad := rad_pos (by linarith)
      refine le_trans ?_ (hC y hy)
      have h2 : sobolev (F, G) y = ∫ t in (0 : ℝ)..Real.pi, (F (y, t) ^ 2 + Ft (y, t) ^ 2 + G (y, t) ^ 2 + Gt (y, t) ^ 2) := by
        rw [intervalIntegral.integral_of_le hp0, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        simp only
        rw [show dt F (y, t) = Ft (y, t) from (hF.dt y hy' t ht).deriv, show dt G (y, t) = Gt (y, t) from (hG.dt y hy' t ht).deriv]
      rw [h2]
      have h3 : D y ≤ ∫ t in (0 : ℝ)..Real.pi, (F (y, t) ^ 2 + Ft (y, t) ^ 2 + G (y, t) ^ 2 + Gt (y, t) ^ 2) :=
        intervalIntegral.integral_mono_on hp0 (ii (((row hF.c hy').pow 2).add ((row hG.c hy').pow 2)))
          (ii ((((row hF.c hy').pow 2).add ((row hF.ct hy').pow 2)).add ((row hG.c hy').pow 2) |>.add ((row hG.ct hy').pow 2))) fun t _ => by nlinarith [sq_nonneg (Ft (y, t)), sq_nonneg (Gt (y, t))]
      have h4 := mul_nonneg m0 (sq_nonneg (J y))
      simp only [e]; linarith
  -- everything at one radius
  have main : ∀ y₁ ∈ E.rad, e y₁ = 0 ∧ |σ * (m * J y₁)| ≤ 0 := by
    intro y₁ hy₁
    obtain ⟨C, hC, hV⟩ := pot_decay hy₁
    have hM : ∀ y ≥ y₁, |σ * (m * J y)| ≤ (C * Real.exp (-y)) * ∫ t in (0 : ℝ)..Real.pi, |F (y, pr t)| := fun y hy => by
      have hy' := rad_up hy₁ hy
      have hB : 0 ≤ C * Real.exp (-y) := by positivity
      have hN : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, |F (y, pr t)| := intervalIntegral.integral_nonneg hp0 fun _ _ => abs_nonneg _
      by_cases hc : E.Integral
      · have rV := row (Wall.pot_cont E) hy'
        have cVF : ContinuousOn (fun t => E.pot (y, t) * F (y, t)) (Icc 0 Real.pi) := rV.mul (row hF.c hy')
        have h1 : ∫ t in (0 : ℝ)..Real.pi, Fyt (y, t) = 0 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp0 (row hF.cy hy') (fun t ht => hF.dyt y hy' t ht) (ii (row hF.cyt hy')), w2 hc y hy', w1 y hy', sub_zero]
        have h2 : ∫ t in (0 : ℝ)..Real.pi, (2 * Fyt (y, t) + E.pot (y, t) * F (y, t)) = σ * J y := by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hp0, intervalIntegral.integral_of_le hp0, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo fun t ht => eqF (y, t) ⟨hy', ht⟩
        rw [intervalIntegral.integral_add (ii ((row hF.cyt hy').const_mul 2)) (ii cVF), intervalIntegral.integral_const_mul, h1, mul_zero, zero_add] at h2
        have h3 : |σ * J y| ≤ (C * Real.exp (-y)) * ∫ t in (0 : ℝ)..Real.pi, |F (y, pr t)| := by
          rw [← h2, ← intervalIntegral.integral_const_mul]
          refine (intervalIntegral.abs_integral_le_integral_abs hp0).trans (intervalIntegral.integral_mono_on hp0 (ii (rV.mul (row hF.c hy')).abs)
            (((cp (row hF.c hy')).abs.const_mul _).intervalIntegrable _ _) fun t ht => ?_)
          rw [abs_mul, pre t ht]; exact mul_le_mul_of_nonneg_right (hV y hy t) (abs_nonneg _)
        rw [show σ * (m * J y) = m * (σ * J y) by ring, abs_mul, abs_of_nonneg m0]
        exact (mul_le_of_le_one_left (abs_nonneg _) m1).trans h3
      · rw [m4 hc]; simp only [zero_mul, mul_zero, abs_zero]; positivity
    have key : ∀ y ≥ y₁, |e' y| ≤ (2 * C * (Real.pi * (Real.pi + 1 + Real.pi * (C * Real.exp (-y₁)) / |σ|))) * Real.exp (-y) * e y := fun y hy => by
      have hy' := rad_up hy₁ hy
      have rF := row hF.c hy'
      have rG := row hG.c hy'
      have rFy := row hF.cy hy'
      have rGy := row hG.cy hy'
      have := Slice.slice (σ := σ) (B := C * Real.exp (-y)) (B₀ := C * Real.exp (-y₁)) (M := m * J y) (f := fun t => F (y, pr t)) (g := fun t => G (y, pr t) - m * J y)
        (v := fun t => E.pot (y, pr t)) (fy := fun t => Fy (y, t)) (gy := fun t => Gy (y, t)) hσ (cp rF) ((cp rG).sub continuous_const) (cp (row (Wall.pot_cont E) hy')) rFy rGy
        (fun t ht => (hF.dyt y hy' t ht).congr_deriv (by rw [pre t (Ioo_subset_Icc_self ht)]; linear_combination (1 / 2) * eqF (y, t) ⟨hy', ht⟩))
        (fun t ht => (hG.dyt y hy' t ht).congr_deriv (by rw [pre t (Ioo_subset_Icc_self ht)]; linear_combination (1 / 2) * eqG (y, t) ⟨hy', ht⟩))
        (w1 y hy') (by
          by_cases hc : E.Integral
          · rw [intervalIntegral.integral_sub ((cp rG).intervalIntegrable _ _) intervalIntegrable_const, cg (b := fun t => G (y, t)) fun t ht => by rw [pre t ht],
              intervalIntegral.integral_const, show ∫ t in (0 : ℝ)..Real.pi, G (y, t) = J y from rfl, smul_eq_mul, sub_zero]
            linear_combination (-(Gy (y, Real.pi)) * J y) * m3 hc
          · rw [w3 hc y hy', zero_mul])
        (fun t _ => hV y hy _) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC) (hM y hy)
      rw [← esq y hy'] at this
      have cS : ContinuousOn (fun t => F (y, t) * Fy (y, t) + G (y, t) * Gy (y, t)) (Icc 0 Real.pi) := (rF.mul rFy).add (rG.mul rGy)
      have h1 : e' y = 2 * ∫ t in (0 : ℝ)..Real.pi, (F (y, pr t) * Fy (y, t) + (G (y, pr t) - m * J y) * Gy (y, t)) := by
        rw [cg (b := fun t => (F (y, t) * Fy (y, t) + G (y, t) * Gy (y, t)) - (m * J y) * Gy (y, t)) fun t ht => by rw [pre t ht]; ring,
          intervalIntegral.integral_sub (ii cS) (ii (rGy.const_mul _)), intervalIntegral.integral_const_mul]
        have h2 : D' y = 2 * ∫ t in (0 : ℝ)..Real.pi, (F (y, t) * Fy (y, t) + G (y, t) * Gy (y, t)) := by
          rw [← intervalIntegral.integral_const_mul]; exact cg fun t _ => by ring
        simp only [e', h2, J']; ring
      rw [h1, abs_mul, abs_two]
      linarith
    have ez := Slice.gron (by positivity) (fun y hy => de y (rad_up hy₁ hy)) key (fun y hy => e0 y (rad_up hy₁ hy)) elim y₁ le_rfl
    refine ⟨ez, (hM y₁ le_rfl).trans (le_of_eq ?_)⟩
    have h1 := Slice.cs (cp (row hF.c hy₁))
    have h2 := esq y₁ hy₁
    rw [ez] at h2
    have a1 : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, F (y₁, pr t) ^ 2 := intervalIntegral.integral_nonneg hp0 fun _ _ => sq_nonneg _
    have a2 : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, (G (y₁, pr t) - m * J y₁) ^ 2 := intervalIntegral.integral_nonneg hp0 fun _ _ => sq_nonneg _
    rw [show ∫ t in (0 : ℝ)..Real.pi, F (y₁, pr t) ^ 2 = 0 by linarith, mul_zero] at h1
    rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)), mul_zero]
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  obtain ⟨h1, h2⟩ := main y hy
  have h3 : m * J y = 0 := (mul_eq_zero.1 (abs_nonpos_iff.1 h2)).resolve_left hσ
  have h4 := esq y hy
  rw [h1, h3] at h4
  have a1 : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, F (y, pr t) ^ 2 := intervalIntegral.integral_nonneg hp0 fun _ _ => sq_nonneg _
  have a2 : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, (G (y, pr t) - 0) ^ 2 := intervalIntegral.integral_nonneg hp0 fun _ _ => sq_nonneg _
  have z : ∀ {g : ℝ → ℝ}, Continuous g → ∫ t in (0 : ℝ)..Real.pi, g t ^ 2 = 0 → ∀ t ∈ Icc 0 Real.pi, g t = 0 := fun {g} hg h t ht => by
    by_contra hne
    have := intervalIntegral.integral_pos hp (hg.pow 2).continuousOn (fun _ _ => sq_nonneg _) ⟨t, ht, (sq_nonneg (g t)).lt_of_ne (pow_ne_zero 2 hne).symm⟩
    exact this.ne' h
  have b1 := z (cp (row hF.c hy)) (by linarith) t ht
  have b2 := z (g := fun t => G (y, pr t) - 0) ((cp (row hG.c hy)).sub continuous_const) (by linarith) t ht
  simp only [pre t ht, sub_zero] at b1 b2
  exact ⟨b1, b2⟩

end ZeroWaves.Uniq
