/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: `V F` is integrable on bounded strips, and `F`
is the double primitive of `(σ G - V F) / 2` up to the corner.
-/
import PhaseRule.LinearTestProf

namespace PhaseRule.LinearTest

open MeasureTheory Filter Topology Set HalfStrip HalfStrip.Corner

theorem cw_mul_rpow {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2) : cw p * dist p (0, 0) ^ (1 / 2 : ℝ) ≤ (p.1 * p.2) ^ (-(3 / 4) : ℝ) := by
  have hd : dist p (0, 0) = max p.1 p.2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos h1, abs_of_pos h2]
  rw [hd]
  set d := max p.1 p.2
  have d1 : p.1 ≤ d := le_max_left _ _
  have d2 : p.2 ≤ d := le_max_right _ _
  have hd0 : 0 < d := h1.trans_le d1
  have hu : 0 < p.1 * p.2 := mul_pos h1 h2
  have hN : d ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    rcases max_choice p.1 p.2 with h | h
    · rw [show d = p.1 from h]; nlinarith
    · rw [show d = p.2 from h]; nlinarith
  have hud : p.1 * p.2 ≤ d ^ 2 := by rw [pow_two]; exact mul_le_mul d1 d2 h2.le hd0.le
  have e1 : (d ^ 2) ^ (7 / 4 : ℝ) * d ^ (1 / 2 : ℝ) = (d ^ 2) ^ 2 := by
    rw [← Real.rpow_natCast_mul hd0.le, ← Real.rpow_add hd0, ← pow_mul, ← Real.rpow_natCast]; norm_num
  have e2 : p.1 * p.2 = (p.1 * p.2) ^ (-(3 / 4) : ℝ) * (p.1 * p.2) ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_add hu]; norm_num
  have h3 : p.1 * p.2 * d ^ (1 / 2 : ℝ) ≤ (p.1 * p.2) ^ (-(3 / 4) : ℝ) * (d ^ 2) ^ 2 := by
    calc p.1 * p.2 * d ^ (1 / 2 : ℝ) = (p.1 * p.2) ^ (-(3 / 4) : ℝ) * (p.1 * p.2) ^ (7 / 4 : ℝ) * d ^ (1 / 2 : ℝ) := by rw [← e2]
      _ ≤ (p.1 * p.2) ^ (-(3 / 4) : ℝ) * (d ^ 2) ^ (7 / 4 : ℝ) * d ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by rw [mul_assoc, e1]
  rw [cw, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact h3.trans (by gcongr)

variable {m n lam c : ℝ} {F G Fs Gs : ℝ × ℝ → ℝ} {σ : ℝ} {closed : Prop}

/-- Near a corner: the product with a function of the size `r^(1/2)`. -/
theorem near_bound (m n lam c : ℝ) {C : ℝ} (hC : 0 ≤ C) : ∃ D, 0 ≤ D ∧ ∀ p ∈ box 1 1, ∀ x : ℝ, |x| ≤ C * dist p (0, 0) ^ (1 / 2 : ℝ) →
    |potential m n lam c p * x| ≤ D * ((p.1 * p.2) ^ (-(3 / 4) : ℝ) + 1) := by
  obtain ⟨C₁, hC1, h1⟩ := Corner.potential_bound m n lam c
  refine ⟨2 * C₁ * C + 2 * |4 * m ^ 2 - 1| * C, by positivity, fun p hp x hx => ?_⟩
  have hd1 : dist p (0, 0) ≤ 1 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hp.1.1, abs_of_pos hp.2.1]
    exact max_le hp.1.2 hp.2.2
  have hr1 : dist p (0, 0) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one dist_nonneg hd1 (by norm_num)
  have hcw := cw_nonneg hp.1.1.le hp.2.1.le
  have hV : |potential m n lam c p| ≤ 2 * C₁ + 2 * |4 * m ^ 2 - 1| * cw p := by
    have h2 := h1 p hp
    have h3 : potential m n lam c p = 2 * (potential m n lam c p / 2 + (4 * m ^ 2 - 1) * cw p) - 2 * (4 * m ^ 2 - 1) * cw p := by ring
    rw [h3]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_two]; linarith
    · rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hcw]
  have h4 := cw_mul_rpow hp.1.1 hp.2.1
  have h5 : 0 ≤ (p.1 * p.2) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (mul_nonneg hp.1.1.le hp.2.1.le) _
  rw [abs_mul]
  calc |potential m n lam c p| * |x| ≤ (2 * C₁ + 2 * |4 * m ^ 2 - 1| * cw p) * (C * dist p (0, 0) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hV hx (abs_nonneg _) (by positivity)
    _ = 2 * C₁ * C * dist p (0, 0) ^ (1 / 2 : ℝ) + 2 * |4 * m ^ 2 - 1| * C * (cw p * dist p (0, 0) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 2 * C₁ * C * 1 + 2 * |4 * m ^ 2 - 1| * C * (p.1 * p.2) ^ (-(3 / 4) : ℝ) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC1) hC) h5,
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg (4 * m ^ 2 - 1))) hC) zero_le_one]

theorem integrableOn_reflected (S : ℝ) : IntegrableOn (fun p : ℝ × ℝ => (p.1 * (Real.pi - p.2)) ^ (-(3 / 4) : ℝ)) (box S Real.pi) := by
  have hpi := Real.pi_pos.le
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) (Ioc 0 S) := by
    rcases le_total 0 S with h | h
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    · rw [Ioc_eq_empty_of_le h]; exact integrableOn_empty
  have h2 : IntegrableOn (fun x : ℝ => (Real.pi - x) ^ (-(3 / 4) : ℝ)) (Ioc 0 Real.pi) := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).1 ?_
    have h3 : IntervalIntegrable (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) volume 0 Real.pi := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa using (h3.comp_sub_left Real.pi).symm
  have h3 : Integrable (fun p : ℝ × ℝ => p.1 ^ (-(3 / 4) : ℝ) * (Real.pi - p.2) ^ (-(3 / 4) : ℝ)) (volume.restrict (box S Real.pi)) := by
    rw [restrict_box_eq]; exact h1.mul_prod h2
  refine h3.congr ((ae_restrict_mem (measurableSet_box S Real.pi)).mono fun p hp => ?_)
  exact (Real.mul_rpow hp.1.1.le (sub_nonneg.2 hp.2.2)).symm

namespace Prof

variable (P : Prof (potential m n lam c) σ closed F G Fs Gs)
include P

theorem vf_bound (S : ℝ) : ∃ D, 0 ≤ D ∧ ∀ p ∈ box S Real.pi, |potential m n lam c p * F p| ≤
    D * ((p.1 * p.2) ^ (-(3 / 4) : ℝ) + (p.1 * (Real.pi - p.2)) ^ (-(3 / 4) : ℝ) + 1) := by
  obtain ⟨C, r, hC, hr, hr1, h⟩ := P.corner
  obtain ⟨D₁, hD1, h1⟩ := near_bound m n lam c hC
  obtain ⟨D₂, hD2, h2⟩ := near_bound n m (-lam) c hC
  obtain ⟨D₃, hD3, h3⟩ := exists_potential_bound m n lam c S hr
  obtain ⟨C₄, hC4, h4⟩ := P.bound
  refine ⟨D₁ + D₂ + D₃ * C₄, by positivity, fun p hp => ?_⟩
  have hpD := box_sub S hp
  have x1 : 0 ≤ (p.1 * p.2) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (mul_nonneg hp.1.1.le hp.2.1.le) _
  have x2 : 0 ≤ (p.1 * (Real.pi - p.2)) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (mul_nonneg hp.1.1.le (sub_nonneg.2 hp.2.2)) _
  have x3 : 0 ≤ D₃ * C₄ := mul_nonneg hD3 hC4
  generalize hA : (p.1 * p.2) ^ (-(3 / 4) : ℝ) = A at *
  generalize hB : (p.1 * (Real.pi - p.2)) ^ (-(3 / 4) : ℝ) = B at *
  have y1 := mul_nonneg hD1 x1
  have y2 := mul_nonneg hD1 x2
  have y3 := mul_nonneg hD2 x1
  have y4 := mul_nonneg hD2 x2
  have y5 := mul_nonneg x3 x1
  have y6 := mul_nonneg x3 x2
  by_cases c1 : dist p (0, 0) ≤ r
  · have h5 := c1.trans hr1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hp.1.1, abs_of_pos hp.2.1] at h5
    have h6 := h1 p ⟨⟨hp.1.1, (le_max_left _ _).trans h5⟩, hp.2.1, (le_max_right _ _).trans h5⟩ (F p) ((h p hpD).1 c1).1
    rw [hA] at h6
    nlinarith
  by_cases c2 : dist p (0, Real.pi) ≤ r
  · by_cases hpp : p.2 = Real.pi
    · have : potential m n lam c p = 0 := by simp [potential, hpp]
      rw [this, zero_mul, abs_zero]; nlinarith
    have hlt : 0 < Real.pi - p.2 := sub_pos.2 (lt_of_le_of_ne hp.2.2 hpp)
    have h5 := c2.trans hr1
    rw [← dist_flip_zero, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h5
    simp only [Corner.flip, abs_of_pos hp.1.1, abs_of_pos hlt] at h5
    have h6 := h2 (Corner.flip p) ⟨⟨hp.1.1, (le_max_left _ _).trans h5⟩, hlt, (le_max_right _ _).trans h5⟩ (F p)
      (by rw [dist_flip_zero]; exact ((h p hpD).2 c2).1)
    rw [potential_flip, Corner.flip_flip, neg_mul, abs_neg] at h6
    simp only [Corner.flip, hB] at h6
    nlinarith
  · have h5 := h3 p ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2.1.le, hp.2.2⟩ (lt_of_not_ge c1).le (lt_of_not_ge c2).le
    have h6 : |F p| ≤ C₄ := (h4 p hpD).1.trans (mul_le_of_le_one_right hC4 (Real.exp_le_one_iff.2 (by linarith [hp.1.1])))
    rw [abs_mul]
    have h7 := mul_le_mul h5 h6 (abs_nonneg _) hD3
    nlinarith

/-- The right side of the equation for `F` is integrable on bounded strips. -/
theorem integrable_rhs (S : ℝ) : IntegrableOn (fun p => σ * G p - potential m n lam c p * F p) (box S Real.pi) := by
  obtain ⟨D, hD, h⟩ := P.vf_bound S
  obtain ⟨C, hC, h'⟩ := P.bound
  have hF : AEStronglyMeasurable F (volume.restrict (box S Real.pi)) := (P.cF.mono (box_sub S)).aestronglyMeasurable (measurableSet_box _ _)
  have hG : AEStronglyMeasurable G (volume.restrict (box S Real.pi)) := (P.cG.mono (box_sub S)).aestronglyMeasurable (measurableSet_box _ _)
  have hc : ∀ a : ℝ, IntegrableOn (fun _ : ℝ × ℝ => a) (box S Real.pi) := fun a => integrableOn_const (volume_box_lt_top _ _).ne
  refine Integrable.sub (Integrable.const_mul ?_ σ) ?_
  · refine (hc C).mono' hG ?_
    filter_upwards [ae_restrict_mem (measurableSet_box S Real.pi)] with p hp
    exact (h' p (box_sub S hp)).2.trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (by linarith [hp.1.1])))
  · refine ((((integrableOn_rpow_mul (a := -(3 / 4)) (by norm_num) S Real.pi).add (integrableOn_reflected S)).add (hc 1)).const_mul D).mono'
      ((measurable_potential m n lam c).aestronglyMeasurable.mul hF) ?_
    filter_upwards [ae_restrict_mem (measurableSet_box S Real.pi)] with p hp
    exact h p hp

end Prof

end PhaseRule.LinearTest
