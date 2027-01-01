/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: the coefficient at the corner `w = 0` and the
regular solution `w^(1/2+m) h(w)` there, with its half-turn.
-/
import PhaseRule.LinearTestDom
import PhaseRule.LinearTestFrob

namespace PhaseRule.LinearTest

open Complex Filter Topology Set Metric

/-- An even function that vanishes at zero is `w²` times an even function. -/
theorem even_div {φ : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hφ : DifferentiableOn ℂ φ (ball 0 R)) (he : ∀ w, φ (-w) = φ w) (h0 : φ 0 = 0) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 R) ∧ (∀ w, ψ (-w) = ψ w) ∧ ∀ w, φ w = w ^ 2 * ψ w := by
  have hb := ball_mem_nhds (0 : ℂ) hR
  have h1 : deriv φ 0 = 0 := by
    have h2 := deriv_comp_neg φ (0 : ℂ)
    simp only [he, neg_zero] at h2
    exact self_eq_neg.1 h2
  have h2 : ∀ w, φ w = w ^ 2 * dslope (dslope φ 0) 0 w := fun w => by
    have h3 := sub_smul_dslope φ 0 w
    have h4 := sub_smul_dslope (dslope φ 0) 0 w
    rw [dslope_same, h1] at h4
    simp only [sub_zero, smul_eq_mul, h0] at h3 h4
    rw [← h3, ← h4]; ring
  refine ⟨_, (Complex.differentiableOn_dslope hb).2 ((Complex.differentiableOn_dslope hb).2 hφ), fun w => ?_, h2⟩
  by_cases hw : w = 0
  · rw [hw, neg_zero]
  · refine mul_left_cancel₀ (pow_ne_zero 2 hw) ?_
    rw [← h2, ← he, h2, neg_sq]

variable {m n lam ρ : ℝ} {E : ℂ}

/-- The coefficient at the corner: the pole `(m² - 1/4)/w²` and an even holomorphic function. -/
theorem coeff_split (m n lam ρ : ℝ) (E : ℂ) : ∃ R > 0, ∃ r : ℂ → ℂ, DifferentiableOn ℂ r (ball 0 R) ∧ (∀ w, r (-w) = r w) ∧
    ∀ w ∈ ball (0 : ℂ) R, w ≠ 0 → coeff m n lam ρ w + E = r w + ((m : ℂ) ^ 2 - 1 / 4) / w ^ 2 := by
  let s : ℂ → ℂ := dslope sinh 0
  have hs : Differentiable ℂ s := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 differentiable_sinh.differentiableOn)
  have hs0 : s 0 = 1 := by simp only [s, dslope_same]; simp
  have hsw : ∀ w, sinh w = w * s w := fun w => by simpa using (sub_smul_dslope sinh 0 w).symm
  have hse : ∀ w, s (-w) = s w := fun w => by
    by_cases hw : w = 0
    · rw [hw, neg_zero]
    · refine mul_left_cancel₀ (neg_ne_zero.2 hw) ?_
      rw [← hsw, sinh_neg, hsw]; ring
  let u : ℂ → ℂ := fun w => s (w / 2) ^ 2
  have hu : Differentiable ℂ u := (hs.comp (differentiable_id.div_const 2)).pow 2
  have hu0 : u 0 = 1 := by simp [u, hs0]
  have hue : ∀ w, u (-w) = u w := fun w => by simp only [u, neg_div, hse]
  have hcu : ∀ w, cosh w - 1 = w ^ 2 / 2 * u w := fun w => by
    have h1 := cosh_two_mul (w / 2)
    have h2 := cosh_sq (w / 2)
    rw [mul_div_cancel₀ w two_ne_zero, h2, hsw] at h1
    rw [h1]; simp only [u]; ring
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), u w ≠ 0 ∧ cosh w + 1 ≠ 0 :=
    (hu.continuous.continuousAt.eventually_ne (by rw [hu0]; exact one_ne_zero)).and
      ((continuous_cosh.add continuous_const).continuousAt.eventually_ne (by simp))
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨ψ, h1, h2, h3⟩ := even_div (φ := fun w => (u w)⁻¹ - 1) hR
    (fun w hw => ((hu w).inv (hball w hw).1).sub_const 1 |>.differentiableWithinAt) (fun w => by simp only [hue]) (by simp [hu0])
  refine ⟨R, hR, fun w => (lam * ρ * cosh w + ρ ^ 2 * cosh w ^ 2 / 2 - (4 * n ^ 2 - 1) / (cosh w + 1)) / 8 + ((m : ℂ) ^ 2 - 1 / 4) * ψ w + E,
    ?_, fun w => by simp only [cosh_neg, h2], fun w hw h0 => ?_⟩
  · refine DifferentiableOn.add_const (c := E) (DifferentiableOn.add (fun w hw => ?_) (h1.const_mul _))
    have h4 := (hball w hw).2
    have h5 : DifferentiableAt ℂ (fun w : ℂ => cosh w) w := differentiable_cosh w
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
  · have h4 := (hball w hw).1
    have h5 := h3 w
    have h6 : ψ w = ((u w)⁻¹ - 1) / w ^ 2 := by rw [h5]; field_simp
    simp only [coeff]
    rw [hcu, h6]
    have h7 := (hball w hw).2
    field_simp
    ring

/-- The half-turn of a power. -/
theorem neg_cpow {w a : ℂ} (hw : w.im < 0) : (-w) ^ a = exp (Real.pi * I * a) * w ^ a := by
  have h0 : w ≠ 0 := fun h => by simp [h] at hw
  rw [cpow_def_of_ne_zero (neg_ne_zero.2 h0), cpow_def_of_ne_zero h0, ← exp_add]
  congr 1
  rw [Complex.log, Complex.log, arg_neg_eq_arg_add_pi_of_im_neg hw, norm_neg]
  push_cast
  ring

theorem slit_of_Om {w : ℂ} (hw : w ∈ Om) : w ∈ slitPlane := by
  rcases hw with h | h | h
  · exact Or.inl h
  · exact Or.inr h.1.ne'
  · exact Or.inr h.2.ne

theorem Om_of_slit {w : ℂ} (hw : w ∈ slitPlane) (h1 : ‖w‖ < 1) : w ∈ Om := by
  have h2 := abs_lt.1 ((abs_im_le_norm w).trans_lt h1)
  have h3 := Real.pi_gt_three
  rcases hw with h | h
  · exact Or.inl h
  · rcases lt_or_gt_of_ne h with h | h
    · exact Or.inr (Or.inr ⟨by linarith [h2.1], h⟩)
    · exact Or.inr (Or.inl ⟨h, by linarith [h2.2]⟩)

/-- The regular solution at the corner `w = 0`. -/
theorem exists_corner (hm : 0 ≤ m) (n lam ρ : ℝ) (E : ℂ) : ∃ (Y h : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
    Sol Om (fun w => coeff m n lam ρ w + E) Y ∧ (∀ w ∉ Om, Y w = 0) ∧ (∀ w ∈ Om, ‖w‖ < δ → Y w = w ^ (1 / 2 + m : ℂ) * h w) ∧
    (∀ w : ℂ, ‖w‖ < δ → ‖h w - 1‖ ≤ 1 / 2) ∧ ∀ w ∈ Lo, Y (-w) = exp (Real.pi * I * (1 / 2 + m)) * Y w := by
  obtain ⟨R, hR, r, hr, hre, hrc⟩ := coeff_split m n lam ρ E
  obtain ⟨δ₁, hδ1, hδR, h, h', h'', a0, a1, a2, a3, a4⟩ := exists_regular hR hm hr hre
  have hcont : ContinuousAt h 0 := (a2 0 (mem_ball_self hδ1)).continuousAt
  obtain ⟨δ₂, hδ2, a5⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  set δ := min (min δ₁ δ₂) 1 with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ1 hδ2) one_pos
  have l1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : δ ≤ 1 := min_le_right _ _
  set a : ℂ := 1 / 2 + m with ha
  let D : Set ℂ := slitPlane ∩ ball 0 δ
  have hDo : IsOpen D := isOpen_slitPlane.inter isOpen_ball
  have hDs : D ⊆ Om := fun w hw => Om_of_slit hw.1 ((mem_ball_zero_iff.1 hw.2).trans_le l3)
  let Y₀ : ℂ → ℂ := fun w => w ^ a * h w
  have hY₀ : Sol D (fun w => coeff m n lam ρ w + E) Y₀ := by
    have hp : ∀ w ∈ D, HasDerivAt (fun w : ℂ => w ^ a) (w ^ a * (a / w)) w := fun w hw => by
      have h0 := slitPlane_ne_zero hw.1
      have h1 := (hasDerivAt_id' w).cpow_const (c := a) hw.1
      rw [cpow_sub _ _ h0, cpow_one, mul_one] at h1
      convert h1 using 1; field_simp
    refine Sol.of_hasDerivAt hDo (f' := fun w => w ^ a * (a / w * h w + h' w)) (fun w hw => ?_) fun w hw => ?_
    · convert (hp w hw).mul (a2 w (ball_subset_ball l1 hw.2)) using 1; ring
    · have h0 := slitPlane_ne_zero hw.1
      have h1 : HasDerivAt (fun w : ℂ => a / w) (-a / w ^ 2) w := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv h0).const_mul a
      have h2 : HasDerivAt (fun w => a / w * h w + h' w) (-a / w ^ 2 * h w + a / w * h' w + h'' w) w :=
        (h1.mul (a2 w (ball_subset_ball l1 hw.2))).add (a3 w (ball_subset_ball l1 hw.2))
      refine ((hp w hw).mul h2).congr_deriv ?_
      rw [hrc w (ball_subset_ball (l1.trans hδR) hw.2) h0]
      have h4 := a4 w (ball_subset_ball l1 hw.2)
      simp only [Y₀]
      generalize w ^ a = P
      have h5 : h'' w = (w ^ 2 * (r w * h w) - (1 + 2 * m) * w * h' w) / w ^ 2 := by rw [← h4]; field_simp; ring
      rw [h5, ha]
      field_simp
      ring
  have hw0 : ((δ / 2 : ℝ) : ℂ) ∈ D := ⟨ofReal_mem_slitPlane.2 (by positivity), by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]; linarith⟩
  have hw0' : ((δ / 2 : ℝ) : ℂ) ∈ Rp := by simp only [Rp, mem_ofPred_eq, ofReal_re]; positivity
  have hDc : IsPreconnected D := by
    refine (StarConvex.isPathConnected ((starConvex_ofReal_slitPlane (x := δ / 2) (by positivity)).inter
      ((convex_ball (0 : ℂ) δ).starConvex hw0.2)) hw0).isConnected.isPreconnected
  have hq := differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)
  obtain ⟨y, b1, b2, b3, b4⟩ := ode_exists isOpen_Rp convex_Rp (hq.mono Rp_sub) hw0' (Y₀ ((δ / 2 : ℝ) : ℂ)) (deriv Y₀ ((δ / 2 : ℝ) : ℂ))
  obtain ⟨Y, c1, c2, c3⟩ := exists_extension hq ⟨b1, b2⟩
  have hYY : EqOn Y Y₀ D := (c1.mono hDs).eqOn hY₀ hDo hDc (hq.mono hDs) hw0 (by rw [c2 hw0', b3])
    (by rw [deriv_eqOn isOpen_Rp c2 hw0', b4])
  have hY1 : ∀ w ∈ Om, ‖w‖ < δ → Y w = w ^ a * h w := fun w hw h => hYY ⟨slit_of_Om hw, mem_ball_zero_iff.2 h⟩
  refine ⟨Y, h, δ, hδ, l3, c1, c3, hY1, fun w hw => ?_, ?_⟩
  · have := a5 (x := w) (by rw [dist_zero_right]; exact hw.trans_le l2)
    rw [a0, dist_eq_norm] at this
    exact this.le
  · have n1 : Sol Lo (fun w => coeff m n lam ρ w + E) (fun w => Y (-w)) := by
      refine (c1.neg.mono fun w hw => ?_).congr_coeff fun w _ => by rw [coeff_neg]
      exact Or.inr (Or.inl (show 0 < (-w).im ∧ (-w).im < Real.pi by rw [neg_im]; exact ⟨by linarith [hw.2], by linarith [hw.1]⟩))
    have n2 := (c1.mono Lo_sub).comb (c1.mono Lo_sub) isOpen_Lo (exp (Real.pi * I * a)) 0
    have n3 := n1.eqOn_of_open n2 isOpen_Lo convex_Lo.isPreconnected (hq.mono Lo_sub) (Ω' := Lo ∩ ball 0 δ) (isOpen_Lo.inter isOpen_ball)
      inter_subset_left ⟨-((δ / 2 : ℝ) : ℂ) * I, by
        constructor
        · have := Real.pi_gt_three
          simp only [Lo, mem_ofPred_eq]; simp; constructor <;> linarith
        · rw [mem_ball_zero_iff, norm_mul, norm_neg, norm_I, Complex.norm_of_nonneg (by positivity)]; linarith⟩ (fun w hw => by
        have k1 : ‖w‖ < δ := mem_ball_zero_iff.1 hw.2
        have k2 : -w ∈ Om := Or.inr (Or.inl (show 0 < (-w).im ∧ (-w).im < Real.pi by
          rw [neg_im]; exact ⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩))
        simp only
        rw [hY1 _ k2 (by rwa [norm_neg]), hY1 w (Lo_sub hw.1) k1, a1, neg_cpow hw.1.2]
        ring)
    intro w hw
    simpa using n3 hw

end PhaseRule.LinearTest
