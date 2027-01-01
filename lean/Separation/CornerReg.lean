/-
The forward half of "Completeness of Separation", the corners: the regular solution with a linear bound, and a second solution.
-/
import PhaseRule.LinearTestSize
import Separation.Ext

namespace Separation.CornerZ

open Complex Filter Topology Set Metric PhaseRule PhaseRule.LinearTest

variable {m : ℝ}

/-- The regular solution at the corner `w = 0`; the proof is that of `PhaseRule.LinearTest.exists_corner`, with one more bound. -/
theorem exists_corner (hm : 0 ≤ m) (n lam ρ : ℝ) (E : ℂ) : ∃ (Y h : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
    Sol Om (fun w => coeff m n lam ρ w + E) Y ∧ (∀ w ∉ Om, Y w = 0) ∧ (∀ w ∈ Om, ‖w‖ < δ → Y w = w ^ (1 / 2 + m : ℂ) * h w) ∧
    (∀ w : ℂ, ‖w‖ < δ → ‖h w - 1‖ ≤ 1 / 2) ∧ (∃ L, 0 ≤ L ∧ ∀ w : ℂ, ‖w‖ < δ → ‖h w - 1‖ ≤ L * ‖w‖) ∧ ∀ w ∈ Lo, Y (-w) = exp (Real.pi * I * (1 / 2 + m)) * Y w := by
  obtain ⟨R, hR, r, hr, hre, hrc⟩ := coeff_split m n lam ρ E
  obtain ⟨δ₁, hδ1, hδR, h, h', h'', a0, a1, a2, a3, a4⟩ := exists_regular hR hm hr hre
  have hcont : ContinuousAt h 0 := (a2 0 (mem_ball_self hδ1)).continuousAt
  obtain ⟨δ₂, hδ2, a5⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  obtain ⟨L₀, hL0, a6⟩ := (a2 0 (mem_ball_self hδ1)).isBigO_sub.exists_pos
  obtain ⟨δ₃, hδ3, a7⟩ := Metric.eventually_nhds_iff.1 a6.bound
  set δ := min (min δ₁ (min δ₂ δ₃)) 1 with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ1 (lt_min hδ2 hδ3)) one_pos
  have l1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : δ ≤ δ₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l2' : δ ≤ δ₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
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
  refine ⟨Y, h, δ, hδ, l3, c1, c3, hY1, fun w hw => ?_, ⟨L₀, hL0.le, fun w hw => ?_⟩, ?_⟩
  · have := a5 (x := w) (by rw [dist_zero_right]; exact hw.trans_le l2)
    rw [a0, dist_eq_norm] at this
    exact this.le
  · have := a7 (y := w) (by rw [dist_zero_right]; exact hw.trans_le l2')
    rwa [a0, sub_zero] at this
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

/-- A basis of solutions with prescribed values at `1`. -/
theorem exists_sol (m n lam ρ : ℝ) (E x y : ℂ) : ∃ Z, Sol Om (fun w => coeff m n lam ρ w + E) Z ∧ (∀ w ∉ Om, Z w = 0) ∧ Z 1 = x ∧ deriv Z 1 = y := by
  have hq := differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)
  have h1 : (1 : ℂ) ∈ Rp := by simp [Rp]
  obtain ⟨z, b1, b2, b3, b4⟩ := ode_exists isOpen_Rp convex_Rp (hq.mono Rp_sub) h1 x y
  obtain ⟨Z, c1, c2, c3⟩ := exists_extension hq ⟨b1, b2⟩
  exact ⟨Z, c1, c3, by rw [c2 h1, b3], by rw [deriv_eqOn isOpen_Rp c2 h1, b4]⟩

/-- Bases exist. -/
theorem exists_bas (m n lam ρ : ℝ) (E : ℂ) : ∃ F, Ext.Basis m n lam ρ E F := by
  obtain ⟨Z, a1, a2, a3, a4⟩ := exists_sol m n lam ρ E 1 0
  obtain ⟨W, b1, b2, b3, b4⟩ := exists_sol m n lam ρ E 0 1
  refine ⟨![Z, W], ⟨fun a => ?_, fun a => ?_, fun w hw => ?_⟩⟩
  · fin_cases a
    exacts [a1, b1]
  · fin_cases a
    exacts [a2, b2]
  · have h := a1.wr_const b1 isOpen_Om preconnected_Om hw Ext.one_mem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h]; unfold LinearTest.wr; rw [a3, a4, b3, b4]; simp

/-- The second solution, with Wronskian one. -/
theorem exists_second {n lam ρ : ℝ} {E : ℂ} {Y : ℂ → ℂ} (hY : Sol Om (fun w => coeff m n lam ρ w + E) Y) {w₀ : ℂ} (h0 : w₀ ∈ Om) (hne : Y w₀ ≠ 0) :
    ∃ Z, Sol Om (fun w => coeff m n lam ρ w + E) Z ∧ ∀ w ∈ Om, wr Y Z w = 1 := by
  obtain ⟨F, hF⟩ := exists_bas m n lam ρ E
  by_cases h : wr Y (F 0) w₀ = 0
  · by_cases h' : wr Y (F 1) w₀ = 0
    · refine absurd (mul_eq_zero.1 ?_) (not_or.2 ⟨hne, hF.wr w₀ h0⟩)
      unfold LinearTest.wr at *
      linear_combination F 0 w₀ * h' - F 1 w₀ * h
    · refine ⟨_, (hF.sol 1).comb (hF.sol 1) isOpen_Om (wr Y (F 1) w₀)⁻¹ 0, fun w hw => ?_⟩
      have h2 := hY.wr_const (hF.sol 1) isOpen_Om preconnected_Om hw h0
      rw [wr_comb (a := 1) (b := 0) (a' := 0) (b' := (wr Y (F 1) w₀)⁻¹) hY (hF.sol 1) isOpen_Om (fun w _ => by ring) (fun w _ => by ring) hw, h2]
      field_simp; ring
  · refine ⟨_, (hF.sol 0).comb (hF.sol 0) isOpen_Om (wr Y (F 0) w₀)⁻¹ 0, fun w hw => ?_⟩
    have h2 := hY.wr_const (hF.sol 0) isOpen_Om preconnected_Om hw h0
    rw [wr_comb (a := 1) (b := 0) (a' := 0) (b' := (wr Y (F 0) w₀)⁻¹) hY (hF.sol 0) isOpen_Om (fun w _ => by ring) (fun w _ => by ring) hw, h2]
    field_simp; ring

end Separation.CornerZ
