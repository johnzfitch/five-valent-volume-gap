/-
For Theorem 3.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): a function on the half-plane with both strips that is odd under the half-turn at
the corner `0`, periodic, and small at both corners has the mean zero over a period.
-/
import PhaseRule.LinearTest

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.LinearTest

/-- A holomorphic function on `Om` has a primitive. -/
theorem exists_prim {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D Om) : ∃ Φ : ℂ → ℂ, ∀ w ∈ Om, HasDerivAt Φ (D w) w := by
  have hcR : Convex ℝ Rp := convex_halfSpace_re_gt 0
  obtain ⟨R, -, hR⟩ := PhaseRule.OdeAux.exists_primitive isOpen_Rp hcR (hD.mono Rp_sub) 1
  have glue : ∀ (S : Set ℂ), IsOpen S → Convex ℝ S → S ⊆ Om → (Rp ∩ S).Nonempty → ∃ U : ℂ → ℂ, (∀ w ∈ S, HasDerivAt U (D w) w) ∧ EqOn U R (Rp ∩ S) := by
    intro S hS hc hSO ⟨w₀, h0⟩
    obtain ⟨U, -, hU⟩ := PhaseRule.OdeAux.exists_primitive hS hc (hD.mono hSO) w₀
    refine ⟨fun w => U w + (R w₀ - U w₀), fun w hw => (hU w hw).add_const _, fun w hw => ?_⟩
    have h1 := (hcR.inter hc).isPreconnected
    have h2 : EqOn (fun w => U w - R w) (fun _ => U w₀ - R w₀) (Rp ∩ S) := by
      refine (isOpen_Rp.inter hS).eqOn_of_deriv_eq h1 (fun w hw => ((hU w hw.2).sub (hR w hw.1)).differentiableAt.differentiableWithinAt)
        (differentiableOn_const _) (fun w hw => ?_) h0 rfl
      exact (((hU w hw.2).sub (hR w hw.1)).deriv.trans (sub_self _)).trans (deriv_const _ _).symm
    have h3 := h2 hw
    simp only at h3 ⊢
    linear_combination h3
  obtain ⟨U, hU, eU⟩ := glue Up isOpen_Up convex_Up Up_sub ⟨_, up_pt⟩
  obtain ⟨L, hL, eL⟩ := glue Lo isOpen_Lo convex_Lo Lo_sub ⟨_, lo_pt⟩
  classical
  let Φ : ℂ → ℂ := fun w => if 0 < w.re then R w else if 0 < w.im then U w else L w
  have e1 : EqOn Φ R Rp := fun w hw => ite_eq_left hw
  have e2 : EqOn Φ U Up := fun w hw => by
    by_cases h : 0 < w.re
    · exact (ite_eq_left h).trans (eU ⟨h, hw⟩).symm
    · exact (ite_eq_right h).trans (ite_eq_left hw.1)
  have e3 : EqOn Φ L Lo := fun w hw => by
    by_cases h : 0 < w.re
    · exact (ite_eq_left h).trans (eL ⟨h, hw⟩).symm
    · exact (ite_eq_right h).trans (ite_eq_right (not_lt.2 hw.2.le))
  refine ⟨Φ, fun w hw => ?_⟩
  rcases hw with hw | hw | hw
  · exact (hR w hw).congr_of_eventuallyEq (e1.eventuallyEq_of_mem (isOpen_Rp.mem_nhds hw))
  · exact (hU w hw).congr_of_eventuallyEq (e2.eventuallyEq_of_mem (isOpen_Up.mem_nhds hw))
  · exact (hL w hw).congr_of_eventuallyEq (e3.eventuallyEq_of_mem (isOpen_Lo.mem_nhds hw))

/-- Smallness at the corner, from the side of the half-plane. -/
def Small (D : ℂ → ℂ) : Prop := ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ η → ‖D w‖ ≤ C * ‖w‖ ^ (1 / 2 : ℝ)

/-- The primitive is continuous along small half-circles. -/
theorem arc_limit {Φ D : ℂ → ℂ} (h : ∀ w ∈ Om, HasDerivAt Φ (D w) w) (hs : Small D) :
    Tendsto (fun ε : ℝ => Φ (ε * I) - Φ (-(ε * I))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, η, hC, hη, hb⟩ := hs
  have hlim : Tendsto (fun ε : ℝ => C * ε ^ (1 / 2 : ℝ) * ε * Real.pi) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => C * ε ^ (1 / 2 : ℝ) * ε * Real.pi) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ (1 / 2 : ℝ) * 0 * Real.pi)) := by
      refine ((tendsto_const_nhds.mul ?_).mul tendsto_id).mul_const _
      exact (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη one_pos)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hγ : ∀ θ : ℝ, ‖(ε : ℂ) * exp (θ * I)‖ = ε := fun θ => by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hε0.le]
  have hre : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), 0 ≤ ((ε : ℂ) * exp (θ * I)).re := fun θ hθ => by
    rw [re_ofReal_mul, exp_ofReal_mul_I_re]; exact mul_nonneg hε0.le (Real.cos_nonneg_of_mem_Icc hθ)
  have hne : ∀ θ : ℝ, (ε : ℂ) * exp (θ * I) ≠ 0 := fun θ => mul_ne_zero (ofReal_ne_zero.2 hε0.ne') (exp_ne_zero _)
  have hmem : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), (ε : ℂ) * exp (θ * I) ∈ Om := fun θ hθ =>
    half_mem (hre θ hθ) (hne θ) (by rw [hγ]; exact hε.2.trans_le (min_le_right _ _))
  have hd : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), HasDerivWithinAt (fun θ : ℝ => Φ (ε * exp (θ * I)))
      (D (ε * exp (θ * I)) * (ε * (exp (θ * I) * I))) (Icc (-(Real.pi / 2)) (Real.pi / 2)) θ := fun θ hθ => by
    have h1 : HasDerivAt (fun θ : ℝ => (ε : ℂ) * exp (θ * I)) (ε * (exp (θ * I) * I)) θ := by
      have h2 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) (1 * I) θ := (ofRealCLM.hasDerivAt (x := θ)).mul_const I
      simpa using h2.cexp.const_mul (ε : ℂ)
    exact ((h _ (hmem θ hθ)).comp θ h1).hasDerivWithinAt
  have h5 := (convex_Icc (-(Real.pi / 2)) (Real.pi / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C * ε ^ (1 / 2 : ℝ) * ε) hd (fun θ hθ => by
    have h3 := hb _ (hre θ hθ) (hne θ) (by rw [hγ]; exact hε.2.le.trans (min_le_left _ _))
    rw [hγ] at h3
    rw [norm_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_I, norm_real, Real.norm_of_nonneg hε0.le, mul_one, mul_one]
    exact mul_le_mul_of_nonneg_right h3 hε0.le) (left_mem_Icc.2 (by linarith [Real.pi_pos])) (right_mem_Icc.2 (by linarith [Real.pi_pos]))
  have e1 : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  have e2 : exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
    rw [ofReal_neg, neg_mul, exp_neg, e1, inv_I]
  rw [e1, e2, sub_neg_eq_add, Real.norm_of_nonneg (by linarith [Real.pi_pos]), add_halves, mul_neg] at h5
  exact h5

/-- **The mean over a period vanishes.** `D'` is the function in the coordinate of the second corner. -/
theorem period_zero {D D' : ℂ → ℂ} (hD : DifferentiableOn ℂ D Om) (hD' : DifferentiableOn ℂ D' Om) (hodd : ∀ w ∈ Lo, D (-w) = -D w)
    (h1 : ∀ w ∈ Rp ∪ Lo, D' w = D (w + Real.pi * I)) (h2 : ∀ w ∈ Rp ∪ Up, D' w = D (w - Real.pi * I)) (hs : Small D) (hs' : Small D') :
    ∃ Φ : ℂ → ℂ, (∀ w ∈ Rp, HasDerivAt Φ (D w) w) ∧ ∀ w ∈ Rp, Φ (w + 2 * Real.pi * I) = Φ w := by
  obtain ⟨Φ, hΦ⟩ := exists_prim hD
  obtain ⟨Ψ, hΨ⟩ := exists_prim hD'
  have hpi := Real.pi_pos
  -- two functions with the same derivative on a convex open set
  have key : ∀ (S : Set ℂ) (A B d : ℂ → ℂ), IsOpen S → Convex ℝ S → (∀ w ∈ S, HasDerivAt A (d w) w) → (∀ w ∈ S, HasDerivAt B (d w) w) →
      ∃ c, ∀ w ∈ S, A w = B w + c := by
    intro S A B d hS hc hA hB
    rcases S.eq_empty_or_nonempty with rfl | ⟨w₀, h0⟩
    · exact ⟨0, fun w hw => hw.elim⟩
    refine ⟨A w₀ - B w₀, fun w hw => ?_⟩
    have h3 : EqOn (fun w => A w - B w) (fun _ => A w₀ - B w₀) S := by
      refine hS.eqOn_of_deriv_eq hc.isPreconnected (fun w hw => ((hA w hw).sub (hB w hw)).differentiableAt.differentiableWithinAt)
        (differentiableOn_const _) (fun w hw => ?_) h0 rfl
      exact (((hA w hw).sub (hB w hw)).deriv.trans (sub_self _)).trans (deriv_const _ _).symm
    have h4 := h3 hw
    simp only at h4
    linear_combination h4
  have hcR : Convex ℝ Rp := convex_halfSpace_re_gt 0
  have shift : ∀ (c w : ℂ), w + c ∈ Om → HasDerivAt (fun w => Φ (w + c)) (D (w + c)) w := fun c w hw => (hΦ _ hw).comp_add_const w c
  -- the half-turn at the first corner
  obtain ⟨c₀, h3⟩ := key Lo (fun w => Φ (-w)) Φ D isOpen_Lo convex_Lo (fun w hw => by
    have h4 := (hΦ _ (Up_sub (neg_mem_Up hw))).scomp w (hasDerivAt_neg w)
    simpa [hodd w hw, Function.comp_def] using h4) fun w hw => hΦ w (Lo_sub hw)
  have hsm : ∀ᶠ ε : ℝ in 𝓝[>] 0, -(ε * I : ℂ) ∈ Lo := by
    filter_upwards [Ioo_mem_nhdsGT hpi] with ε hε
    exact show -Real.pi < (-(ε * I : ℂ)).im ∧ (-(ε * I : ℂ)).im < 0 by simp; exact ⟨hε.2, hε.1⟩
  have hc₀ : c₀ = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (arc_limit hΦ hs)
    filter_upwards [hsm] with ε hε
    have := h3 _ hε
    simp only [neg_neg] at this
    rw [this]; ring
  -- the second corner
  obtain ⟨c₁, h4⟩ := key Rp Ψ (fun w => Φ (w + Real.pi * I)) D' isOpen_Rp hcR (fun w hw => hΨ w (Rp_sub hw)) fun w hw => by
    rw [h1 w (Or.inl hw)]; exact shift _ w (Rp_sub (add_pi_mem_Rp.2 hw))
  obtain ⟨c₂, h5⟩ := key Rp Ψ (fun w => Φ (w - Real.pi * I)) D' isOpen_Rp hcR (fun w hw => hΨ w (Rp_sub hw)) fun w hw => by
    rw [h2 w (Or.inl hw), sub_eq_add_neg]; exact shift _ w (Rp_sub (by rw [← sub_eq_add_neg]; exact sub_pi_mem_Rp.2 hw))
  obtain ⟨c₃, h6⟩ := key Lo Ψ (fun w => Φ (w + Real.pi * I)) D' isOpen_Lo convex_Lo (fun w hw => hΨ w (Lo_sub hw)) fun w hw => by
    rw [h1 w (Or.inr hw)]; exact shift _ w (Up_sub (add_pi_mem_Up hw))
  obtain ⟨c₄, h7⟩ := key Up Ψ (fun w => Φ (w - Real.pi * I)) D' isOpen_Up convex_Up (fun w hw => hΨ w (Up_sub hw)) fun w hw => by
    rw [h2 w (Or.inr hw), sub_eq_add_neg]; exact shift _ w (Lo_sub (by rw [← sub_eq_add_neg]; exact sub_pi_mem_Lo hw))
  have e1 : c₁ = c₃ := add_left_cancel ((h4 _ lo_pt.1).symm.trans (h6 _ lo_pt.2))
  have e2 : c₂ = c₄ := add_left_cancel ((h5 _ up_pt.1).symm.trans (h7 _ up_pt.2))
  have e3 : c₄ - c₃ = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (arc_limit hΨ hs')
    filter_upwards [hsm] with ε hε
    have hU : (ε * I : ℂ) ∈ Up := by simpa using neg_mem_Up hε
    have h8 := h3 _ (sub_pi_mem_Lo hU)
    rw [h6 _ hε, h7 _ hU, show -(ε * I : ℂ) + Real.pi * I = -(ε * I - Real.pi * I) by ring, h8, hc₀]
    ring
  refine ⟨Φ, fun w hw => hΦ w (Rp_sub hw), fun w hw => ?_⟩
  have h9 := (h4 _ (add_pi_mem_Rp.2 hw)).symm.trans (h5 _ (add_pi_mem_Rp.2 hw))
  rw [show w + Real.pi * I + Real.pi * I = w + 2 * Real.pi * I by ring, add_sub_cancel_right] at h9
  linear_combination h9 - e1 + e2 + e3

end HearingSpins.Period
