/-
For Theorem 3.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): each solution has a singular coefficient at the corner `0` and a growing
coefficient at infinity, and they are not zero for a solution with a multiplier that is not on the unit circle.
-/
import HearingSpins.PeriodInf
import PhaseRule.ConnectionLeftEnd
import PhaseRule.ConnectionCoeff

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.LinearTest

variable {m n lam ρ : ℝ} {E μ μ' : ℂ} {f g : ℂ → ℂ}

/-- A decaying solution has the growing coefficient zero. -/
theorem grows_zero {S : Set ℂ} {U : ℂ → ℂ} (hρ : 0 < ρ) (h : Tail ρ 1 S U fun w => outFactor (lam / 2) (w + (Real.log ρ : ℂ))) (hS : ∀ x : ℝ, (x : ℂ) ∈ S) :
    GrowsLike lam ρ U 0 := by
  obtain ⟨C, X, hC, h1⟩ := h
  have h2 : Tendsto (fun x : ℝ => U x * outFactor (lam / 2) (x + (Real.log ρ : ℂ))) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun x => C * Real.exp (-x)) ?_ (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    filter_upwards [eventually_ge_atTop X] with x hx
    simpa using (h1 x (hS x) (by simpa using hx)).1
  have elog : exp (Real.log ρ : ℂ) = ((1 : ℝ) : ℂ) * ρ := by rw [← ofReal_exp, Real.exp_log hρ]; simp
  have e1 : ∀ r : ℝ, ‖outFactor (lam / 2) (r + (Real.log ρ : ℂ))‖ = Real.exp (ρ * Real.exp r / 8 + (lam / 2 + 1) / 2 * (r + Real.log ρ - Real.log 4)) := fun r => by
    rw [norm_outFactor _ _ _ 1 ρ elog, add_re, ofReal_re, ofReal_re, ← ofReal_exp]
    congr 2
    rw [show ((1 : ℝ) : ℂ) * (ρ * (Real.exp r : ℂ)) / 8 = ((ρ * Real.exp r / 8 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have hv : Tendsto (fun r => ρ * Real.exp r / 4) atTop atTop := (Real.tendsto_exp_atTop.const_mul_atTop hρ).atTop_div_const (by norm_num)
  have h5 : Tendsto (fun r => Real.exp (-(ρ * Real.exp r / 4 + lam / 2 * Real.log (ρ * Real.exp r / 4)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_add_mul_log (lam / 2)).comp hv)
  have h6 := h2.norm.mul h5
  rw [mul_zero] at h6
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h6.congr fun r => ?_)
  have hG : (0 : ℝ) < Real.exp (ρ * Real.exp r / 8) * (ρ * Real.exp r / 4) ^ ((lam / 2 - 1) / 2) := by positivity
  rw [norm_div, norm_real, Real.norm_of_nonneg hG.le, eq_div_iff hG.ne', norm_mul, e1, Real.rpow_def_of_pos (by positivity),
    Real.log_div (by positivity) (by norm_num), Real.log_mul hρ.ne' (Real.exp_pos _).ne', Real.log_exp, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  conv_rhs => rw [← mul_one ‖U r‖, ← Real.exp_zero]
  congr 2; ring

theorem GrowsLike.eventually {f g : ℂ → ℂ} {B : ℂ} {X : ℝ} (hf : GrowsLike lam ρ f B) (h : ∀ x : ℝ, X < x → g x = f x) : GrowsLike lam ρ g B :=
  Tendsto.congr' (by filter_upwards [eventually_gt_atTop X] with x hx; rw [h x hx]) hf

/-- The growing coefficient exists. -/
theorem exists_grow (hρ : 0 < ρ) (hf : Sol Hp (fun w => coeff m n lam ρ w + E) f) : ∃ B, GrowsLike lam ρ f B := by
  obtain ⟨U, V, y, w₀, w₁, tU, tV, hU, hV, hV', gV, gV', key, hw₁, hW₁, hw₀, hW, hpy⟩ := inf_base m n lam E hρ
  have hq := (differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)).mono (Hp_sub.trans Rp_sub)
  obtain ⟨a, b, hab⟩ := hU.exists_comb hV hf isOpen_Hp convex_Hp.isPreconnected hq hw₁ hW₁
  have hU0 := grows_zero hρ tU fun x => by simpa using Real.pi_pos.le
  have hc : cUp lam ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_cUp]; exact one_ne_zero)
  have h1 : GrowsLike lam ρ (fun w => a * U w + b / cUp lam * (cUp lam * V w)) (a * 0 + b / cUp lam * 1) := by
    unfold GrowsLike at hU0 gV ⊢
    refine ((hU0.const_mul a).add (gV.const_mul (b / cUp lam))).congr fun x => by ring
  refine ⟨_, GrowsLike.eventually (X := 1) h1 fun x hx => ?_⟩
  rw [hab (show (x : ℂ) ∈ Hp by simpa [Hp] using hx)]
  simp only; field_simp

theorem norm_kap (lam : ℝ) : ‖kap lam‖ = 1 := by
  rw [kap, show (Real.pi * I * (lam / 2 + 1) : ℂ) = Real.pi * I * ((lam / 2 + 1 : ℝ) : ℂ) by push_cast; ring, norm_exp_pi]

/-- It is not zero. -/
theorem grow_ne (hρ : 0 < ρ) (hμ1 : ‖μ‖ ≠ 1) (P : Pair m n lam ρ E μ μ' f g) {B : ℂ} (h : GrowsLike lam ρ f B) : B ≠ 0 := by
  rintro rfl
  have hsub := Hp_sub.trans Rp_sub
  obtain ⟨U, V, y, w₀, w₁, tU, tV, hU, hV, hV', gV, gV', key, hw₁, hW₁, hw₀, hW, hpy⟩ := inf_base m n lam E hρ
  obtain ⟨x, hx⟩ := key f (P.sf.mono hsub) h
  have hx0 : x ≠ 0 := by
    rintro rfl
    refine P.wr w₁ (hsub hw₁) ?_
    have e1 : f w₁ = 0 := by rw [hx hw₁]; simp
    have e2 : deriv f w₁ = 0 := by rw [deriv_eqOn isOpen_Hp hx hw₁]; simp
    unfold LinearTest.wr; rw [e1, e2]; ring
  obtain ⟨h1, -⟩ := comb_unique hU hV' isOpen_Hp hw₀ hW (a := x * (kap lam)⁻¹) (b := x * y) (a' := μ * x) (b' := 0) fun w hw => by
    have h2 : w + 2 * Real.pi * I ∈ Hp := by simpa [Hp] using hw
    have h3 := P.mf w (Hp_sub hw)
    have h4 := hpy hw
    rw [hx h2, hx hw] at h3
    simp only at h3 h4 ⊢
    linear_combination h3 - x * h4
  have h5 := congrArg norm h1
  rw [norm_mul, norm_mul, norm_inv, norm_kap, inv_one, mul_one] at h5
  have h6 := norm_pos_iff.2 hx0
  exact hμ1 (by nlinarith [mul_right_cancel₀ h6.ne' (show ‖μ‖ * ‖x‖ = 1 * ‖x‖ by linarith)])

/-! ### The corner -/

/-- The coefficient differs from the model at the corner by a bounded function, for each `ρ`. -/
theorem left_rest (m : ℕ) (n lam ρ : ℝ) (E : ℂ) : ∃ M : ℝ, 0 ≤ M ∧ Connection.LeftRest m M fun w => coeff m n lam ρ w + E := by
  obtain ⟨M, hM, h⟩ := Connection.qL_rest m n lam ‖E‖
  have h0 := (h 0 E le_rfl zero_le_one le_rfl).1
  have hc : ContinuousOn (fun x : ℝ => (lam * ρ * Real.cosh x + ρ ^ 2 * Real.cosh x ^ 2 / 2) / 8) (Icc 0 1) := by fun_prop
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M + |M'|, by positivity, fun x hx0 hx1 => ?_⟩
  have h1 := h0 x hx0 hx1
  have h2 := hM' x ⟨hx0.le, hx1⟩
  have e : coeff m n lam ρ x + E - ((((m : ℝ) ^ 2 - 1 / 4) / x ^ 2 : ℝ) : ℂ) =
      Connection.qL m n lam 0 E x - ((((m : ℝ) ^ 2 - 1 / 4) / x ^ 2 : ℝ) : ℂ) + (((lam * ρ * Real.cosh x + ρ ^ 2 * Real.cosh x ^ 2 / 2) / 8 : ℝ) : ℂ) := by
    unfold Connection.qL coeff; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_real]
  exact h2.trans (le_abs_self _)

/-- The singular coefficient exists. -/
theorem exists_sing {m : ℕ} (hf : IsSol m n lam ρ E f) : ∃ b, SingularAt m f b := by
  obtain ⟨M, hM, hr⟩ := left_rest m n lam ρ E
  obtain ⟨x, C, -, -, -, hst⟩ := Connection.left_stable m hM
  obtain ⟨b, -, hb, -⟩ := hst _ _ f f 0 le_rfl hr hr (by simp) hf hf
  exact ⟨b, hb⟩

/-- It is not zero: otherwise both half-turns are triangular, and the multiplier is on the unit circle. -/
theorem sing_ne {m : ℕ} (hμμ : μ * μ' = 1) (hμ1 : ‖μ‖ ≠ 1) (P : Pair m n lam ρ E μ μ' f g) {b : ℂ} (h : SingularAt m f b) : b ≠ 0 := by
  rintro rfl
  obtain ⟨Y, H, δ, hY⟩ := exists_reg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) n lam ρ E
  have hq := differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)
  obtain ⟨a, ha⟩ := prop_of_singular hq hY P.sf h
  have hf : ∀ w ∈ Lo, f (-w) = turnFactor m * f w := fun w hw => by
    rw [ha (Lo_sub hw), ha (Up_sub (neg_mem_Up hw))]
    have : Y (-w) = turnFactor m * Y w := hY.turn w hw
    simp only; rw [this]; ring
  have h0 := lo_pt.2
  have he : ∀ w, (fun w => coeff m n lam ρ w + E) (-w) = (fun w => coeff m n lam ρ w + E) w := fun w => by simp only [coeff_neg]
  obtain ⟨c, d, hcd⟩ := (P.sf.mono Lo_sub).exists_comb (P.sg.mono Lo_sub) (P.sg.turn he) isOpen_Lo convex_Lo.isPreconnected (hq.mono Lo_sub) h0 (P.wr _ (Lo_sub h0))
  have ht := turnFactor_sq m
  have htn := norm_turnFactor (m : ℝ)
  have htn' := norm_turnFactor |n|
  -- the determinant of the half-turn is `-1`
  have hd : turnFactor m * d = -1 := by
    have h1 : EqOn (fun w => f (-w)) (fun w => turnFactor m * f w + 0 * g w) Lo := fun w hw => by simp only; rw [hf w hw]; ring
    have h3 := wr_comb (P.sf.mono Lo_sub) (P.sg.mono Lo_sub) isOpen_Lo h1 hcd h0
    have h4 : LinearTest.wr (fun w => f (-w)) (fun w => g (-w)) (1 - Real.pi / 2 * I) = -LinearTest.wr f g (-(1 - Real.pi / 2 * I)) := by
      simp only [LinearTest.wr, deriv_comp_neg]; ring
    rw [h4, P.sf.wr_const P.sg isOpen_Om preconnected_Om (Up_sub (neg_mem_Up h0)) (Lo_sub h0)] at h3
    exact mul_right_cancel₀ (P.wr _ (Lo_sub h0)) (by linear_combination -h3)
  have hd1 : d = turnFactor m := by linear_combination (-turnFactor m) * hd + d * ht
  obtain ⟨F, sF, eF1, eF2⟩ := exists_sharp P.sf P.mf
  obtain ⟨G, sG, eG1, eG2⟩ := exists_sharp P.sg P.mg
  obtain ⟨Y', H', δ', hY'⟩ := exists_reg (abs_nonneg n) m (-lam) ρ E
  have hqs := differentiableOn_coeff (m := |n|) (n := m) (lam := -lam) (ρ := ρ) (E := E)
  rw [← coeff_abs] at sF sG
  have hW : LinearTest.wr F G (1 - Real.pi / 2 * I) ≠ 0 := by
    have h1 := deriv_eqOn isOpen_Lo (fun w hw => eF1 w (Or.inr hw)) h0
    have h2 := deriv_eqOn isOpen_Lo (fun w hw => eG1 w (Or.inr hw)) h0
    simp only [deriv_comp_add_const] at h1 h2
    unfold LinearTest.wr
    rw [h1, h2, eF1 _ (Or.inr h0), eG1 _ (Or.inr h0)]
    exact P.wr _ (Up_sub (add_pi_mem_Up h0))
  obtain ⟨a₁, a₂, hab⟩ := sF.exists_comb sG hY'.sol isOpen_Om preconnected_Om hqs (Lo_sub h0) hW
  have hne : ¬(a₁ = 0 ∧ a₂ = 0) := by
    rintro ⟨h1, h2⟩
    have hδ := hY'.pos
    have h3 : ((δ' / 2 : ℝ) : ℂ) ∈ Om := Or.inl (by simp only [Rp, mem_ofPred_eq, ofReal_re]; positivity)
    refine hY'.ne h3 (by rw [norm_real, Real.norm_of_nonneg (by positivity)]; linarith) ((hab h3).trans ?_)
    simp only [h1, h2]; ring
  obtain ⟨e1, e2⟩ : a₁ * μ * (-turnFactor m) + a₂ * μ' * c = turnFactor |n| * a₁ ∧ a₂ * μ' * (-turnFactor m) = turnFactor |n| * a₂ := by
    refine comb_unique (sF.mono Lo_sub) (sG.mono Lo_sub) isOpen_Lo h0 hW fun w hw => ?_
    have h1 : -(w + Real.pi * I) ∈ Lo := by
      have := sub_pi_mem_Lo (neg_mem_Up hw)
      rwa [show -w - Real.pi * I = -(w + Real.pi * I) by ring] at this
    have h2 := hf _ h1
    have h3 := hcd h1
    simp only at h3
    rw [neg_neg, ← eF1 w (Or.inr hw)] at h2
    rw [neg_neg, ← eG1 w (Or.inr hw)] at h3
    have h4 := eF2 _ (Or.inr (neg_mem_Up hw))
    have h5 := eG2 _ (Or.inr (neg_mem_Up hw))
    rw [show -w - Real.pi * I = -(w + Real.pi * I) by ring] at h4 h5
    have h6 := hab (Up_sub (neg_mem_Up hw))
    have h7 := hab (Lo_sub hw)
    have h8 : Y' (-w) = turnFactor |n| * Y' w := hY'.turn w hw
    simp only at h6 h7 ⊢
    rw [h8, h4, h5] at h6
    rw [hd1] at h3
    linear_combination a₁ * μ * (-turnFactor m * h2 - f (-(w + Real.pi * I)) * ht) +
      a₂ * μ' * (-turnFactor m * h3 - g (-(w + Real.pi * I)) * ht + c * h2) - h6 + turnFactor |n| * h7
  by_cases h2 : a₂ = 0
  · have h1 : a₁ ≠ 0 := fun h1 => hne ⟨h1, h2⟩
    have h3 : μ * (-turnFactor m) = turnFactor |n| := mul_left_cancel₀ h1 (by rw [h2] at e1; linear_combination e1)
    have h4 := congrArg norm h3
    rw [norm_mul, norm_neg, htn, htn', mul_one] at h4
    exact hμ1 h4
  · have h3 : μ' * (-turnFactor m) = turnFactor |n| := mul_left_cancel₀ h2 (by linear_combination e2)
    have h4 := congrArg norm h3
    rw [norm_mul, norm_neg, htn, htn', mul_one] at h4
    have h5 := congrArg norm hμμ
    rw [norm_mul, h4, mul_one, norm_one] at h5
    exact hμ1 h5

theorem Pair.swap {m n lam ρ : ℝ} (P : Pair m n lam ρ E μ μ' f g) : Pair m n lam ρ E μ' μ g f :=
  ⟨P.sg, P.sf, P.mg, P.mf, fun w hw h => P.wr w hw (by unfold LinearTest.wr at h ⊢; linear_combination -h)⟩

theorem norm_ne_swap (hμμ : μ * μ' = 1) (hμ1 : ‖μ‖ ≠ 1) : ‖μ'‖ ≠ 1 := fun h => hμ1 (by
  have h5 := congrArg norm hμμ
  rwa [norm_mul, h, mul_one, norm_one] at h5)

end HearingSpins.Period
