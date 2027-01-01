/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): an explicit first-order correction. For `F'' = Q F` and a function `B` the
combination `G = B F' - B' F / 2` satisfies `G'' - Q G = (2 B' Q + B Q' - B''' / 2) F`. With `B = b sinh w` on the left and `B = b' e^{-w}` on the
right the factor on the right side is the term of order `ρ` of the coefficient plus one constant `e₁`, the same on both sides.
-/
import PhaseRule.ConnectionFinal

namespace HearingSpins.ExpForm

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

/-- `G = B F' - B' F / 2`. -/
noncomputable def form (B B₁ F : ℂ → ℂ) (w : ℂ) : ℂ := B w * deriv F w - B₁ w * F w / 2

section

variable {Q Q₁ B B₁ B₂ B₃ F : ℂ → ℂ}

theorem hasDerivAt_form (hF : Sol Q F) (h0 : ∀ w ∈ RH, HasDerivAt B (B₁ w) w) (h1 : ∀ w ∈ RH, HasDerivAt B₁ (B₂ w) w) {w : ℂ} (hw : w ∈ RH) :
    HasDerivAt (form B B₁ F) (B w * (Q w * F w) + B₁ w * deriv F w / 2 - B₂ w * F w / 2) w := by
  have a1 := hd1 hF.1 hw
  have a2 := hd2 hF.1 hw
  rw [hF.2 w hw] at a2
  exact (((h0 w hw).fun_mul a2).fun_sub (((h1 w hw).fun_mul a1).div_const 2)).congr_deriv (by ring)

/-- The equation of the correction. -/
theorem form_fsol (hF : Sol Q F) (h0 : ∀ w ∈ RH, HasDerivAt B (B₁ w) w) (h1 : ∀ w ∈ RH, HasDerivAt B₁ (B₂ w) w) (h2 : ∀ w ∈ RH, HasDerivAt B₂ (B₃ w) w)
    (hQ : ∀ w ∈ RH, HasDerivAt Q (Q₁ w) w) : FSol Q (fun w => (2 * B₁ w * Q w + B w * Q₁ w - B₃ w / 2) * F w) (form B B₁ F) := by
  refine ⟨fun w hw => (hasDerivAt_form hF h0 h1 hw).differentiableAt.differentiableWithinAt, fun w hw => ?_⟩
  have e : deriv (form B B₁ F) =ᶠ[𝓝 w] fun w => B w * (Q w * F w) + B₁ w * deriv F w / 2 - B₂ w * F w / 2 :=
    eventuallyEq_of_mem (isOpen_RH.mem_nhds hw) fun z hz => (hasDerivAt_form hF h0 h1 hz).deriv
  have a1 := hd1 hF.1 hw
  have a2 := hd2 hF.1 hw
  rw [hF.2 w hw] at a2
  rw [e.deriv_eq, (((((h0 w hw).fun_mul ((hQ w hw).fun_mul a1)).fun_add (((h1 w hw).fun_mul a2).div_const 2)).fun_sub
    (((h2 w hw).fun_mul a1).div_const 2))).deriv, form]
  ring

end

/-- The approximate solution `F + ρ G` in the perturbed equation. -/
theorem perturbed {Q q q₁ r F G : ℂ → ℂ} {ρ e₁ : ℂ} (hF : Sol Q F) (hG : FSol Q (fun w => (q₁ w + e₁) * F w) G)
    (hq : ∀ w ∈ RH, q w = Q w + ρ * (q₁ w + e₁) + r w) :
    FSol q (fun w => -(r w * (F w + ρ * G w) + ρ ^ 2 * ((q₁ w + e₁) * G w))) fun w => F w + ρ * G w := by
  have e : (fun w => F w + ρ * G w) = fun w => 1 * F w + ρ * G w := by ext w; ring
  rw [e]
  refine ⟨diff_comb hF.1 hG.1 1 ρ, fun w hw => ?_⟩
  rw [deriv2_comb hF.1 hG.1 1 ρ hw, hF.2 w hw, hG.2 w hw, hq w hw]
  ring

variable (m n lam : ℝ)

/-! ### Left -/

/-- The correction on the left. -/
noncomputable def gL (b : ℂ) (F : ℂ → ℂ) : ℂ → ℂ := form (fun w => b * sinh w) (fun w => b * cosh w) F

/-- The factor on the left: `b = k / (2 (κ² - 1))`, `k = λ / 2`. -/
noncomputable def bl (κ : ℂ) : ℂ := lam / 2 / (2 * (κ ^ 2 - 1))

/-- The constant `e₁ = k (m² - n²) / (4 (κ² - 1))`. -/
noncomputable def e1 (κ : ℂ) : ℂ := lam / 2 * (m ^ 2 - n ^ 2) / (4 * (κ ^ 2 - 1))

theorem left_eq {κ : ℂ} (hκ : κ ^ 2 - 1 ≠ 0) {F : ℂ → ℂ} (hF : Sol (qL m n lam 0 (κ ^ 2 / 4)) F) :
    FSol (qL m n lam 0 (κ ^ 2 / 4)) (fun w => (lam * cosh w / 8 + e1 m n lam κ) * F w) (gL (bl lam κ) F) := by
  have h := form_fsol (B := fun w => bl lam κ * sinh w) (B₁ := fun w => bl lam κ * cosh w) (B₂ := fun w => bl lam κ * sinh w)
    (B₃ := fun w => bl lam κ * cosh w) (Q₁ := fun w => sinh w * ((1 - 4 * m ^ 2) / (8 * (cosh w - 1) ^ 2) + (4 * n ^ 2 - 1) / (8 * (cosh w + 1) ^ 2))) hF
    (fun w _ => (hasDerivAt_sinh w).const_mul _) (fun w _ => (hasDerivAt_cosh w).const_mul _) (fun w _ => (hasDerivAt_sinh w).const_mul _) (fun w hw => by
      obtain ⟨h1, h2⟩ := cosh_ne hw
      have a1 := (((hasDerivAt_cosh w).sub_const 1).fun_inv h1).const_mul ((1 - 4 * m ^ 2 : ℂ))
      have a2 := (((hasDerivAt_cosh w).add_const 1).fun_inv h2).const_mul ((4 * n ^ 2 - 1 : ℂ))
      have a3 := (((a1.fun_add a2).fun_neg).div_const 8).add_const (κ ^ 2 / 4)
      refine (a3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · field_simp
        ring
      · simp only [qL, coeff, div_eq_mul_inv]; push_cast; ring)
  refine ⟨h.1, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := cosh_ne hw
  rw [gL, h.2 w hw]
  refine congrArg (fun x => _ + x) (congrArg (fun x => x * F w) ?_)
  have hs : sinh w * sinh w = (cosh w - 1) * (cosh w + 1) := by have := cosh_sq w; linear_combination -this
  have e : bl lam κ * sinh w * (sinh w * ((1 - 4 * (m : ℂ) ^ 2) / (8 * (cosh w - 1) ^ 2) + (4 * (n : ℂ) ^ 2 - 1) / (8 * (cosh w + 1) ^ 2))) =
      bl lam κ * ((cosh w - 1) * (cosh w + 1) * ((1 - 4 * (m : ℂ) ^ 2) / (8 * (cosh w - 1) ^ 2) + (4 * (n : ℂ) ^ 2 - 1) / (8 * (cosh w + 1) ^ 2))) := by
    rw [← hs]; ring
  rw [e]
  unfold qL coeff bl e1
  push_cast
  field_simp
  ring

/-- The perturbed coefficient on the left. -/
theorem qL_split (ρ : ℝ) (E e w : ℂ) (κ : ℂ) : qL m n lam ρ E w = qL m n lam 0 (κ ^ 2 / 4) w + ρ * (lam * cosh w / 8 + e) +
    (ρ ^ 2 * (cosh w ^ 2 / 16) + (E - κ ^ 2 / 4 - ρ * e)) := by
  unfold qL coeff; push_cast; ring

/-! ### Right -/

/-- The correction on the right. -/
noncomputable def gR (b : ℂ) (F : ℂ → ℂ) : ℂ → ℂ := form (fun w => b * exp (-w)) (fun w => -(b * exp (-w))) F

/-- The factor on the right: `b' = -2 (m² - n²) / (κ² - 1)`. -/
noncomputable def br (κ : ℂ) : ℂ := -2 * (m ^ 2 - n ^ 2) / (κ ^ 2 - 1)

theorem hasDerivAt_expneg (a w : ℂ) : HasDerivAt (fun w => a * exp (-w)) (-(a * exp (-w))) w := by
  simpa using ((hasDerivAt_neg w).cexp).const_mul a

theorem right_eq {κ : ℂ} (hκ : κ ^ 2 - 1 ≠ 0) {F : ℂ → ℂ} (hF : Sol (qR m n lam 0 (κ ^ 2 / 4)) F) :
    FSol (qR m n lam 0 (κ ^ 2 / 4)) (fun w => ((m ^ 2 - n ^ 2) * exp (-w) + e1 m n lam κ) * F w) (gR (br m n κ) F) := by
  set b := br m n κ with hb
  have h := form_fsol (B := fun w => b * exp (-w)) (B₁ := fun w => -(b * exp (-w))) (B₂ := fun w => b * exp (-w))
    (B₃ := fun w => -(b * exp (-w))) (Q₁ := fun w => exp w ^ 2 / 32 + lam / 2 * exp w / 8) hF
    (fun w _ => hasDerivAt_expneg b w) (fun w _ => by simpa using (hasDerivAt_expneg b w).fun_neg) (fun w _ => hasDerivAt_expneg b w) (fun w _ => by
      have a1 := (((hasDerivAt_exp w).fun_pow 2).div_const 64).fun_add (((hasDerivAt_exp w).const_mul (lam / 2 : ℂ)).div_const 8)
      refine ((a1.add_const (κ ^ 2 / 4)).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · push_cast; ring
      · simp only [qR, rr_zero]; ring)
  refine ⟨h.1, fun w hw => ?_⟩
  rw [gR, h.2 w hw]
  refine congrArg (fun x => _ + x) (congrArg (fun x => x * F w) ?_)
  have hX := exp_ne_zero w
  rw [hb]
  unfold qR br e1
  rw [rr_zero, exp_neg]
  field_simp
  ring

/-- The part of second order on the right. -/
noncomputable def r2 (ρ : ℝ) (Y : ℂ) : ℂ := rr m n lam ρ Y - ρ * ((m ^ 2 - n ^ 2) * Y)

theorem qR_split (ρ : ℝ) (E e w : ℂ) (κ : ℂ) : qR m n lam ρ E w = qR m n lam 0 (κ ^ 2 / 4) w + ρ * ((m ^ 2 - n ^ 2) * exp (-w) + e) +
    (r2 m n lam ρ (exp (-w)) + (E - κ ^ 2 / 4 - ρ * e)) := by
  unfold qR r2; rw [rr_zero]; ring

theorem r2_eq {ρ : ℝ} {Y : ℂ} (h1 : 1 - ρ * Y ≠ 0) (h2 : 1 + ρ * Y ≠ 0) : r2 m n lam ρ Y =
    ρ ^ 2 * ((lam * Y / 2 + (2 + ρ ^ 2 * Y ^ 2) / 8 - (1 - 4 * m ^ 2) * (2 * Y ^ 2 * (2 - ρ * Y) / (1 - ρ * Y) ^ 2) +
      (4 * n ^ 2 - 1) * (2 * Y ^ 2 * (2 + ρ * Y) / (1 + ρ * Y) ^ 2)) / 8) := by
  unfold r2 rr
  field_simp
  ring

/-- It is `O(ρ²)`. -/
theorem r2_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ : ℝ) (Y : ℂ), 0 ≤ ρ → ρ ≤ 1 → ‖Y‖ ≤ 1 / 2 → ‖r2 m n lam ρ Y‖ ≤ K * ρ ^ 2 := by
  set S : Set (ℝ × ℂ) := Icc 0 1 ×ˢ Metric.closedBall 0 (1 / 2)
  have hne : ∀ p ∈ S, (1 : ℂ) - p.1 * p.2 ≠ 0 ∧ (1 : ℂ) + p.1 * p.2 ≠ 0 := fun p hp =>
    den_ne hp.1.1 hp.1.2 (by have := hp.2; rw [mem_closedBall_zero_iff] at this; linarith)
  have hS : ContinuousOn (fun p : ℝ × ℂ => (lam * p.2 / 2 + (2 + (p.1 : ℂ) ^ 2 * p.2 ^ 2) / 8 - (1 - 4 * m ^ 2) * (2 * p.2 ^ 2 * (2 - p.1 * p.2) / (1 - p.1 * p.2) ^ 2) +
      (4 * n ^ 2 - 1) * (2 * p.2 ^ 2 * (2 + p.1 * p.2) / (1 + p.1 * p.2) ^ 2)) / 8) S := by
    intro p hp
    obtain ⟨h1, h2⟩ := hne p hp
    have h1' := pow_ne_zero 2 h1
    have h2' := pow_ne_zero 2 h2
    have hc : ContinuousAt (fun p : ℝ × ℂ => (p.1 : ℂ)) p := (continuous_ofReal.comp continuous_fst).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := assumption)
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod (isCompact_closedBall 0 _)).exists_bound_of_continuousOn hS
  refine ⟨max K 0, le_max_right _ _, fun ρ Y h0 h1 hY => ?_⟩
  have hp : (ρ, Y) ∈ S := ⟨⟨h0, h1⟩, by simpa using hY⟩
  obtain ⟨h2, h3⟩ := hne _ hp
  rw [r2_eq m n lam h2 h3, norm_mul, ← ofReal_pow, Complex.norm_of_nonneg (sq_nonneg ρ), mul_comm]
  have := (hK _ hp).trans (le_max_left K 0)
  push_cast at this ⊢
  gcongr

end HearingSpins.ExpForm
