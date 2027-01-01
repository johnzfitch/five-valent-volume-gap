/-
Tools for `connection`: the coefficient of the equation on the two sides, its period, and its dependence on `(E, ρ)`.
-/
import PhaseRule.ConnectionLeftEnd
import PhaseRule.ConnectionRightEnd
import PhaseRule.ConnectionSide

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- The coefficient in the coordinate of the corner. -/
noncomputable def qL (m n lam ρ : ℝ) (E : ℂ) (w : ℂ) : ℂ := coeff m n lam ρ w + E

/-- The part of the coefficient on the right that vanishes at `ρ = 0`, as a function of `Y = e^{-w'}`. -/
noncomputable def rr (m n lam ρ : ℝ) (Y : ℂ) : ℂ :=
  (lam * ρ ^ 2 * Y / 2 + (2 * ρ ^ 2 + ρ ^ 4 * Y ^ 2) / 8 - (1 - 4 * m ^ 2) * (2 * ρ * Y / (1 - ρ * Y) ^ 2) - (4 * n ^ 2 - 1) * (2 * ρ * Y / (1 + ρ * Y) ^ 2)) / 8

/-- The coefficient in the coordinate `w' = w - L`. -/
noncomputable def qR (m n lam ρ : ℝ) (E : ℂ) (w : ℂ) : ℂ := exp w ^ 2 / 64 + lam / 2 * exp w / 8 + rr m n lam ρ (exp (-w)) + E

theorem cosh_ne {w : ℂ} (hw : w ∈ RH) : cosh w - 1 ≠ 0 ∧ cosh w + 1 ≠ 0 := by
  have hw' : 0 < w.re := hw
  have h1 : 1 < ‖exp w‖ := by rw [norm_exp]; exact Real.one_lt_exp_iff.2 hw'
  have hE := exp_ne_zero w
  have e : ∀ ε : ℂ, ε ^ 2 = 1 → cosh w - ε = (exp w - ε) ^ 2 / (2 * exp w) := fun ε hε => by
    rw [cosh, exp_neg]; field_simp; linear_combination (-1 : ℂ) * hε
  have h2 : ∀ ε : ℂ, ε ^ 2 = 1 → ‖ε‖ = 1 → cosh w - ε ≠ 0 := fun ε hε hn => by
    rw [e ε hε]
    refine div_ne_zero (pow_ne_zero _ fun h => ?_) (mul_ne_zero two_ne_zero hE)
    rw [sub_eq_zero.1 h, hn] at h1
    exact lt_irrefl _ h1
  exact ⟨h2 1 (by norm_num) (by simp), by simpa using h2 (-1) (by norm_num) (by simp)⟩

theorem qL_diff (m n lam ρ : ℝ) (E : ℂ) : DifferentiableOn ℂ (qL m n lam ρ E) RH := by
  intro w hw
  obtain ⟨h1, h2⟩ := cosh_ne hw
  unfold qL coeff
  have hc : DifferentiableAt ℂ cosh w := differentiable_cosh w
  exact (by fun_prop (disch := assumption) : DifferentiableAt ℂ _ w).differentiableWithinAt

theorem exp_per (w : ℂ) : exp (w + per) = exp w := by unfold per; exact exp_periodic w

theorem exp_neg_per (w : ℂ) : exp (-(w + per)) = exp (-w) := by rw [exp_neg, exp_per, exp_neg]

theorem qL_per (m n lam ρ : ℝ) (E w : ℂ) : qL m n lam ρ E (w + per) = qL m n lam ρ E w := by
  have : cosh (w + per) = cosh w := by rw [cosh, cosh, exp_per, exp_neg_per]
  unfold qL coeff
  rw [this]

theorem qR_per (m n lam ρ : ℝ) (E w : ℂ) : qR m n lam ρ E (w + per) = qR m n lam ρ E w := by
  unfold qR
  rw [exp_per, exp_neg_per]

theorem den_ne {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {Y : ℂ} (hY : ‖Y‖ < 1) : 1 - ρ * Y ≠ 0 ∧ 1 + ρ * Y ≠ 0 := by
  have h : ‖(ρ : ℂ) * Y‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg h0]
    nlinarith [norm_nonneg Y]
  constructor
  · intro h2
    rw [← sub_eq_zero.1 h2, norm_one] at h
    exact lt_irrefl _ h
  · intro h2
    rw [← neg_eq_of_add_eq_zero_right h2, norm_neg, norm_one] at h
    exact lt_irrefl _ h

theorem norm_expneg_lt {w : ℂ} (hw : w ∈ RH) : ‖exp (-w)‖ < 1 := by
  rw [norm_exp, neg_re]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_of_pos hw)

theorem qR_diff (m n lam : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (E : ℂ) : DifferentiableOn ℂ (qR m n lam ρ E) RH := by
  intro w hw
  obtain ⟨h2, h3⟩ := den_ne h0 h1 (norm_expneg_lt hw)
  have h2' := pow_ne_zero 2 h2
  have h3' := pow_ne_zero 2 h3
  unfold qR rr
  exact (by fun_prop (disch := assumption) : DifferentiableAt ℂ _ w).differentiableWithinAt

/-- The two coordinates. -/
theorem qR_eq (m n lam : ℝ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (E : ℂ) {w : ℂ} (hw : w ∈ RH) :
    qL m n lam ρ E (w + Real.log (1 / ρ)) = qR m n lam ρ E w := by
  obtain ⟨h2, h3⟩ := den_ne h0.le h1 (norm_expneg_lt hw)
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hX := exp_ne_zero w
  have hL : exp (Real.log (1 / ρ) : ℝ) = (ρ : ℂ)⁻¹ := by rw [← ofReal_exp, Real.exp_log (by positivity)]; simp
  have e1 : exp (w + Real.log (1 / ρ)) = exp w / ρ := by rw [exp_add, hL]; rfl
  have e2 : exp (-(w + Real.log (1 / ρ))) = ρ / exp w := by rw [exp_neg, e1, inv_div]
  have e3 : cosh (w + Real.log (1 / ρ)) = (exp w / ρ + ρ / exp w) / 2 := by rw [cosh, e1, e2]
  unfold qL qR coeff rr
  rw [e3, exp_neg]
  rw [exp_neg] at h2 h3
  set X := exp w
  have h4 : X - ρ ≠ 0 := fun h => h2 (by rw [← sub_eq_zero.1 h, mul_inv_cancel₀ hX, sub_self])
  have h5 : X + ρ ≠ 0 := fun h => h3 (by
    rw [show (1 : ℂ) + ρ * X⁻¹ = (X + ρ) * X⁻¹ by field_simp, h, zero_mul])
  have d1 : (X / ρ + ρ / X) / 2 - 1 = (X - ρ) ^ 2 / (2 * ρ * X) := by field_simp; ring
  have d2 : (X / ρ + ρ / X) / 2 + 1 = (X + ρ) ^ 2 / (2 * ρ * X) := by field_simp; ring
  have d3 : 1 - ρ * X⁻¹ = (X - ρ) / X := by field_simp
  have d4 : 1 + ρ * X⁻¹ = (X + ρ) / X := by field_simp
  rw [d1, d2, d3, d4]
  field_simp
  ring

/-! ### The bounds on the left -/

theorem qL_sub (m n lam ρ ρ₀ : ℝ) (E E₀ w : ℂ) : qL m n lam ρ E w - qL m n lam ρ₀ E₀ w =
    (ρ - ρ₀) * (lam * cosh w / 8 + (ρ + ρ₀) * cosh w ^ 2 / 16) + (E - E₀) := by
  unfold qL coeff; ring

theorem qL_lip (m n lam B : ℝ) (hB : 0 ≤ B) {ρ ρ₀ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (h0' : 0 ≤ ρ₀) (h1' : ρ₀ ≤ 1) (E E₀ : ℂ) {w : ℂ} (hw : ‖cosh w‖ ≤ B) :
    ‖qL m n lam ρ E w - qL m n lam ρ₀ E₀ w‖ ≤ (|lam| * B + B ^ 2 + 1) * (|ρ - ρ₀| + ‖E - E₀‖) := by
  rw [qL_sub]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖(lam * cosh w / 8 + (ρ + ρ₀) * cosh w ^ 2 / 16 : ℂ)‖ ≤ |lam| * B + B ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    have a1 : ‖(lam * cosh w / 8 : ℂ)‖ ≤ |lam| * B := by
      rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, show ‖(8 : ℂ)‖ = 8 by simp]
      have : |lam| * ‖cosh w‖ ≤ |lam| * B := by gcongr
      have : 0 ≤ |lam| * ‖cosh w‖ := by positivity
      linarith
    have a2 : ‖((ρ + ρ₀) * cosh w ^ 2 / 16 : ℂ)‖ ≤ B ^ 2 := by
      rw [norm_div, norm_mul, norm_pow, show ‖(16 : ℂ)‖ = 16 by simp, ← ofReal_add, Complex.norm_of_nonneg (by positivity)]
      have : (ρ + ρ₀) * ‖cosh w‖ ^ 2 ≤ 2 * B ^ 2 := by gcongr; linarith
      nlinarith [sq_nonneg B]
    linarith
  rw [norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  have h3 : |ρ - ρ₀| * ‖(lam * cosh w / 8 + (ρ + ρ₀) * cosh w ^ 2 / 16 : ℂ)‖ ≤ |ρ - ρ₀| * (|lam| * B + B ^ 2) := by gcongr
  have h4 : 0 ≤ (|lam| * B + B ^ 2) * ‖E - E₀‖ := by positivity
  nlinarith [abs_nonneg (ρ - ρ₀)]

/-- Uniform bounds on a compact set. -/
theorem qL_compact (m n lam Λ : ℝ) {K : Set ℂ} (hK : IsCompact K) (hKR : K ⊆ RH) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (ρ : ℝ) (E : ℂ), 0 ≤ ρ → ρ ≤ 1 → ‖E‖ ≤ Λ →
    (∀ w ∈ K, ‖qL m n lam ρ E w‖ ≤ M) ∧ ∀ (ρ₀ : ℝ) (E₀ : ℂ), 0 ≤ ρ₀ → ρ₀ ≤ 1 →
      ∀ w ∈ K, ‖qL m n lam ρ E w - qL m n lam ρ₀ E₀ w‖ ≤ M * (|ρ - ρ₀| + ‖E - E₀‖) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_cosh.continuousOn
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn ((qL_diff m n lam 0 0).continuousOn.mono hKR)
  set B₁ := max B 0
  have hB1 : ∀ w ∈ K, ‖cosh w‖ ≤ B₁ := fun w hw => (hB w hw).trans (le_max_left _ _)
  set D := |lam| * B₁ + B₁ ^ 2 + 1
  have hB0 : 0 ≤ B₁ := le_max_right _ _
  have hD : 0 ≤ D := by positivity
  refine ⟨D + D * (1 + |Λ|) + max B' 0, by positivity, fun ρ E h0 h1 hE => ⟨fun w hw => ?_, fun ρ₀ E₀ h0' h1' w hw => ?_⟩⟩
  · have h2 := qL_lip m n lam B₁ hB0 h0 h1 le_rfl zero_le_one E 0 (hB1 w hw)
    have h3 := norm_add_le (qL m n lam ρ E w - qL m n lam 0 0 w) (qL m n lam 0 0 w)
    rw [sub_add_cancel] at h3
    have h4 : D * (|ρ - 0| + ‖E - 0‖) ≤ D * (1 + |Λ|) := by
      rw [sub_zero, sub_zero, abs_of_nonneg h0]; gcongr; exact hE.trans (le_abs_self _)
    linarith [hB' w hw, le_max_left B' 0]
  · refine (qL_lip m n lam B₁ hB0 h0 h1 h0' h1' E E₀ (hB1 w hw)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ D * (1 + |Λ|) := by positivity
    change D ≤ _
    linarith [le_max_right B' 0]

/-- The double pole at the corner. -/
theorem cosh_pole {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : |1 / (Real.cosh x - 1) - 2 / x ^ 2| ≤ 1 := by
  have hx2 : 0 < x ^ 2 := by positivity
  have h2 : x ^ 2 / 2 ≤ Real.cosh x - 1 := by
    have a1 := Real.cosh_two_mul (x / 2)
    rw [Real.cosh_sq, show 2 * (x / 2) = x by ring] at a1
    have a2 : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.2 (by positivity)
    nlinarith
  have h3 : Real.cosh x - 1 ≤ x ^ 2 / 2 + x ^ 4 / 4 := by
    have h4 := Real.cosh_le_exp_half_sq x
    have h5 := Real.abs_exp_sub_one_sub_id_le (x := x ^ 2 / 2) (by rw [abs_of_pos (by positivity)]; nlinarith)
    have h6 := (abs_le.1 h5).2
    nlinarith
  set D := Real.cosh x - 1
  have hD : 0 < D := by linarith [show 0 < x ^ 2 / 2 by positivity]
  rw [show 1 / D - 2 / x ^ 2 = -((2 * D - x ^ 2) / (x ^ 2 * D)) by field_simp; ring, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
    div_le_one (by positivity)]
  nlinarith

theorem qL_rest (m : ℕ) (n lam Λ : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (ρ : ℝ) (E : ℂ), 0 ≤ ρ → ρ ≤ 1 → ‖E‖ ≤ Λ → LeftRest m M (qL m n lam ρ E) ∧
    ∀ (ρ₀ : ℝ) (E₀ : ℂ), 0 ≤ ρ₀ → ρ₀ ≤ 1 → ∀ x : ℝ, 0 < x → x ≤ 1 → ‖qL m n lam ρ E x - qL m n lam ρ₀ E₀ x‖ ≤ M * (|ρ - ρ₀| + ‖E - E₀‖) := by
  set B := Real.cosh 1
  have hB0 : 0 ≤ B := (Real.cosh_pos 1).le
  have hB : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖cosh (x : ℂ)‖ ≤ B := fun x h0 h1 => by
    rw [← ofReal_cosh, Complex.norm_of_nonneg (Real.cosh_pos x).le]
    exact Real.cosh_le_cosh.2 (by rwa [abs_of_pos h0, abs_one])
  set D := |lam| * B + B ^ 2 + 1
  have hD : 0 ≤ D := by positivity
  refine ⟨D + D * (1 + |Λ|) + |4 * (m : ℝ) ^ 2 - 1| + |4 * n ^ 2 - 1|, by positivity, fun ρ E h0 h1 hE => ⟨fun x hx0 hx1 => ?_, fun ρ₀ E₀ h0' h1' x hx0 hx1 => ?_⟩⟩
  · have h2 := qL_lip m n lam B hB0 h0 h1 le_rfl zero_le_one E 0 (hB x hx0 hx1)
    have h4 : D * (|ρ - 0| + ‖E - 0‖) ≤ D * (1 + |Λ|) := by
      rw [sub_zero, sub_zero, abs_of_nonneg h0]; gcongr; exact hE.trans (le_abs_self _)
    have e : qL m n lam 0 0 x - ((((m : ℝ) ^ 2 - 1 / 4) / x ^ 2 : ℝ) : ℂ) =
        (((4 * (m : ℝ) ^ 2 - 1) / 8 * (1 / (Real.cosh x - 1) - 2 / x ^ 2) - (4 * n ^ 2 - 1) / 8 * (1 / (Real.cosh x + 1)) : ℝ) : ℂ) := by
      unfold qL coeff; push_cast; ring
    have h5 : ‖qL m n lam 0 0 x - ((((m : ℝ) ^ 2 - 1 / 4) / x ^ 2 : ℝ) : ℂ)‖ ≤ |4 * (m : ℝ) ^ 2 - 1| + |4 * n ^ 2 - 1| := by
      rw [e, norm_real, Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num)]
        have := cosh_pole hx0 hx1
        have h6 := abs_nonneg (4 * (m : ℝ) ^ 2 - 1)
        calc _ ≤ |4 * (m : ℝ) ^ 2 - 1| / 8 * 1 := by gcongr
          _ ≤ _ := by linarith
      · have h7 := Real.cosh_pos x
        rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num), abs_of_pos (show 0 < 1 / (Real.cosh x + 1) by positivity)]
        have h6 := abs_nonneg (4 * n ^ 2 - 1)
        have : 1 / (Real.cosh x + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        calc _ ≤ |4 * n ^ 2 - 1| / 8 * 1 := by gcongr
          _ ≤ _ := by linarith
    have h3 := norm_add_le (qL m n lam ρ E x - qL m n lam 0 0 x) (qL m n lam 0 0 x - ((((m : ℝ) ^ 2 - 1 / 4) / x ^ 2 : ℝ) : ℂ))
    rw [sub_add_sub_cancel] at h3
    linarith
  · refine (qL_lip m n lam B hB0 h0 h1 h0' h1' E E₀ (hB x hx0 hx1)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ D * (1 + |Λ|) := by positivity
    change D ≤ _
    linarith [abs_nonneg (4 * (m : ℝ) ^ 2 - 1), abs_nonneg (4 * n ^ 2 - 1)]

/-! ### The bounds on the right -/

theorem rr_lip (m n lam : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ ρ₀ : ℝ) (Y : ℂ), 0 ≤ ρ → ρ ≤ 1 → 0 ≤ ρ₀ → ρ₀ ≤ 1 → ‖Y‖ ≤ 1 / 2 →
    ‖rr m n lam ρ Y - rr m n lam ρ₀ Y‖ ≤ K * |ρ - ρ₀| := by
  set S : Set (ℝ × ℂ) := Icc 0 1 ×ˢ Metric.closedBall 0 (1 / 2)
  have hS : ContDiffOn ℝ 1 (fun p : ℝ × ℂ => rr m n lam p.1 p.2) S := by
    intro p hp
    have h1 : ‖p.2‖ < 1 := by have := hp.2; rw [mem_closedBall_zero_iff] at this; linarith
    obtain ⟨h2, h3⟩ := den_ne hp.1.1 hp.1.2 h1
    have h2' := pow_ne_zero 2 h2
    have h3' := pow_ne_zero 2 h3
    have hc : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => (p.1 : ℂ)) p := (ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
    have hY : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => p.2) p := contDiffAt_snd
    have hk : ∀ c : ℂ, ContDiffAt ℝ 1 (fun _ : ℝ × ℂ => c) p := fun c => contDiffAt_const
    unfold rr
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.div_const (((ContDiffAt.add ?_ ?_).sub ?_).sub ?_) _)
    · exact ((((hk _).mul (hc.pow 2)).mul hY)).div_const _
    · exact (((hk _).mul (hc.pow 2)).add ((hc.pow 4).mul (hY.pow 2))).div_const _
    · simp only [div_eq_mul_inv]
      exact (hk _).mul ((((hk _).mul hc).mul hY).mul (ContDiffAt.inv (((hk 1).sub (hc.mul hY)).pow 2) h2'))
    · simp only [div_eq_mul_inv]
      exact (hk _).mul ((((hk _).mul hc).mul hY).mul (ContDiffAt.inv (((hk 1).add (hc.mul hY)).pow 2) h3'))
  obtain ⟨K, hK⟩ := hS.exists_lipschitzOnWith one_ne_zero ((convex_Icc 0 1).prod (convex_closedBall 0 _)) (isCompact_Icc.prod (isCompact_closedBall 0 _))
  refine ⟨K, K.2, fun ρ ρ₀ Y h0 h1 h0' h1' hY => ?_⟩
  have hY' : Y ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by simpa using hY
  have := hK.dist_le_mul (ρ, Y) ⟨⟨h0, h1⟩, hY'⟩ (ρ₀, Y) ⟨⟨h0', h1'⟩, hY'⟩
  rw [dist_eq_norm, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at this
  exact this

theorem expneg_half {w : ℂ} (hw : 1 ≤ w.re) : ‖exp (-w)‖ ≤ 1 / 2 := by
  rw [norm_exp, neg_re, Real.exp_neg, one_div]
  refine inv_anti₀ (by norm_num) ?_
  linarith [Real.add_one_le_exp w.re]

theorem rr_zero (m n lam : ℝ) (Y : ℂ) : rr m n lam 0 Y = 0 := by simp [rr]

/-- Uniform bounds on the right. -/
theorem qR_bounds (m n lam Λ : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (ρ : ℝ) (E : ℂ), 0 ≤ ρ → ρ ≤ 1 → ‖E‖ ≤ Λ → RightRest (lam / 2) M (qR m n lam ρ E) ∧
    (∀ w : ℂ, 1 ≤ w.re → ‖qR m n lam ρ E w‖ ≤ M + ‖exp w‖ ^ 2 + |lam| * ‖exp w‖) ∧ ∀ (ρ₀ : ℝ) (E₀ : ℂ), 0 ≤ ρ₀ → ρ₀ ≤ 1 →
      ∀ w : ℂ, 1 ≤ w.re → ‖qR m n lam ρ E w - qR m n lam ρ₀ E₀ w‖ ≤ M * (|ρ - ρ₀| + ‖E - E₀‖) := by
  obtain ⟨K, hK0, hK⟩ := rr_lip m n lam
  have hr : ∀ (ρ : ℝ) (E : ℂ), 0 ≤ ρ → ρ ≤ 1 → ‖E‖ ≤ Λ → ∀ w : ℂ, 1 ≤ w.re → ‖rr m n lam ρ (exp (-w)) + E‖ ≤ K + 1 + |Λ| := by
    intro ρ E h0 h1 hE w hw
    have h2 := hK ρ 0 _ h0 h1 le_rfl zero_le_one (expneg_half hw)
    rw [rr_zero, sub_zero, sub_zero, abs_of_nonneg h0] at h2
    refine (norm_add_le _ _).trans ?_
    have : K * ρ ≤ K * 1 := by gcongr
    linarith [hE.trans (le_abs_self Λ)]
  refine ⟨K + 1 + |Λ|, by positivity, fun ρ E h0 h1 hE => ⟨fun x hx => ?_, fun w hw => ?_, fun ρ₀ E₀ h0' h1' w hw => ?_⟩⟩
  · have := hr ρ E h0 h1 hE x (by simpa using hx)
    convert this using 2
    unfold qR; push_cast; ring
  · have h2 := hr ρ E h0 h1 hE w hw
    have e : qR m n lam ρ E w = (rr m n lam ρ (exp (-w)) + E) + (exp w ^ 2 / 64 + lam * exp w / 16) := by unfold qR; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖(exp w ^ 2 / 64 + lam * exp w / 16 : ℂ)‖ ≤ ‖exp w‖ ^ 2 / 64 + |lam| * ‖exp w‖ / 16 := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_div, norm_div, norm_pow, norm_mul, norm_real, Real.norm_eq_abs]
      simp
    have h4 : 0 ≤ |lam| * ‖exp w‖ := by positivity
    nlinarith [sq_nonneg ‖exp w‖]
  · have e : qR m n lam ρ E w - qR m n lam ρ₀ E₀ w = (rr m n lam ρ (exp (-w)) - rr m n lam ρ₀ (exp (-w))) + (E - E₀) := by unfold qR; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h2 := hK ρ ρ₀ _ h0 h1 h0' h1' (expneg_half hw)
    have h3 : 0 ≤ (1 + |Λ|) * |ρ - ρ₀| := by positivity
    have h4 : 0 ≤ (K + |Λ|) * ‖E - E₀‖ := by positivity
    nlinarith

end PhaseRule.Connection
