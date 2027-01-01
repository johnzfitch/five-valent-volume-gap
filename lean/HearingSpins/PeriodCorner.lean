/-
For Theorem 3.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): two pairs of solutions for different parameters with the same multipliers and
the singular coefficient 1 at the corner `0` have the same half-turns, and the determinant of the two pairs has the mean zero over a period.
-/
import HearingSpins.PeriodPrim

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.LinearTest

/-- The factor of the half-turn on the regular solution with the exponent `1/2 + x`. -/
noncomputable def turnFactor (x : ℝ) : ℂ := exp (Real.pi * I * (1 / 2 + x))

theorem norm_turnFactor (x : ℝ) : ‖turnFactor x‖ = 1 := by
  rw [turnFactor, show (Real.pi * I * (1 / 2 + x) : ℂ) = ((Real.pi * (1 / 2 + x) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

theorem turnFactor_sq (m : ℕ) : turnFactor (m : ℝ) ^ 2 = -1 := by
  rw [turnFactor, mul_add, exp_add, exp_half, ofReal_natCast, exp_pi_nat, mul_pow, I_sq, ← pow_mul, mul_comm m 2, pow_mul]; simp

/-- The parameter of the first half-turn. -/
noncomputable def turnPar (μ μ' ν : ℂ) : ℂ := (ν + ν⁻¹ - μ - μ') / (μ' - μ)

/-- The direction of the regular solution at the second corner. -/
noncomputable def turnDir (μ μ' ν : ℂ) : ℂ := (μ * (1 - turnPar μ μ' ν) - ν) / (μ' * turnPar μ μ' ν)

theorem ne_of_norm {μ μ' : ℂ} (h : μ * μ' = 1) (h1 : ‖μ‖ ≠ 1) : μ ≠ μ' := fun h2 => h1 (by
  rw [← h2] at h
  have h3 := congrArg norm h
  rw [norm_mul, norm_one] at h3
  nlinarith [norm_nonneg μ])

/-- The two equations of the second corner determine the parameter and the direction. -/
theorem turn_unique {μ μ' ν a₁ a₂ h : ℂ} (hμ : μ * μ' = 1) (hμ1 : ‖μ‖ ≠ 1) (hν : ‖ν‖ = 1) (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0)
    (e1 : a₁ * μ * (1 - h) - a₂ * μ' * h = ν * a₁) (e2 : a₁ * μ * h + a₂ * μ' * (1 + h) = ν * a₂) :
    h = turnPar μ μ' ν ∧ a₁ ≠ 0 ∧ a₂ = a₁ * turnDir μ μ' ν := by
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero)
  have hμ0 : μ ≠ 0 := left_ne_zero_of_mul_eq_one hμ
  have hμ0' : μ' ≠ 0 := right_ne_zero_of_mul_eq_one hμ
  have hne := ne_of_norm hμ hμ1
  have hdet : (μ * (1 - h) - ν) * (μ' * (1 + h) - ν) + h ^ 2 = 0 := by
    rcases h0 with h0 | h0
    · exact mul_left_cancel₀ h0 (by linear_combination (μ' * (1 + h) - ν) * e1 + μ' * h * e2 - a₁ * h ^ 2 * hμ)
    · exact mul_left_cancel₀ h0 (by linear_combination (μ * (1 - h) - ν) * e2 - μ * h * e1 - a₂ * h ^ 2 * hμ)
  have hh : h = turnPar μ μ' ν := by
    rw [turnPar, eq_div_iff (sub_ne_zero.2 hne.symm)]
    field_simp
    linear_combination -hdet + (1 - h ^ 2) * hμ
  have hh0 : h ≠ 0 := fun h3 => by
    rw [h3] at hdet
    have h4 : (μ - ν) * (μ' - ν) = 0 := by linear_combination hdet
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact hμ1 (by rw [sub_eq_zero.1 h5, hν])
    · have h6 := congrArg norm hμ
      rw [sub_eq_zero.1 h5, norm_mul, hν, mul_one, norm_one] at h6
      exact hμ1 h6
  have ha : a₁ ≠ 0 := fun h3 => by
    rw [h3] at e1
    have h4 : a₂ * (μ' * h) = 0 := by linear_combination -e1
    exact h0.elim (fun h5 => h5 h3) fun h5 => (mul_ne_zero h5 (mul_ne_zero hμ0' hh0)) h4
  refine ⟨hh, ha, ?_⟩
  rw [turnDir, ← hh, mul_div_assoc', eq_div_iff (mul_ne_zero hμ0' hh0)]
  linear_combination -e1

theorem coeff_abs (m n lam ρ : ℝ) : coeff |n| m lam ρ = coeff n m lam ρ := by
  have h : ((|n| : ℝ) : ℂ) ^ 2 = (n : ℂ) ^ 2 := by rw [← ofReal_pow, sq_abs, ofReal_pow]
  funext w; unfold coeff; rw [h]

variable {m : ℕ} {n lam ρ ρ₁ : ℝ} {E E₁ μ μ' : ℂ} {f g f₁ g₁ : ℂ → ℂ}

/-- The data of a normalised pair at both corners. The parameter `h` and the direction depend only on the multipliers and on `m`, `n`. -/
theorem corner_data (hμμ : μ * μ' = 1) (hμ1 : ‖μ‖ ≠ 1) (P : Pair m n lam ρ E μ μ' f g) (hf : SingularAt m f 1) (hg : SingularAt m g 1) :
    ∃ (Y Y' H H' F G : ℂ → ℂ) (δ δ' : ℝ) (a b : ℂ), IsReg m (fun w => coeff m n lam ρ w + E) Y H δ ∧ (∀ w ∈ Om, f w - g w = a * Y w) ∧
      (∀ w ∈ Lo, f (-w) = turnFactor m * ((1 + turnPar μ μ' (turnFactor m * turnFactor |n|)) * f w - turnPar μ μ' (turnFactor m * turnFactor |n|) * g w) ∧
        g (-w) = turnFactor m * (turnPar μ μ' (turnFactor m * turnFactor |n|) * f w + (1 - turnPar μ μ' (turnFactor m * turnFactor |n|)) * g w)) ∧
      IsReg |n| (fun w => coeff |n| m (-lam) ρ w + E) Y' H' δ' ∧ Sol Om (fun w => coeff |n| m (-lam) ρ w + E) F ∧
      Sol Om (fun w => coeff |n| m (-lam) ρ w + E) G ∧ (∀ w ∈ Rp ∪ Lo, F w = f (w + Real.pi * I)) ∧ (∀ w ∈ Rp ∪ Up, F w = μ * f (w - Real.pi * I)) ∧
      (∀ w ∈ Rp ∪ Lo, G w = g (w + Real.pi * I)) ∧ (∀ w ∈ Rp ∪ Up, G w = μ' * g (w - Real.pi * I)) ∧
      ∀ w ∈ Om, F w + turnDir μ μ' (turnFactor m * turnFactor |n|) * G w = b * Y' w := by
  obtain ⟨Y, H, δ, hY⟩ := exists_reg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) n lam ρ E
  have hq := differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)
  have hsing := SingularAt.sub hf hg
  rw [sub_self] at hsing
  obtain ⟨a, ha⟩ := prop_of_singular hq hY ((P.sf.comb P.sg isOpen_Om 1 (-1)).congr isOpen_Om fun w _ => by simp only; ring) hsing
  obtain ⟨h, hT⟩ := P.turn_first (turnFactor_sq m) ha hY.turn
  obtain ⟨F, sF, eF1, eF2⟩ := exists_sharp P.sf P.mf
  obtain ⟨G, sG, eG1, eG2⟩ := exists_sharp P.sg P.mg
  obtain ⟨Y', H', δ', hY'⟩ := exists_reg (abs_nonneg n) m (-lam) ρ E
  have hqs := differentiableOn_coeff (m := |n|) (n := m) (lam := -lam) (ρ := ρ) (E := E)
  rw [← coeff_abs] at sF sG
  have h0 := lo_pt.2
  have hW : LinearTest.wr F G (1 - Real.pi / 2 * I) ≠ 0 := by
    have h1 := deriv_eqOn isOpen_Lo (fun w hw => eF1 w (Or.inr hw)) h0
    have h2 := deriv_eqOn isOpen_Lo (fun w hw => eG1 w (Or.inr hw)) h0
    simp only [deriv_comp_add_const] at h1 h2
    unfold LinearTest.wr
    rw [h1, h2, eF1 _ (Or.inr h0), eG1 _ (Or.inr h0)]
    exact P.wr _ (Up_sub (add_pi_mem_Up h0))
  obtain ⟨a₁, a₂, hab⟩ := sF.exists_comb sG hY'.sol isOpen_Om preconnected_Om hqs (Lo_sub h0) hW
  have hne : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
    by_contra h1
    obtain ⟨h1, h2⟩ := not_or.1 h1
    have hδ := hY'.pos
    have h3 : ((δ' / 2 : ℝ) : ℂ) ∈ Om := Or.inl (by simp only [Rp, mem_ofPred_eq, ofReal_re]; positivity)
    refine hY'.ne h3 (by rw [norm_real, Real.norm_of_nonneg (by positivity)]; linarith) ((hab h3).trans ?_)
    simp only [not_not.1 h1, not_not.1 h2]; ring
  -- the half-turn at the second corner
  obtain ⟨e1, e2⟩ : a₁ * μ * (1 - h) - a₂ * μ' * h = turnFactor m * turnFactor |n| * a₁ ∧
      a₁ * μ * h + a₂ * μ' * (1 + h) = turnFactor m * turnFactor |n| * a₂ := by
    refine comb_unique (sF.mono Lo_sub) (sG.mono Lo_sub) isOpen_Lo h0 hW fun w hw => ?_
    have h1 : -(w + Real.pi * I) ∈ Lo := by
      have := sub_pi_mem_Lo (neg_mem_Up hw)
      rwa [show -w - Real.pi * I = -(w + Real.pi * I) by ring] at this
    obtain ⟨h2, h3⟩ := hT _ h1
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
    linear_combination (-turnFactor m) * h6 + turnFactor m * turnFactor |n| * h7 + a₁ * μ * ((1 - h) * h2 + h * h3) +
      a₂ * μ' * ((1 + h) * h3 - h * h2)
  have hν : ‖turnFactor m * turnFactor |n|‖ = 1 := by rw [norm_mul, norm_turnFactor, norm_turnFactor, one_mul]
  obtain ⟨r1, r2, r3⟩ := turn_unique hμμ hμ1 hν hne e1 e2
  refine ⟨Y, Y', H, H', F, G, δ, δ', a, a₁⁻¹, hY, fun w hw => ha hw, r1 ▸ hT, hY', sF, sG, eF1, eF2, eG1, eG2, fun w hw => ?_⟩
  have h1 := hab hw
  simp only at h1
  rw [h1, r3]
  field_simp

/-- If the same combination of two pairs is regular at the corner, the determinant of the pairs is small there. -/
theorem small_det {x : ℝ} (hx : 0 ≤ x) {q q₁ Y Y₁ H H₁ : ℂ → ℂ} {δ δ₁ : ℝ} {k a a₁ : ℂ} (hY : IsReg x q Y H δ) (hY₁ : IsReg x q₁ Y₁ H₁ δ₁)
    (sf : Sol Om q f) (sg : Sol Om q g) (sf₁ : Sol Om q₁ f₁) (sg₁ : Sol Om q₁ g₁) (h : ∀ w ∈ Om, f w + k * g w = a * Y w)
    (h₁ : ∀ w ∈ Om, f₁ w + k * g₁ w = a₁ * Y₁ w) : Small fun w => f₁ w * g w - f w * g₁ w := by
  have _ := sf; have _ := sf₁
  obtain ⟨C, hC, h2⟩ := hY.size hx sg
  obtain ⟨C₁, hC₁, h3⟩ := hY₁.size hx sg₁
  have hδ := hY.pos; have hδ₁ := hY₁.pos
  refine ⟨‖a₁‖ * (3 / 2 * C) + ‖a‖ * (3 / 2 * C₁), min (δ / 2) (δ₁ / 2), by positivity, by positivity, fun w b1 b2 b3 => ?_⟩
  have c1 : ‖w‖ ≤ δ / 2 := b3.trans (min_le_left _ _)
  have c2 : ‖w‖ ≤ δ₁ / 2 := b3.trans (min_le_right _ _)
  have hx0 : 0 < ‖w‖ := norm_pos_iff.2 b2
  have hw : w ∈ Om := half_mem b1 b2 (by linarith [hY.le])
  have hp : ‖w‖ ^ (1 / 2 + x) * ‖w‖ ^ (-x) = ‖w‖ ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
  have e : f₁ w * g w - f w * g₁ w = a₁ * (Y₁ w * g w) - a * (Y w * g₁ w) := by linear_combination g w * h₁ w hw - g₁ w * h w hw
  have d1 : ‖Y₁ w * g w‖ ≤ 3 / 2 * C * ‖w‖ ^ (1 / 2 : ℝ) := by
    rw [norm_mul, ← hp]
    calc _ ≤ (3 / 2 * ‖w‖ ^ (1 / 2 + x)) * (C * ‖w‖ ^ (-x)) :=
          mul_le_mul (hY₁.upper hw (by linarith)) (h2 w b1 b2 c1) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have d2 : ‖Y w * g₁ w‖ ≤ 3 / 2 * C₁ * ‖w‖ ^ (1 / 2 : ℝ) := by
    rw [norm_mul, ← hp]
    calc _ ≤ (3 / 2 * ‖w‖ ^ (1 / 2 + x)) * (C₁ * ‖w‖ ^ (-x)) :=
          mul_le_mul (hY.upper hw (by linarith)) (h3 w b1 b2 c2) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  change ‖f₁ w * g w - f w * g₁ w‖ ≤ _
  rw [e]
  calc _ ≤ ‖a₁‖ * ‖Y₁ w * g w‖ + ‖a‖ * ‖Y w * g₁ w‖ := by rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
    _ ≤ ‖a₁‖ * (3 / 2 * C * ‖w‖ ^ (1 / 2 : ℝ)) + ‖a‖ * (3 / 2 * C₁ * ‖w‖ ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

/-- **The corners**: two normalised pairs with the same multipliers, for any two parameters, have a determinant with the mean zero over a period. -/
theorem corner_mean (hμμ : μ * μ' = 1) (hμ1 : ‖μ‖ ≠ 1) (P : Pair m n lam ρ E μ μ' f g) (hf : SingularAt m f 1) (hg : SingularAt m g 1)
    (P₁ : Pair m n lam ρ₁ E₁ μ μ' f₁ g₁) (hf₁ : SingularAt m f₁ 1) (hg₁ : SingularAt m g₁ 1) :
    ∃ Φ : ℂ → ℂ, (∀ w ∈ Rp, HasDerivAt Φ (f₁ w * g w - f w * g₁ w) w) ∧ ∀ w ∈ Rp, Φ (w + 2 * Real.pi * I) = Φ w := by
  obtain ⟨Y, Y', H, H', F, G, δ, δ', a, b, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := corner_data hμμ hμ1 P hf hg
  obtain ⟨Z, Z', K, K', F₁, G₁, η, η', c, d, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := corner_data hμμ hμ1 P₁ hf₁ hg₁
  refine period_zero (D := fun w => f₁ w * g w - f w * g₁ w) (D' := fun w => F₁ w * G w - F w * G₁ w)
    ((P₁.sf.1.mul P.sg.1).sub (P.sf.1.mul P₁.sg.1)) ((b5.1.mul a6.1).sub (a5.1.mul b6.1)) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) ?_ ?_
  · obtain ⟨h1, h2⟩ := a3 w hw
    obtain ⟨h3, h4⟩ := b3 w hw
    have h5 := turnFactor_sq m
    rw [h1, h2, h3, h4]
    linear_combination (f₁ w * g w - f w * g₁ w) * h5
  · rw [a7 w hw, a9 w hw, b7 w hw, b9 w hw]
  · rw [a8 w hw, a10 w hw, b8 w hw, b10 w hw]
    linear_combination (f₁ (w - Real.pi * I) * g (w - Real.pi * I) - f (w - Real.pi * I) * g₁ (w - Real.pi * I)) * hμμ
  · exact small_det (Nat.cast_nonneg m) a1 b1 P.sf P.sg P₁.sf P₁.sg (k := -1) (fun w hw => by rw [← a2 w hw]; ring) fun w hw => by rw [← b2 w hw]; ring
  · exact small_det (abs_nonneg n) a4 b4 a5 a6 b5 b6 a11 b11

end HearingSpins.Period
