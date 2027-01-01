/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Lemma 2.1: products and Wronskians of the decaying solutions
`U` and `V`, from their behaviour for large `Re w`.
-/
import PhaseRule.LinearTestTail

namespace PhaseRule.LinearTest

open Complex Filter Topology Set

variable {ρ σ : ℝ} {S S' : Set ℂ} {U V Φ Ψ : ℂ → ℂ}

/-- The two factors cancel up to `ρ e^w / 4`. -/
def Dual (ρ : ℝ) (Φ Ψ : ℂ → ℂ) : Prop := ∀ w, ‖Φ w * Ψ w‖ = ρ * Real.exp w.re / 4

/-- The product of two decaying solutions. -/
theorem Tail.prod (hρ : 0 < ρ) (hU : Tail ρ 1 S U Φ) (hV : Tail ρ σ S' V Ψ) (hD : Dual ρ Φ Ψ) :
    ∃ C X, 0 ≤ C ∧ ∀ w ∈ S ∩ S', X ≤ w.re → ‖U w‖ * ‖V w‖ ≤ C * Real.exp (-w.re) := by
  obtain ⟨C, X, hC, h1⟩ := hU
  obtain ⟨C', X', hC', h2⟩ := hV
  refine ⟨4 / ρ * ((1 + C) * (1 + C')), max 0 (max X X'), by positivity, fun w hw hX => ?_⟩
  have h0 : 0 ≤ w.re := (le_max_left _ _).trans hX
  have hX := (le_max_right _ _).trans hX
  have h3 := (h1 w hw.1 ((le_max_left _ _).trans hX)).1
  have h4 := (h2 w hw.2 ((le_max_right _ _).trans hX)).1
  have h5 : Real.exp (-w.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have b : ∀ {z : ℂ} {D : ℝ}, 0 ≤ D → ‖z - 1‖ ≤ D * Real.exp (-w.re) → ‖z‖ ≤ 1 + D := fun {z D} hD h => by
    have := norm_add_le (z - 1) 1
    rw [sub_add_cancel, norm_one] at this
    nlinarith
  have h6 : (‖U w‖ * ‖V w‖) * (ρ * Real.exp w.re / 4) ≤ (1 + C) * (1 + C') := by
    rw [← hD w]
    calc _ = ‖U w * Φ w‖ * ‖V w * Ψ w‖ := by simp only [norm_mul]; ring
      _ ≤ _ := mul_le_mul (b hC h3) (b hC' h4) (norm_nonneg _) (by positivity)
  have h7 : ρ * Real.exp w.re / 4 * (4 / ρ * Real.exp (-w.re)) = 1 := by
    rw [Real.exp_neg]; field_simp
  calc ‖U w‖ * ‖V w‖ = (‖U w‖ * ‖V w‖) * (ρ * Real.exp w.re / 4) * (4 / ρ * Real.exp (-w.re)) := by rw [mul_assoc, h7, mul_one]
    _ ≤ (1 + C) * (1 + C') * (4 / ρ * Real.exp (-w.re)) := by gcongr
    _ = _ := by ring

theorem exists_large (hρ : 0 < ρ) (A X t : ℝ) : ∃ w : ℂ, w.im = t ∧ X ≤ w.re ∧ 0 ≤ w.re ∧ 1 < w.re ∧ A < ρ * Real.exp w.re / 4 := by
  have h1 : Tendsto (fun x => ρ * Real.exp x / 4) atTop atTop := (Real.tendsto_exp_atTop.const_mul_atTop hρ).atTop_div_const (by norm_num)
  obtain ⟨x, h2, h3, h4⟩ := ((h1.eventually_gt_atTop A).and ((eventually_ge_atTop X).and (eventually_gt_atTop 1))).exists
  exact ⟨⟨x, t⟩, rfl, h3, by simp only; linarith, h4, h2⟩

/-- The decaying solutions on neighbouring lines are independent. -/
theorem Tail.wr_ne (hρ : 0 < ρ) (hU : Tail ρ 1 S U Φ) (hV : Tail ρ (-1) S' V Ψ) {t : ℝ} (ht : ∀ w : ℂ, w.im = t → w ∈ S ∩ S') :
    ∃ w ∈ Hp, wr U V w ≠ 0 := by
  obtain ⟨C, X, hC, h1⟩ := hU
  obtain ⟨C', X', hC', h2⟩ := hV
  obtain ⟨w, a1, a2, a3, a4, a5⟩ := exists_large hρ ((C + C') * ρ / 8 + (1 + C) * C' + C * (1 + C')) (max X X') t
  refine ⟨w, a4, fun h => ?_⟩
  obtain ⟨b1, b2⟩ := h1 w (ht w a1).1 ((le_max_left _ _).trans a2)
  obtain ⟨b3, b4⟩ := h2 w (ht w a1).2 ((le_max_right _ _).trans a2)
  set a := U w * Φ w - 1 with ha
  set d := V w * Ψ w - 1 with hd
  set z : ℂ := ρ * exp w / 8 with hz
  set c := deriv U w * Φ w + (1 : ℝ) * z with hc
  set b := deriv V w * Ψ w + ((-1 : ℝ) : ℂ) * z with hb
  have hzn : ‖z‖ = ρ * Real.exp w.re / 8 := by
    rw [hz, norm_div, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg hρ.le]; simp
  have e : 2 * z = -(a * z) - z * d - (1 + a) * b + c * (1 + d) := by
    have h3 : wr U V w * (Φ w * Ψ w) = 0 := by rw [h, zero_mul]
    unfold wr at h3
    have e1 : U w * Φ w = 1 + a := by rw [ha]; ring
    have e2 : V w * Ψ w = 1 + d := by rw [hd]; ring
    have e3 : deriv U w * Φ w = c - z := by rw [hc]; push_cast; ring
    have e4 : deriv V w * Ψ w = b + z := by rw [hb]; push_cast; ring
    have h4 : (U w * Φ w) * (deriv V w * Ψ w) - (deriv U w * Φ w) * (V w * Ψ w) = 0 := by linear_combination h3
    rw [e1, e2, e3, e4] at h4
    linear_combination h4
  have h5 : Real.exp (-w.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have pz : ∀ {x : ℂ} {D : ℝ}, ‖x‖ ≤ D * Real.exp (-w.re) → ‖x‖ * ‖z‖ ≤ D * ρ / 8 := fun {x D} h => by
    rw [hzn]
    calc ‖x‖ * (ρ * Real.exp w.re / 8) ≤ D * Real.exp (-w.re) * (ρ * Real.exp w.re / 8) := by gcongr
      _ = _ := by rw [Real.exp_neg]; field_simp
  have ha1 : ‖1 + a‖ ≤ 1 + C := (norm_add_le _ _).trans (by rw [norm_one]; nlinarith)
  have hd1 : ‖1 + d‖ ≤ 1 + C' := (norm_add_le _ _).trans (by rw [norm_one]; nlinarith)
  have h6 : ‖2 * z‖ ≤ (C * ρ / 8 + C' * ρ / 8 + (1 + C) * C') + C * (1 + C') := by
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [norm_neg, norm_mul]; exact pz b1
    · rw [norm_mul, mul_comm]; exact pz b3
    · rw [norm_mul]; exact mul_le_mul ha1 b4 (norm_nonneg _) (by positivity)
    · rw [norm_mul]; exact mul_le_mul b2 hd1 (norm_nonneg _) (by positivity)
  rw [norm_mul, hzn] at h6
  simp only [RCLike.norm_ofNat] at h6
  linarith

/-- If `Y Φ` is small and `Y' Φ` is bounded on a line where `V` decays, then a constant Wronskian of `Y` and `V` vanishes. -/
theorem wr_zero_of_small (hρ : 0 < ρ) {Y : ℂ → ℂ} {W : ℂ} (hY : ∃ C X : ℝ, 0 ≤ C ∧ ∀ w ∈ S, X ≤ w.re → ‖Y w * Φ w‖ ≤ C * Real.exp (-w.re) ∧
    ‖deriv Y w * Φ w‖ ≤ C) (hV : Tail ρ (-1) S' V Ψ) (hD : Dual ρ Φ Ψ) {t : ℝ} (ht : ∀ w : ℂ, w.im = t → w ∈ S ∩ S') (hW : ∀ w ∈ Hp, wr Y V w = W) :
    W = 0 := by
  obtain ⟨C, X, hC, h1⟩ := hY
  obtain ⟨C', X', hC', h2⟩ := hV
  by_contra hW0
  have hWn : 0 < ‖W‖ := norm_pos_iff.2 hW0
  obtain ⟨w, a1, a2, a3, a4, a5⟩ := exists_large hρ ((C * (C' + ρ / 8) + C * (1 + C')) / ‖W‖) (max X X') t
  obtain ⟨b1, b2⟩ := h1 w (ht w a1).1 ((le_max_left _ _).trans a2)
  obtain ⟨b3, b4⟩ := h2 w (ht w a1).2 ((le_max_right _ _).trans a2)
  have h5 : Real.exp (-w.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hzn : ‖(ρ * exp w / 8 : ℂ)‖ = ρ * Real.exp w.re / 8 := by
    rw [norm_div, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg hρ.le]; simp
  have c1 : ‖deriv V w * Ψ w‖ ≤ C' + ρ * Real.exp w.re / 8 := by
    have := norm_sub_le (deriv V w * Ψ w + ((-1 : ℝ) : ℂ) * (ρ * exp w / 8)) (((-1 : ℝ) : ℂ) * (ρ * exp w / 8))
    rw [add_sub_cancel_right] at this
    refine this.trans (add_le_add b4 (le_of_eq ?_))
    rw [norm_mul, hzn]; simp
  have c2 : ‖V w * Ψ w‖ ≤ 1 + C' := by
    have := norm_add_le (V w * Ψ w - 1) 1
    rw [sub_add_cancel, norm_one] at this
    nlinarith
  have h6 : ‖W‖ * (ρ * Real.exp w.re / 4) ≤ C * (C' + ρ / 8) + C * (1 + C') := by
    rw [← hD w, ← hW w a4, ← norm_mul]
    unfold wr
    rw [show (Y w * deriv V w - deriv Y w * V w) * (Φ w * Ψ w) = (Y w * Φ w) * (deriv V w * Ψ w) - (deriv Y w * Φ w) * (V w * Ψ w) by ring]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ C * Real.exp (-w.re) * (C' + ρ * Real.exp w.re / 8) := mul_le_mul b1 c1 (norm_nonneg _) (by positivity)
        _ = C * (Real.exp (-w.re) * C' + ρ / 8 * (Real.exp (-w.re) * Real.exp w.re)) := by ring
        _ ≤ C * (1 * C' + ρ / 8 * 1) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; gcongr
        _ = _ := by ring
    · rw [norm_mul]; exact mul_le_mul b2 c2 (norm_nonneg _) hC
  rw [div_lt_iff₀ hWn] at a5
  linarith

end PhaseRule.LinearTest
