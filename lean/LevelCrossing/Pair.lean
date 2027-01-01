/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 3.1: two solutions `U`, `V` on the half-plane, given by the series at `z = 0`, and the
condition for a combination `V + x U` to have a multiplier.
-/
import LevelCrossing.Global

namespace LevelCrossing.Loc

open PhaseRule PhaseRule.Connection PhaseRule.LinearTest Complex Ser

theorem sinh_seven : Real.sinh (7 / 5 / 2) ^ 2 ≤ 3 / 5 := by
  have h1 := Real.exp_bound' (x := 7 / 10) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  have h2 : 1 / 2.02 ≤ Real.exp (-(7 / 10)) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (h1.trans (by norm_num))
  have h3 : Real.sinh (7 / 5 / 2) ≤ 0.7625 := by
    rw [Real.sinh_eq, show (7 / 5 / 2 : ℝ) = 7 / 10 by norm_num]; norm_num at h1 h2 ⊢; linarith
  have h4 : 0 ≤ Real.sinh (7 / 5 / 2) := Real.sinh_nonneg_iff.2 (by norm_num)
  nlinarith

/-- A solution near `z = 0` extends to the half-plane. -/
theorem exists_ext {E ρ : ℂ} {f0 : ℂ → ℂ}
    (h0 : ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ G → (∀ w ∈ Ω, ‖sinh (w / 2) ^ 2‖ < 5 / 6) → Sol Ω (cf E ρ) fun w => pw w * f0 w) :
    ∃ f, Sol P0 (cf E ρ) f ∧ Set.EqOn f (fun w => pw w * f0 w) (Bx (1 / 10) 0 (8 / 5)) ∧
      Set.EqOn f (fun w => pw w * f0 w) (Bx (7 / 5) 0 (1 / 10)) := by
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := ode_exists isOpen_P0 convex_P0 (cf_P0 E ρ) (w₀ := ((1 / 20 : ℝ) : ℂ)) (by simp [P0])
    (pw ((1 / 20 : ℝ) : ℂ) * f0 ((1 / 20 : ℝ) : ℂ)) (deriv (fun w => pw w * f0 w) ((1 / 20 : ℝ) : ℂ))
  have key : ∀ {X T c : ℝ}, 1 / 10 ≤ X → 0 < T → Real.sinh (X / 2) ^ 2 ≤ c → T ≤ 8 / 5 → c + T ^ 2 / 4 < 5 / 6 →
      Set.EqOn f (fun w => pw w * f0 w) (Bx X 0 T) := fun {X T c} hX hT h1 h2 h3 => by
    have hsub : Bx X 0 T ⊆ P0 := fun w hw => hw.1
    refine Sol.eqOn (Sol.mono ⟨hf1, hf2⟩ hsub) (h0 _ (isOpen_Bx _ _ _) (fun w hw => (box0 h1 h2 h3 hw).1) fun w hw => (box0 h1 h2 h3 hw).2)
      (isOpen_Bx _ _ _) (convex_Bx _ _ _).isPreconnected ((cf_P0 E ρ).mono hsub) (w₀ := ((1 / 20 : ℝ) : ℂ)) ?_ hf3 hf4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ofReal_re, ofReal_im] <;> linarith
  exact ⟨f, ⟨hf1, hf2⟩, key le_rfl (by norm_num) sinh_tenth le_rfl (by norm_num), key (by norm_num) (by norm_num) sinh_seven (by norm_num) (by norm_num)⟩

theorem periodic_e (a D H w : ℂ) : fe a D H (w + 2 * Real.pi * I) = fe a D H w ∧ fo a D H (w + 2 * Real.pi * I) = -fo a D H w := by
  have h1 : cosh ((w + 2 * Real.pi * I) / 2) = -cosh (w / 2) := by
    rw [show (w + 2 * Real.pi * I) / 2 = w / 2 + Real.pi * I by ring]; exact cosh_add_pi_mul_I _
  simp only [fe, fo, h1, neg_sq, neg_mul, and_self]

/-- **The two solutions** `U`, `V` and their translation. -/
theorem exists_pair {E ρ A B C F : ℂ} (ha : ‖pA E ρ‖ ≤ 1) (hD : ‖pD ρ‖ ≤ 1) (hH : ‖pH ρ‖ ≤ 1) (h : Cross (pA E ρ) (pD ρ) (pH ρ) A B C F) :
    ∃ U V : ℂ → ℂ, Sol P0 (cf E ρ) U ∧ Sol P0 (cf E ρ) V ∧
      Set.EqOn U (fun w => pw w * fU (pA E ρ) (pD ρ) (pH ρ) w) (Bx (7 / 5) 0 (1 / 10)) ∧
      Set.EqOn V (fun w => pw w * fV (pA E ρ) (pD ρ) (pH ρ) w) (Bx (7 / 5) 0 (1 / 10)) ∧
      ∀ x μ : ℂ, -I * (C - Real.pi * I * pA E ρ * A + x * A) = μ * (C + Real.pi * I * pA E ρ * A + x * A) →
        I * (F - Real.pi * I * pA E ρ * B + x * B) = μ * (F + Real.pi * I * pA E ρ * B + x * B) →
          ∀ w ∈ P0, V (w + 2 * Real.pi * I) + x * U (w + 2 * Real.pi * I) = μ * (V w + x * U w) := by
  set a := pA E ρ with haa
  set d := pD ρ with hdd
  set k := pH ρ with hkk
  have cu := conv_uc ha hD hH
  have cv := conv_vc ha hD hH
  have c0 := conv_wc (Or.inl rfl) ha hD hH
  have c1 := conv_wc (Or.inr rfl) ha hD hH
  have su := fun Ω (h1 : IsOpen Ω) (h2 : Ω ⊆ G) h3 => sol_U (E := E) (ρ := ρ) cu h1 h2 h3
  have sv := fun Ω (h1 : IsOpen Ω) (h2 : Ω ⊆ G) h3 => sol_V (E := E) (ρ := ρ) cu cv h1 h2 h3
  obtain ⟨U, hU, hU1, hU2⟩ := exists_ext su
  obtain ⟨V, hV, hV1, hV2⟩ := exists_ext sv
  have sc : ∀ (α β : ℂ) (Ω : Set ℂ), IsOpen Ω → Ω ⊆ G → (∀ w ∈ Ω, ‖cosh (w / 2) ^ 2‖ < 5 / 6) →
      Sol Ω (cf E ρ) fun w => pw w * (α * fe a d k w + β * fo a d k w) := fun α β Ω h1 h2 h3 => by
    refine ((sol_e (E := E) (ρ := ρ) c0 h1 h2 h3).comb (sol_o (E := E) (ρ := ρ) c1 h1 h2 h3) h1 α β).congr h1 fun w _ => ?_
    simp only [← haa, ← hdd, ← hkk]; ring
  have dc : ∀ (α β : ℂ) (σ : ℝ), σ = 1 ∨ σ = -1 → HasDerivAt (fun w => α * fe a d k w + β * fo a d k w) (α * fe1 a d k (pt σ) + β * fo1 a d k (pt σ)) (pt σ) :=
    fun α β σ hσ => ((hfe c0 (by rw [cosh_pt_sq hσ]; norm_num)).const_mul α).fun_add ((hfo c1 (by rw [cosh_pt_sq hσ]; norm_num)).const_mul β)
  have eU : ∀ σ : ℝ, (hσ : σ = 1 ∨ σ = -1) → Set.EqOn U (fun w => pw w * (A * fe a d k w + 2 * rh * B * fo a d k w)) (Bx (1 / 10) (σ * Real.pi) (8 / 5)) :=
    fun σ hσ => continue_to hσ hU su (sc A (2 * rh * B)) (f0' := fU1 a d k) (f1' := fun w => A * fe1 a d k w + 2 * rh * B * fo1 a d k w)
      (hfU cu (by rw [sinh_pt_sq hσ]; norm_num)) (dc _ _ σ hσ) (match_U hσ h).1 (match_U hσ h).2 hU1
  have eV : ∀ σ : ℝ, (hσ : σ = 1 ∨ σ = -1) → Set.EqOn V (fun w => pw w * ((C - 2 * a * pt σ * A) * fe a d k w + 2 * rh * (F - 2 * a * pt σ * B) * fo a d k w))
      (Bx (1 / 10) (σ * Real.pi) (8 / 5)) :=
    fun σ hσ => continue_to hσ hV sv (sc (C - 2 * a * pt σ * A) (2 * rh * (F - 2 * a * pt σ * B))) (f0' := fV1 a d k)
      (f1' := fun w => (C - 2 * a * pt σ * A) * fe1 a d k w + 2 * rh * (F - 2 * a * pt σ * B) * fo1 a d k w)
      (hfV cu cv (pt_mem hσ) (by rw [sinh_pt_sq hσ]; norm_num)) (dc _ _ σ hσ) (match_V hσ h).1 (match_V hσ h).2 hV1
  refine ⟨U, V, hU, hV, hU2, hV2, fun x μ h1 h2 => ?_⟩
  have hW : Sol P0 (cf E ρ) fun w => V w + x * U w := (hV.comb hU isOpen_P0 1 x).congr isOpen_P0 fun w _ => by simp
  have hW2 : Sol P0 (cf E ρ) fun w => μ * (V w + x * U w) := (hW.comb hW isOpen_P0 μ 0).congr isOpen_P0 fun w _ => by simp
  have hW1 : Sol P0 (cf E ρ) fun w => V (w + 2 * Real.pi * I) + x * U (w + 2 * Real.pi * I) := by
    have h3 := hW.shift (2 * Real.pi * I)
    have h4 : {w | w + 2 * Real.pi * I ∈ P0} = P0 := by ext w; simp [P0]
    rw [h4] at h3
    exact h3.congr_coeff fun w _ => cf_per E ρ w
  have hsub : Bx (1 / 10) ((-1 : ℝ) * Real.pi) (8 / 5) ⊆ P0 := fun w hw => hw.1
  refine hW1.eqOn_of_open hW2 isOpen_P0 convex_P0.isPreconnected (cf_P0 E ρ) (isOpen_Bx _ _ _) hsub ⟨((1 / 20 : ℝ) : ℂ) + (((-1 : ℝ) * Real.pi : ℝ) : ℂ) * I, ?_⟩ fun w hw => ?_
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp; try norm_num)
  have hw' : w + 2 * Real.pi * I ∈ Bx (1 / 10) ((1 : ℝ) * Real.pi) (8 / 5) := by
    obtain ⟨g1, g2, g3, g4⟩ := hw
    have e1 : (w + 2 * Real.pi * I).re = w.re := by simp
    have e2 : (w + 2 * Real.pi * I).im = w.im + 2 * Real.pi := by simp
    refine ⟨by rwa [e1], by rwa [e1], ?_, ?_⟩ <;> rw [e2] <;> linarith
  have hneg := (box1 (Or.inr rfl) hw).2.2
  have hp := pw_shift (w := w) (by linarith)
  simp only [eU 1 (Or.inl rfl) hw', eV 1 (Or.inl rfl) hw', eU (-1) (Or.inr rfl) hw, eV (-1) (Or.inr rfl) hw, (periodic_e a d k w).1, (periodic_e a d k w).2, hp]
  have p1 : pt 1 = Real.pi / 2 * I := by simp [pt]
  have p2 : pt (-1) = -(Real.pi / 2 * I) := by simp [pt]
  rw [p1, p2]
  linear_combination (pw w * fe a d k w) * h1 + (pw w * 2 * rh * fo a d k w) * h2

end LevelCrossing.Loc
