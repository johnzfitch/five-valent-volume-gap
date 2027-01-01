/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.4, part 4: the local equation in one sector (`sector_local`): a vector that is close to an exact wave in a window
satisfies `ψ(1 + l) + ψ(1 + k) = τ` on a smaller window.
-/
import ConservedQuantity.DigamSec

namespace ConservedQuantity.Digam

open Finset PairingMeasurements PairingMeasurements.Radial PairingMeasurements.Wave SectorRow

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ}

theorem sector_local (al be Δ C₀ T : ℝ) (hbe : |be| ≤ al) (hsig : be + Δ = al) (hT : 0 ≤ T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D D' P P', Par al be Δ D → Two D D' P P' →
    ∀ L, |L - Real.log D.n| ≤ C₀ / D.n → ∀ (t τ : ℝ) (c : ℂ), |t| ≤ 1 → ‖c‖ ≤ 1 → |τ| ≤ T * (2 + Real.log D.n) → (c = 0 ∨ τ = L + mm (ga D) (2 * t)) →
      ∀ (v z : ℕ → ℂ) (m₀ m₁ Λ s δ : ℝ), 0 < m₀ → 2 ≤ Λ → 0 ≤ s → nr D v ≤ 1 → nr D z ≤ 1 → (∀ i < D.n, v i ≠ 0 → m₀ ≤ 1 + (i : ℝ) ∧ 1 + (i : ℝ) ≤ m₁) →
        ∑ κ ∈ range D.n, ‖tv D P v κ‖ ^ 2 / (1 + (κ : ℝ)) ≤ s ^ 2 →
        nr D (fun i => if m₀ / Λ < 1 + (i : ℝ) ∧ 1 + (i : ℝ) < Λ * m₁ then z i - c * ew D t i else 0) ≤ δ →
          ‖Bd D P τ v z‖ ≤ C * (2 + Real.log D.n) ^ 2 * (1 / m₀ + 1 / D.n + s + δ + 1 / Λ) := by
  obtain ⟨C₁, hC₁, h1⟩ := form_wave al be Δ C₀ hbe
  obtain ⟨C₂, hC₂, h2⟩ := nr_ew al be Δ 1 hbe
  have ha : 0 ≤ al := (abs_nonneg _).trans hbe
  have hla : 0 ≤ Real.log (2 + 2 * al) := Real.log_nonneg (by linarith)
  set K₁ : ℝ := 2 * (Real.log (2 + 2 * al) + 1) + T with hK₁
  refine ⟨C₁ + K₁ + 4 * (2 * al + 1) * (1 + C₂), by positivity, fun D D' P P' hD h L hL t τ c ht hc hτ hcτ v z m₀ m₁ Λ s δ hm hΛ hs hv1 hz1 hv hsv hδ => ?_⟩
  have hn1 : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hl : 0 ≤ Real.log D.n := Real.log_nonneg hn1
  set q : ℝ := 2 + Real.log D.n with hq
  have hq1 : 1 ≤ q := by linarith
  have hqq : q ≤ q ^ 2 := by nlinarith
  classical
  let x₁ : ℕ → ℂ := fun i => if m₀ / Λ < 1 + (i : ℝ) ∧ 1 + (i : ℝ) < Λ * m₁ then z i - c * ew D t i else 0
  let x₂ : ℕ → ℂ := fun i => if m₀ / Λ < 1 + (i : ℝ) ∧ 1 + (i : ℝ) < Λ * m₁ then 0 else z i - c * ew D t i
  have hz : z = fun i => c * ew D t i + (x₁ i + x₂ i) := funext fun i => by
    simp only [x₁, x₂]; split_ifs <;> ring
  have hsig' : D.sig = D.al + 1 := by unfold Dat.sig; linarith [hD.al, hD.be, hD.CA]
  have hV0 := nr_nonneg (D := D) v
  have hδ0 : 0 ≤ δ := (nr_nonneg _).trans hδ
  have hΛ0 : 0 < Λ := by linarith
  -- the wave
  have b1 : ‖c * Bd D P τ v (ew D t)‖ ≤ C₁ * q * (1 / m₀ + 1 / D.n + s) := by
    rcases hcτ with h0 | h0
    · rw [h0, zero_mul, norm_zero]; positivity
    · rw [norm_mul, h0]
      have a := h1 D D' P P' hD h L hL t ht v m₀ s hm hs (fun i hi hi0 => (hv i hi hi0).1) hsv
      refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans (a.trans ?_)
      have : (1 / m₀ + 1 / (D.n : ℝ)) * nr D v ≤ 1 / m₀ + 1 / D.n := mul_le_of_le_one_right (by positivity) hv1
      gcongr
  -- the near part
  have b2 : ‖Bd D P τ v x₁‖ ≤ K₁ * q * δ := by
    have a := form_crude h.sys (τ := τ) (N := (2 + 2 * al) * D.n) (fun i hi => ?_) (fun κ hκ => ?_) v x₁
    · refine a.trans ?_
      rw [Real.log_mul (by positivity) (by positivity)]
      have e1 : 2 * (Real.log (2 + 2 * al) + Real.log D.n + 1) + |τ| ≤ K₁ * q := by
        rw [hK₁]
        have : Real.log (2 + 2 * al) + Real.log D.n + 1 ≤ (Real.log (2 + 2 * al) + 1) * q := by rw [hq]; nlinarith [mul_nonneg hla hl]
        linarith
      have e2 : nr D v * nr D x₁ ≤ δ := (mul_le_of_le_one_left (nr_nonneg _) hv1).trans hδ
      exact mul_le_mul e1 e2 (mul_nonneg hV0 (nr_nonneg _)) (by positivity)
    · have : ((i + 1 : ℕ) : ℝ) ≤ D.n := by exact_mod_cast hi
      push_cast at this
      refine ⟨D.ell_nonneg i, ?_⟩
      unfold Dat.ell; rw [hD.al]; nlinarith
    · have : ((κ + 1 : ℕ) : ℝ) ≤ D.n := by exact_mod_cast hκ
      push_cast at this
      refine ⟨by rw [← h.ell_eq]; exact D'.ell_nonneg κ, ?_⟩
      unfold Dat.kay; rw [hsig', hD.al, hD.be]
      have := (abs_le.1 hbe).1
      nlinarith
  -- the far part
  have b3 : ‖Bd D P τ v x₂‖ ≤ 4 * (2 * al + 1) * (1 + C₂) * q ^ 2 * (1 / Λ) := by
    have a := form_far hD.al h.sys hsig' (τ := τ) hΛ (v := v) (z := x₂) fun i hi j hj hi0 hj0 => by
      obtain ⟨u1, u2⟩ := hv i hi hi0
      have hb : ¬(m₀ / Λ < 1 + (j : ℝ) ∧ 1 + (j : ℝ) < Λ * m₁) := fun hb => hj0 (by simp only [x₂]; rw [ite_eq_left hb])
      rw [not_and_or, not_lt, not_lt] at hb
      rcases hb with hb | hb
      · left; rw [le_div_iff₀ hΛ0] at hb; linarith
      · right; exact (mul_le_mul_of_nonneg_left u2 hΛ0.le).trans hb
    have e1 : nr D x₂ ≤ 1 + C₂ * q := by
      have a1 : nr D x₂ ≤ nr D (fun i => z i + (-c) * ew D t i) := nr_mono fun i _ => by
        simp only [x₂]; split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · rw [neg_mul, ← sub_eq_add_neg]
      refine a1.trans ((nr_add _ _).trans (add_le_add hz1 ?_))
      rw [nr_smul, norm_neg]
      exact (mul_le_of_le_one_left (nr_nonneg _) hc).trans (h2 D hD t ht)
    have e2 : nr D v * nr D x₂ ≤ (1 + C₂) * q := by
      refine (mul_le_of_le_one_left (nr_nonneg _) hv1).trans (e1.trans ?_)
      nlinarith
    refine a.trans ((mul_le_mul_of_nonneg_left e2 (by positivity)).trans (le_of_eq (by ring)))
  have e : Bd D P τ v z = c * Bd D P τ v (ew D t) + (Bd D P τ v x₁ + Bd D P τ v x₂) := by
    conv_lhs => rw [hz]
    rw [Bd_add τ v (fun i => c * ew D t i) (fun i => x₁ i + x₂ i), Bd_smul, Bd_add]
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add b1 ((norm_add_le _ _).trans (add_le_add b2 b3))).trans ?_)
  have p1 : 0 ≤ 1 / m₀ + 1 / (D.n : ℝ) + s := by positivity
  have p2 : 0 ≤ 1 / Λ := by positivity
  have p3 : 0 ≤ 4 * (2 * al + 1) * (1 + C₂) := by positivity
  have p4 : 0 ≤ K₁ := by positivity
  have r1 : C₁ * q * (1 / m₀ + 1 / D.n + s) ≤ C₁ * q ^ 2 * (1 / m₀ + 1 / D.n + s) := by gcongr
  have r2 : K₁ * q * δ ≤ K₁ * q ^ 2 * δ := by gcongr
  generalize 4 * (2 * al + 1) * (1 + C₂) = K₃ at *
  generalize 1 / m₀ + 1 / (D.n : ℝ) + s = x at *
  have r3 : 0 ≤ q ^ 2 * (C₁ * (δ + 1 / Λ) + K₁ * (x + 1 / Λ) + K₃ * (x + δ)) := by positivity
  calc _ ≤ C₁ * q ^ 2 * x + (K₁ * q ^ 2 * δ + K₃ * q ^ 2 * (1 / Λ)) := by linarith
    _ ≤ C₁ * q ^ 2 * x + (K₁ * q ^ 2 * δ + K₃ * q ^ 2 * (1 / Λ)) + q ^ 2 * (C₁ * (δ + 1 / Λ) + K₁ * (x + 1 / Λ) + K₃ * (x + δ)) := le_add_of_nonneg_right r3
    _ = _ := by ring

end ConservedQuantity.Digam
