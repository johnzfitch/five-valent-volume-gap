/-
The sine transform of a sequence that is almost constant on long blocks lives at the low frequencies.
-/
import PairingMeasurements.FrameDft

namespace PairingMeasurements.Frame

open Finset

lemma sum_blocks (N Q : ℕ) (f : ℕ → ℝ) : ∑ r ∈ range (N * Q), f r = ∑ q ∈ range Q, ∑ t ∈ range N, f (N * q + t) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

/-- The energy at the low frequencies. -/
theorem step_low {R S N r₁ r₂ : ℕ} (hS : 0 < S) (hSR : S ≤ R) (hN : 0 < N) (hr₁ : 0 < r₁) (hR : N * r₂ ≤ R) {g : ℕ → ℂ} {W : ℕ → ℝ} {wl wh δ : ℝ} (hwl : 0 ≤ wl)
    (hW : ∀ r, N * r₁ ≤ r → r < N * r₂ → wl ≤ W r ∧ W r ≤ wh) (hd : ∀ r, N * r₁ ≤ r → r + 1 < N * r₂ → |W (r + 1) - W r| ≤ δ) {p : ℕ → ℂ}
    (hp : ∀ r, p r = if N * r₁ ≤ r ∧ r < N * r₂ then g (r / N) * W r else 0) :
    (R / 2 * (N * wl ^ 2) - R ^ 3 / (4 * S ^ 2) * (4 * wh ^ 2 + N * δ ^ 2)) * ∑ q ∈ Ico r₁ r₂, ‖g q‖ ^ 2 ≤ ∑ s ∈ range S, ‖Sn R p s‖ ^ 2 := by
  have hR0 : 0 < R := by omega
  let h : ℕ → ℝ := fun q => if r₁ ≤ q ∧ q < r₂ then ‖g q‖ ^ 2 else 0
  have hh : ∀ q, 0 ≤ h q := fun q => by simp only [h]; split_ifs <;> positivity
  have hG : ∀ Q, r₂ ≤ Q → ∑ q ∈ range Q, h q = ∑ q ∈ Ico r₁ r₂, ‖g q‖ ^ 2 := fun Q hQ => by
    simp only [h]; rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext q; simp only [mem_filter, mem_range, mem_Ico]; omega
  set G := ∑ q ∈ Ico r₁ r₂, ‖g q‖ ^ 2 with hGd
  have hG0 : 0 ≤ G := sum_nonneg fun _ _ => sq_nonneg _
  have hmem : ∀ q t, t < N → ((N * r₁ ≤ N * q + t ∧ N * q + t < N * r₂) ↔ (r₁ ≤ q ∧ q < r₂)) := fun q t ht => by
    constructor
    · rintro ⟨a, b⟩
      constructor
      · by_contra hc
        have : N * (q + 1) ≤ N * r₁ := Nat.mul_le_mul_left _ (by omega)
        rw [mul_add] at this; omega
      · by_contra hc
        have : N * r₂ ≤ N * q := Nat.mul_le_mul_left _ (by omega)
        omega
    · rintro ⟨a, b⟩
      have h1 : N * r₁ ≤ N * q := Nat.mul_le_mul_left _ a
      have h2 : N * (q + 1) ≤ N * r₂ := Nat.mul_le_mul_left _ b
      rw [mul_add] at h2; omega
  have hdiv : ∀ q t, t < N → (N * q + t) / N = q := fun q t ht => by rw [Nat.mul_add_div hN, Nat.div_eq_of_lt ht, add_zero]
  have hsq : ∀ q t, t < N → wl ^ 2 * h q ≤ ‖p (N * q + t)‖ ^ 2 ∧ ‖p (N * q + t)‖ ^ 2 ≤ wh ^ 2 * h q := fun q t ht => by
    rw [hp]
    by_cases hc : r₁ ≤ q ∧ q < r₂
    · rw [ite_eq_left ((hmem q t ht).2 hc), hdiv q t ht, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [h]; rw [ite_eq_left hc]
      obtain ⟨a1, a2⟩ := (hmem q t ht).2 hc
      obtain ⟨b1, b2⟩ := hW _ a1 a2
      rw [mul_comm (‖g q‖ ^ 2)]
      exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hwl b1 2) (sq_nonneg _), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hwl.trans b1) b2 2) (sq_nonneg _)⟩
    · rw [ite_eq_right fun h' => hc ((hmem q t ht).1 h')]
      simp only [h]; rw [ite_eq_right hc]; simp
  have p0 : p 0 = 0 := by rw [hp, ite_eq_right]; rintro ⟨a, -⟩; have := Nat.mul_pos hN hr₁; omega
  have pR : p R = 0 := by rw [hp, ite_eq_right]; omega
  -- the total mass
  have low : N * wl ^ 2 * G ≤ ∑ r ∈ range R, ‖p r‖ ^ 2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun r => ‖p r‖ ^ 2) (range_subset_range.2 hR) fun _ _ _ => sq_nonneg _)
    rw [sum_blocks, ← hG r₂ le_rfl, mul_sum]
    refine sum_le_sum fun q _ => ?_
    calc _ = ∑ t ∈ range N, wl ^ 2 * h q := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun t ht => (hsq q t (mem_range.1 ht)).1
  -- the differences
  have dif : ∑ r ∈ range R, ‖p (r + 1) - p r‖ ^ 2 ≤ (4 * wh ^ 2 + N * δ ^ 2) * G := by
    have hRQ : R ≤ N * (R + 1) := by nlinarith
    refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hRQ) fun _ _ _ => sq_nonneg _).trans ?_
    rw [sum_blocks]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have a1 : ∀ q ∈ range (R + 1), ∑ t ∈ range (M + 1), ‖p ((M + 1) * q + t + 1) - p ((M + 1) * q + t)‖ ^ 2 ≤ M * δ ^ 2 * h q + 2 * wh ^ 2 * (h (q + 1) + h q) := fun q _ => by
      rw [sum_range_succ]
      refine add_le_add ?_ ?_
      · calc _ ≤ ∑ t ∈ range M, δ ^ 2 * h q := sum_le_sum fun t ht => ?_
          _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
        have ht := mem_range.1 ht
        rw [add_assoc, hp, hp, hdiv q t (by omega), hdiv q (t + 1) (by omega)]
        by_cases hc : r₁ ≤ q ∧ q < r₂
        · have c1 := (hmem q t (by omega)).2 hc
          have c2 := (hmem q (t + 1) (by omega)).2 hc
          rw [ite_eq_left c1, ite_eq_left c2, ← mul_sub, norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          simp only [h]; rw [ite_eq_left hc, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd _ c1.1 (by omega)) 2) (sq_nonneg _)
        · rw [ite_eq_right fun h' => hc ((hmem q t (by omega)).1 h'), ite_eq_right fun h' => hc ((hmem q (t + 1) (by omega)).1 h')]
          simp only [h]; rw [ite_eq_right hc]; simp
      · have b1 := (hsq q M (by omega)).2
        have b2 := (hsq (q + 1) 0 (by omega)).2
        rw [show (M + 1) * (q + 1) + 0 = (M + 1) * q + M + 1 by ring] at b2
        have b3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (p ((M + 1) * q + M + 1)) (p ((M + 1) * q + M))) 2
        nlinarith [sq_nonneg (‖p ((M + 1) * q + M + 1)‖ - ‖p ((M + 1) * q + M)‖)]
    refine (sum_le_sum a1).trans ?_
    have hr₂ : r₂ ≤ R := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hR
    have a2 : ∑ q ∈ range (R + 1), h (q + 1) ≤ G := by
      have := sum_range_succ' h (R + 1)
      rw [hG _ (by omega)] at this
      linarith [hh 0]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, hG _ (by omega)]
    push_cast
    nlinarith [sq_nonneg wh, sq_nonneg δ, mul_le_mul_of_nonneg_left a2 (sq_nonneg wh), mul_nonneg (sq_nonneg δ) hG0]
  have t1 := parseval_sin hR0 p0 pR
  have t2 := high hS hSR p0 pR
  have t3 : ∑ s ∈ range R, ‖Sn R p s‖ ^ 2 = ∑ s ∈ range S, ‖Sn R p s‖ ^ 2 + ∑ s ∈ Ico S R, ‖Sn R p s‖ ^ 2 := by
    rw [range_eq_Ico, range_eq_Ico, sum_Ico_consecutive _ (Nat.zero_le _) hSR]
  have hR1 : (0 : ℝ) < R := by exact_mod_cast hR0
  have t4 := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ R / 2 by positivity)
  have t5 := mul_le_mul_of_nonneg_left dif (show (0 : ℝ) ≤ R ^ 3 / (4 * S ^ 2) by positivity)
  calc _ = R / 2 * (N * wl ^ 2 * G) - R ^ 3 / (4 * S ^ 2) * ((4 * wh ^ 2 + N * δ ^ 2) * G) := by ring
    _ ≤ _ := by linarith

end PairingMeasurements.Frame
