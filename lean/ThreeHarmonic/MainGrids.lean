/-
A strict comparison of two limits passes to the finite levels at the same common spin and the same second smallest outer spin.
-/
import FixedDifferences.Main

namespace ThreeHarmonic.MainGrids

open HalfStrip VolumeGap FixedDifferences Filter Topology

/-- The number `a` of a family differs from `B + 1` by a bounded amount. -/
theorem pairSum_near {m dn : ℕ} {lam : ℤ} {S o₂ o₃ o₄ o₅ : ℕ} (h : IsFamily m dn lam S o₂ o₃ o₄ o₅) :
    |(pairSum o₂ o₃ : ℝ) - (secondSmallest o₂ o₃ o₄ o₅ + 1)| ≤ 2 * m + dn + lam.natAbs := by
  obtain ⟨-, -, h1, h2, h3⟩ := h
  have h4 := HalfStrip.Op.secondSmallest_mem o₂ o₃ o₄ o₅
  have key : ((o₂ : ℤ) + o₃ - 2 * secondSmallest o₂ o₃ o₄ o₅).natAbs ≤ 2 * m + dn + lam.natAbs := by
    rw [Int.abs_eq_natAbs] at h1 h2
    omega
  have key' : |((o₂ : ℝ) + o₃ - 2 * secondSmallest o₂ o₃ o₄ o₅)| ≤ 2 * m + dn + lam.natAbs := by
    have h5 : (((o₂ : ℤ) + o₃ - 2 * secondSmallest o₂ o₃ o₄ o₅).natAbs : ℝ) ≤ ((2 * m + dn + lam.natAbs : ℕ) : ℝ) := by exact_mod_cast key
    rw [Nat.cast_natAbs, Int.cast_abs] at h5
    push_cast at h5 ⊢
    exact h5
  rw [pairSum, show ((o₂ : ℝ) + o₃) / 2 + 1 - (secondSmallest o₂ o₃ o₄ o₅ + 1) = ((o₂ : ℝ) + o₃ - 2 * secondSmallest o₂ o₃ o₄ o₅) / 2 by ring,
    abs_div, abs_two]
  linarith [abs_nonneg ((o₂ : ℝ) + o₃ - 2 * secondSmallest o₂ o₃ o₄ o₅)]

/-- The numbers `c_a` of two families with the same common spin and the same second smallest spin are close. -/
theorem ratio_near (K : ℝ) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) : ∃ B₀ : ℕ, ∀ S B o₂ o₃ : ℕ, B₀ ≤ B → |(pairSum o₂ o₃ : ℝ) - (B + 1)| ≤ K →
    ratio S B B ≤ M → |ratio S o₂ o₃ - ratio S B B| ≤ ε := by
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (|K| + |K| * M / ε)
  refine ⟨B₀, fun S B o₂ o₃ hB h hr => ?_⟩
  have h1 : (B₀ : ℝ) ≤ B := by exact_mod_cast hB
  have hK := abs_nonneg K
  have h2 : pairSum B B = (B : ℝ) + 1 := by unfold pairSum; ring
  have h3 : 0 < pairSum o₂ o₃ := by unfold pairSum; positivity
  set P := pairSum o₂ o₃
  have h4 : 0 ≤ |K| * M / ε := by positivity
  have h5 : |K| * M / ε < P := by linarith [(abs_le.1 h).1, le_abs_self K]
  have h6 : ratio S o₂ o₃ = ratio S B B * √((B + 1) / P) := by
    rw [ratio, ratio, h2, Real.sqrt_div (by positivity)]
    change _ / √P = _
    have : √((B : ℝ) + 1) ≠ 0 := by positivity
    have : √P ≠ 0 := by positivity
    field_simp
  have h7 : |√((B + 1) / P) - 1| ≤ |K| / P := by
    have h8 : 0 ≤ √((B + 1) / P) := Real.sqrt_nonneg _
    have h9 : √((B + 1) / P) ^ 2 = (B + 1) / P := Real.sq_sqrt (by positivity)
    have h10 : |(√((B + 1) / P) - 1) * (√((B + 1) / P) + 1)| ≤ |K| / P := by
      rw [show (√((B + 1) / P) - 1) * (√((B + 1) / P) + 1) = -((P - (B + 1)) / P) by
        rw [show ∀ r : ℝ, (r - 1) * (r + 1) = r ^ 2 - 1 from fun r => by ring, h9]; field_simp; ring, abs_neg, abs_div, abs_of_pos h3]
      exact div_le_div_of_nonneg_right (h.trans (le_abs_self K)) h3.le
    rw [abs_mul, abs_of_pos (by linarith : 0 < √((B + 1) / P) + 1)] at h10
    nlinarith [abs_nonneg (√((B + 1) / P) - 1)]
  have h11 : 0 ≤ ratio S B B := by unfold ratio; positivity
  rw [h6, show ratio S B B * √((B + 1) / P) - ratio S B B = ratio S B B * (√((B + 1) / P) - 1) by ring, abs_mul, abs_of_nonneg h11]
  calc ratio S B B * |√((B + 1) / P) - 1| ≤ M * (|K| / P) := mul_le_mul hr h7 (abs_nonneg _) hM.le
    _ ≤ ε := by
      rw [div_lt_iff₀ hε] at h5
      rw [← mul_div_assoc, div_le_iff₀ h3]
      linarith

theorem secondSmallest_pred (B : ℕ) : secondSmallest B B B (B - 1) = B := by
  have h1 : [B, B, B, B - 1].mergeSort (· ≤ ·) = [B - 1, B, B, B] := by
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => Nat.le_antisymm) ?_ ?_ ?_
    · simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (by simpa using fun a b c => Nat.le_trans)
        (by simpa using Nat.le_total) [B, B, B, B - 1]
    · simp
    · exact (List.mergeSort_perm _ _).trans (List.perm_append_comm (l₁ := [B, B, B]) (l₂ := [B - 1]))
  rw [secondSmallest, h1]
  rfl

theorem grids {m dn : ℕ} {lam : ℤ} {c : ℝ} (hc : 0 < c) (h : sigma (0 : ℕ) ((1 : ℕ) / 2) (1 : ℤ) (Even 1) c 0 < sigma m (dn / 2) lam (Even dn) c 0) :
    ∃ δ > (0 : ℝ), ∃ B₀ : ℕ, ∀ S B o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ →
      IsFamily 0 1 1 S B B B (B - 1) → secondSmallest o₂ o₃ o₄ o₅ = B → B₀ ≤ B → |ratio S B B - c| ≤ δ →
        level (gridMatrix 2 2 S B B B (B - 1)) 0 < level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) 0 := by
  set s := sigma (0 : ℕ) ((1 : ℕ) / 2) (1 : ℤ) (Even 1) c 0
  set t := sigma m (dn / 2) lam (Even dn) c 0
  have hk : 0 < 2 * √2 / c := by positivity
  have hε : 0 < 2 * √2 / c * (t - s) / 3 := by have := sub_pos.2 h; positivity
  obtain ⟨δ₁, hδ₁, a₁, h1⟩ := levels_limit 0 1 1 hc 0 hε
  obtain ⟨δ₂, hδ₂, a₂, h2⟩ := levels_limit m dn lam hc 0 hε
  obtain ⟨B₁, hB₁⟩ := ratio_near (2 * m + dn + lam.natAbs) (M := c + δ₂) (by positivity) (half_pos hδ₂)
  obtain ⟨B₂, hB₂⟩ := exists_nat_ge (max a₁ (a₂ + (2 * m + dn + lam.natAbs)))
  refine ⟨min δ₁ (δ₂ / 2), by positivity, max B₁ B₂, fun S B o₂ o₃ o₄ o₅ hf hf' hB hle hr => ?_⟩
  have h3 := pairSum_near hf
  rw [hB] at h3
  have h4 : (B₂ : ℝ) ≤ B := by exact_mod_cast (le_max_right _ _).trans hle
  have h5 : pairSum B B = (B : ℝ) + 1 := by unfold pairSum; ring
  have h6 := (le_max_left _ _).trans hB₂
  have h7 := (le_max_right _ _).trans hB₂
  have h8 := (h1 S B B B (B - 1) hf' (by linarith) (hr.trans (min_le_left _ _))).2
  have h9 : |ratio S B B - c| ≤ δ₂ / 2 := hr.trans (min_le_right _ _)
  have h10 := hB₁ S B o₂ o₃ ((le_max_left _ _).trans hle) h3 (by linarith [(abs_le.1 h9).2])
  have h11 := (h2 S o₂ o₃ o₄ o₅ hf (by linarith [(abs_le.1 h3).1]) (by
    have := abs_sub_le (ratio S o₂ o₃) (ratio S B B) c
    linarith)).2
  rw [secondSmallest_pred] at h8
  rw [hB] at h11
  have hS : (0 : ℝ) < S := by exact_mod_cast hf.1.1
  have hBp : (0 : ℝ) < B := by exact_mod_cast hf'.1.2.1
  have hden : (0 : ℝ) < (S : ℝ) / 2 * √((B : ℝ) / 2) := by positivity
  refine (div_lt_div_iff_of_pos_right hden).1 ?_
  have h12 : _ - 2 * √2 / c * s ≤ _ := (abs_le.1 h8).2
  have h13 : _ ≤ _ - 2 * √2 / c * t := (abs_le.1 h11).1
  have h14 : 2 * √2 / c * (t - s) = 2 * √2 / c * t - 2 * √2 / c * s := by ring
  linarith

end ThreeHarmonic.MainGrids
