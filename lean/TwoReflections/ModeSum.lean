/-
"Two Reflections at Fixed Common Spin", the quasi-mode: sums over the sites of the grid.
-/
import TwoReflections.ModeRight

namespace TwoReflections.Mode

open Finset Real VolumeGap

/-- A sum over the sites of a function of the row. -/
lemma sum_sites {S x y z w : ℕ} {G : ℤ → ℝ} (hG : ∀ r, 0 ≤ G r) :
    ∑ q ∈ gridSite S x y z w, G (q.1 + q.2) ≤ (S + 1) * ∑ r ∈ Icc (0 : ℤ) (x + y + z + w), G r := by
  have h1 : ∑ q ∈ gridSite S x y z w, G (q.1 + q.2) = ∑ e ∈ (gridSite S x y z w).image fun q => (q.1 + q.2, dia S q), G e.1 := by
    rw [sum_image]
    intro q hq q' hq' h
    simp only [Prod.mk.injEq] at h
    have a1 := mem_gridSite.1 hq
    have a2 := mem_gridSite.1 hq'
    obtain ⟨h2, h3⟩ := h
    unfold dia at h3
    refine Prod.ext ?_ ?_ <;> omega
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg (t := Icc (0 : ℤ) (x + y + z + w) ×ˢ range (S + 1)) (fun e he => ?_) fun e _ _ => hG _).trans (le_of_eq ?_)
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    have a1 := mem_gridSite.1 hq
    rw [mem_product, mem_Icc, mem_range]
    unfold dia
    dsimp only
    omega
  · rw [sum_product]
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [← mul_sum]; push_cast; ring

/-- The sum of `1 / (|j| + 1)²` over the integers. -/
noncomputable def zz : ℝ := ∑' j : ℤ, 1 / (|(j : ℝ)| + 1) ^ 2

lemma summable_zz : Summable fun j : ℤ => 1 / (|(j : ℝ)| + 1) ^ 2 := by
  have h : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using h
  · simpa using h

lemma zz_nonneg : 0 ≤ zz := tsum_nonneg fun _ => by positivity

lemma sum_shift (s : Finset ℤ) (c : ℤ) : ∑ r ∈ s, 1 / (|((r - c : ℤ) : ℝ)| + 1) ^ 2 ≤ zz := by
  have h : ∑ r ∈ s, 1 / (|((r - c : ℤ) : ℝ)| + 1) ^ 2 = ∑ j ∈ s.image fun r => r - c, 1 / (|(j : ℝ)| + 1) ^ 2 := by
    rw [sum_image fun a _ b _ h => by simpa using h]
  rw [h]
  exact summable_zz.sum_le_tsum _ fun _ _ => by positivity

/-- The sum of the squares of the errors. -/
theorem sum_error {S x y z w M : ℕ} (hS : 0 < S) (hM : 1 ≤ M) : ∑ q ∈ gridSite S x y z w,
    ((if row q ≤ 3 * √M then 1 / (M : ℝ) else 0) + 1 / √M * (1 / row q ^ 2 + 1 / (|(M : ℝ) - row q| + 1) ^ 2)) ≤ (S + 1) * (13 + 32 * zz) * (1 / √M) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs : 0 < √(M : ℝ) := sqrt_pos.2 hM0
  have hs1 : 1 ≤ √(M : ℝ) := one_le_sqrt.2 hM1
  have hss : √(M : ℝ) * √M = M := mul_self_sqrt hM0.le
  let G : ℤ → ℝ := fun r => (if ((r : ℝ) ≤ 12 * √M) then 1 / (M : ℝ) else 0) + 16 * (1 / √M) * (1 / (|((r - 0 : ℤ) : ℝ)| + 1) ^ 2 + 1 / (|((r - (4 * M - 2) : ℤ) : ℝ)| + 1) ^ 2)
  have hG : ∀ r, 0 ≤ G r := fun r => by
    refine add_nonneg ?_ (by positivity)
    split_ifs <;> positivity
  have h1 : ∀ q ∈ gridSite S x y z w, ((if row q ≤ 3 * √M then 1 / (M : ℝ) else 0) + 1 / √M * (1 / row q ^ 2 + 1 / (|(M : ℝ) - row q| + 1) ^ 2)) ≤ G (q.1 + q.2) := fun q hq => by
    obtain ⟨-, -, p1, p2, -, -, -, hr⟩ := site_facts hS hq
    have e : row q = (((q.1 + q.2 : ℤ) : ℝ) + 2) / 4 := by unfold row; push_cast; ring
    have hr0 : (0 : ℝ) ≤ ((q.1 + q.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ q.1 + q.2)
    rw [e]
    generalize q.1 + q.2 = r at *
    refine add_le_add ?_ ?_
    · split_ifs with c1 c2 c2
      · exact le_rfl
      · exact absurd (by linarith) c2
      · positivity
      · exact le_rfl
    · have g1 : 1 / (((r : ℝ) + 2) / 4) ^ 2 ≤ 16 * (1 / (|((r - 0 : ℤ) : ℝ)| + 1) ^ 2) := by
        rw [sub_zero, abs_of_nonneg hr0, div_pow, one_div_div, mul_one_div]
        refine div_le_div₀ (by norm_num) (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      have g2 : 1 / (|(M : ℝ) - ((r : ℝ) + 2) / 4| + 1) ^ 2 ≤ 16 * (1 / (|((r - (4 * M - 2) : ℤ) : ℝ)| + 1) ^ 2) := by
        have g3 : |((r - (4 * M - 2) : ℤ) : ℝ)| = 4 * |(M : ℝ) - ((r : ℝ) + 2) / 4| := by
          rw [← abs_of_pos (show (0 : ℝ) < 4 by norm_num), ← abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num), ← abs_neg]
          push_cast; congr 1; ring
        rw [g3, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have g4 := abs_nonneg ((M : ℝ) - ((r : ℝ) + 2) / 4)
        have := pow_le_pow_left₀ (by positivity) (show 4 * |(M : ℝ) - ((r : ℝ) + 2) / 4| + 1 ≤ 4 * (|(M : ℝ) - ((r : ℝ) + 2) / 4| + 1) by linarith) 2
        linarith [show (4 * (|(M : ℝ) - ((r : ℝ) + 2) / 4| + 1)) ^ 2 = 16 * (|(M : ℝ) - ((r : ℝ) + 2) / 4| + 1) ^ 2 by ring]
      calc _ ≤ 1 / √M * (16 * (1 / (|((r - 0 : ℤ) : ℝ)| + 1) ^ 2) + 16 * (1 / (|((r - (4 * M - 2) : ℤ) : ℝ)| + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add g1 g2) (by positivity)
        _ = _ := by ring
  refine (sum_le_sum h1).trans ((sum_sites hG).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
  have k1 : ∑ r ∈ Icc (0 : ℤ) (x + y + z + w), (if ((r : ℝ) ≤ 12 * √M) then 1 / (M : ℝ) else 0) ≤ 13 * (1 / √M) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have c1 : (Finset.card ((Icc (0 : ℤ) (x + y + z + w)).filter fun r : ℤ => (r : ℝ) ≤ 12 * √M)) ≤ ⌊12 * √(M : ℝ)⌋₊ + 1 := by
      refine (card_le_card (t := Icc (0 : ℤ) (⌊12 * √(M : ℝ)⌋₊ : ℤ)) fun r hr => ?_).trans (by simp)
      obtain ⟨h2, h3⟩ := mem_filter.1 hr
      have h4 := (mem_Icc.1 h2).1
      refine mem_Icc.2 ⟨h4, ?_⟩
      have h5 : ((r.toNat : ℕ) : ℝ) = r := by exact_mod_cast Int.toNat_of_nonneg h4
      have h6 : r.toNat ≤ ⌊12 * √(M : ℝ)⌋₊ := Nat.le_floor (by rw [h5]; exact h3)
      omega
    have c2 : (((Icc (0 : ℤ) (x + y + z + w)).filter fun r : ℤ => (r : ℝ) ≤ 12 * √M).card : ℝ) ≤ 13 * √M := by
      have c3 : (((Icc (0 : ℤ) (x + y + z + w)).filter fun r : ℤ => (r : ℝ) ≤ 12 * √M).card : ℝ) ≤ (⌊12 * √(M : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast c1
      have := Nat.floor_le (show 0 ≤ 12 * √(M : ℝ) by positivity)
      linarith
    refine (mul_le_mul_of_nonneg_right c2 (by positivity)).trans_eq ?_
    nth_rewrite 2 [← hss]
    field_simp
  have k2 := sum_shift (Icc (0 : ℤ) (x + y + z + w)) 0
  have k3 := sum_shift (Icc (0 : ℤ) (x + y + z + w)) (4 * M - 2)
  have k4 := mul_le_mul_of_nonneg_left (add_le_add k2 k3) (show 0 ≤ 16 * (1 / √(M : ℝ)) by positivity)
  refine (add_le_add k1 k4).trans (le_of_eq ?_)
  ring

end TwoReflections.Mode
