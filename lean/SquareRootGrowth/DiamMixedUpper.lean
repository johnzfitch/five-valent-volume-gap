/-
"Square-root growth for four outer spins of bounded diameter", Section 3: the energy of a Lipschitz function which is
supported on labels comparable to `√b`.
-/
import SquareRootGrowth.DiamMixedChain

namespace SquareRootGrowth.Diam

open Finset VolumeGap Matrix

lemma starkLink_zero (N m : ℕ) : starkLink N m 0 = 0 := by unfold starkLink starkSq; simp
lemma starkLink_top (N m : ℕ) : starkLink N m N = 0 := by unfold starkLink starkSq; simp

lemma starkLink_le {N m i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) : starkLink N m i ≤ (m : ℝ) + N := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i : ℝ) ≤ N := by exact_mod_cast hiN
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold starkLink starkSq
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have hu : (1 : ℝ) ≤ m + i := by linarith
  have hub : (m : ℝ) + i ≤ m + N := by linarith
  have hmu : (m : ℝ) ≤ m + i := by linarith
  generalize (m : ℝ) + N = b at *
  generalize (m : ℝ) + i = u at *
  rw [div_le_iff₀ (by nlinarith)]
  have a1 : b ^ 2 - u ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg u]
  have a2 : u ^ 2 - (m : ℝ) ^ 2 ≤ 4 * u ^ 2 - 1 := by nlinarith [sq_nonneg (m : ℝ)]
  exact mul_le_mul a1 a2 (by nlinarith) (sq_nonneg b)

lemma starkLink_ge {N m i : ℕ} (hu : 1 ≤ m + i) (hiN : i ≤ N) :
    ((m : ℝ) + N) / 2 - ((m + i : ℕ) : ℝ) ^ 2 / (2 * ((m : ℝ) + N)) -
      ((m : ℝ) + N) * m ^ 2 / (2 * ((m + i : ℕ) : ℝ) ^ 2) ≤ starkLink N m i := by
  have h1 : (1 : ℝ) ≤ ((m + i : ℕ) : ℝ) := by exact_mod_cast hu
  have h2 : ((m + i : ℕ) : ℝ) ≤ (m : ℝ) + N := by exact_mod_cast (by omega : m + i ≤ m + N)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (m : ℝ) ≤ ((m + i : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + i)
  unfold starkLink starkSq
  rw [show (m : ℝ) + i = ((m + i : ℕ) : ℝ) by push_cast; ring]
  generalize (m : ℝ) + N = b at *
  generalize ((m + i : ℕ) : ℝ) = u at *
  have hb : 0 < b := by linarith
  have hu0 : 0 < u := by linarith
  set p := u ^ 2 / b ^ 2 with hp
  set r := (m : ℝ) ^ 2 / u ^ 2 with hr
  have hp0 : 0 ≤ p := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one (by positivity)]; gcongr
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; gcongr
  have e : b / 2 - u ^ 2 / (2 * b) - b * (m : ℝ) ^ 2 / (2 * u ^ 2) = b / 2 * (1 - p - r) := by
    rw [hp, hr]; field_simp
  rw [e]
  rcases le_or_gt (1 - p - r) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (Real.sqrt_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_
  have e2 : (b ^ 2 - u ^ 2) * (u ^ 2 - (m : ℝ) ^ 2) = b ^ 2 * u ^ 2 * ((1 - p) * (1 - r)) := by
    rw [hp, hr]; field_simp
  rw [e2, le_div_iff₀ (by nlinarith)]
  have h4 : (1 - p - r) ^ 2 ≤ (1 - p) * (1 - r) := by nlinarith [mul_nonneg hp0 hr0]
  have h5 := sq_nonneg (1 - p - r)
  calc (b / 2 * (1 - p - r)) ^ 2 * (4 * u ^ 2 - 1) ≤ (b / 2 * (1 - p - r)) ^ 2 * (4 * u ^ 2) := by
        gcongr; linarith
    _ = b ^ 2 * u ^ 2 * (1 - p - r) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- The energy as a Dirichlet form and a potential. -/
lemma enX_split (N m : ℕ) (f : ℕ → ℝ) : enX N m f =
    ∑ i ∈ range (N - 1), starkLink N m (i + 1) * (f (i + 1) - f i) ^ 2 +
      ∑ i ∈ range N, ((N : ℝ) - 1 - starkLink N m i - starkLink N m (i + 1)) * f i ^ 2 := by
  have e := sum_links N (fun i => starkLink N m i) (fun i => f i ^ 2) (starkLink_zero N m) (starkLink_top N m)
  have e1 : ∑ i ∈ range (N - 1), starkLink N m (i + 1) * (f (i + 1) - f i) ^ 2 =
      ∑ i ∈ range (N - 1), starkLink N m (i + 1) * (f i ^ 2 + f (i + 1) ^ 2) -
        2 * ∑ i ∈ range (N - 1), starkLink N m (i + 1) * (f i * f (i + 1)) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ range N, ((N : ℝ) - 1 - starkLink N m i - starkLink N m (i + 1)) * f i ^ 2 =
      ((N : ℝ) - 1) * ∑ i ∈ range N, f i ^ 2 -
        ∑ i ∈ range N, (starkLink N m i + starkLink N m (i + 1)) * f i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e1, e2, ← e]; unfold enX; ring

/-- **The upper bound of the energy**, for a function bounded by `1`, with the Lipschitz constant `L` and with support
in the labels between `α` and `β`. -/
lemma enX_upper {N m β : ℕ} {α L : ℝ} (hα : 1 ≤ α) (f : ℕ → ℝ) (h1 : ∀ i, |f i| ≤ 1)
    (hL : ∀ i, |f (i + 1) - f i| ≤ L) (hs : ∀ i, f i ≠ 0 → α ≤ ((m + i : ℕ) : ℝ) ∧ m + i ≤ β) :
    enX N m f ≤ (β + 1) * (((m : ℝ) + N) * L ^ 2 + ((β + 1) ^ 2 / ((m : ℝ) + N) + ((m : ℝ) + N) * m ^ 2 / α ^ 2)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : enX 0 m f = 0 := by simp [enX]
    rw [this]; positivity
  have hbr : (0 : ℝ) < (m : ℝ) + N := by exact_mod_cast (show 0 < m + N by omega)
  have hsub : ∀ n, ((range n).filter fun i => m + i ≤ β).card ≤ β + 1 := fun n => by
    refine (card_le_card (fun i hi => mem_range.2 ?_)).trans (card_range (β + 1)).le
    have := (mem_filter.1 hi).2; omega
  have count : ∀ (n : ℕ) (g : ℕ → ℝ) (V : ℝ), 0 ≤ V → (∀ i ∈ range n, g i ≤ if m + i ≤ β then V else 0) →
      ∑ i ∈ range n, g i ≤ (β + 1) * V := fun n g V hV h => by
    refine (sum_le_sum h).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsub n) hV
  rw [enX_split, mul_add]
  refine add_le_add (count _ _ _ (by positivity) fun i hi => ?_) (count _ _ _ (by positivity) fun i hi => ?_)
  · have hi := mem_range.1 hi
    split_ifs with h
    · have h2 : (f (i + 1) - f i) ^ 2 ≤ L ^ 2 := sq_le_sq' (abs_le.1 (hL i)).1 (abs_le.1 (hL i)).2
      exact mul_le_mul (starkLink_le (by omega) (by omega)) h2 (sq_nonneg _) hbr.le
    · have a1 : f i = 0 := by by_contra h0; exact h (hs i h0).2
      have a2 : f (i + 1) = 0 := by by_contra h0; have := (hs _ h0).2; omega
      rw [a1, a2]; simp
  · have hi := mem_range.1 hi
    by_cases h0 : f i = 0
    · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      split_ifs <;> positivity
    obtain ⟨g1, g2⟩ := hs i h0
    rw [ite_eq_left g2]
    have hu : 1 ≤ m + i := by exact_mod_cast hα.trans g1
    have k1 := starkLink_ge (N := N) hu hi.le
    have k2 := starkLink_ge (N := N) (m := m) (i := i + 1) (by omega) hi
    have hf : f i ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h1 i)
    have g3 : ((m + i : ℕ) : ℝ) ≤ β := by exact_mod_cast g2
    have g4 : ((m + (i + 1) : ℕ) : ℝ) ≤ β + 1 := by exact_mod_cast (by omega : m + (i + 1) ≤ β + 1)
    have g5 : α ≤ ((m + (i + 1) : ℕ) : ℝ) := g1.trans (by exact_mod_cast (by omega : m + i ≤ m + (i + 1)))
    have b1 : ((m + i : ℕ) : ℝ) ^ 2 / (2 * ((m : ℝ) + N)) ≤ (β + 1) ^ 2 / (2 * ((m : ℝ) + N)) := by
      gcongr; linarith
    have b2 : ((m + (i + 1) : ℕ) : ℝ) ^ 2 / (2 * ((m : ℝ) + N)) ≤ (β + 1) ^ 2 / (2 * ((m : ℝ) + N)) := by gcongr
    have b3 : ((m : ℝ) + N) * m ^ 2 / (2 * ((m + i : ℕ) : ℝ) ^ 2) ≤ ((m : ℝ) + N) * m ^ 2 / (2 * α ^ 2) := by gcongr
    have b4 : ((m : ℝ) + N) * m ^ 2 / (2 * ((m + (i + 1) : ℕ) : ℝ) ^ 2) ≤ ((m : ℝ) + N) * m ^ 2 / (2 * α ^ 2) := by gcongr
    have e1 : (β + 1 : ℝ) ^ 2 / ((m : ℝ) + N) = 2 * ((β + 1) ^ 2 / (2 * ((m : ℝ) + N))) := by field_simp
    have e2 : ((m : ℝ) + N) * m ^ 2 / α ^ 2 = 2 * (((m : ℝ) + N) * m ^ 2 / (2 * α ^ 2)) := by field_simp
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hV : (N : ℝ) - 1 - starkLink N m i - starkLink N m (i + 1) ≤
        (β + 1) ^ 2 / ((m : ℝ) + N) + ((m : ℝ) + N) * m ^ 2 / α ^ 2 := by rw [e1, e2]; linarith
    have hV0 : 0 ≤ (β + 1 : ℝ) ^ 2 / ((m : ℝ) + N) + ((m : ℝ) + N) * m ^ 2 / α ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_right hV (sq_nonneg _)).trans (mul_le_of_le_one_right hV0 hf)

end SquareRootGrowth.Diam
