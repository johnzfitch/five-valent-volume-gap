/-
"Two Reflections at Fixed Common Spin", the low levels, part 12: sums over the sources in the coordinates (diagonal, row), and the assumptions `Small` for a vector
whose image under the grid matrix is small.
-/
import TwoReflections.LowBound

namespace TwoReflections.Low

open Finset Real VolumeGap Mode

variable {S m dn x y z w : ℕ} {lam : ℤ} {M D : ℝ}

/-- A sum over the sources. -/
lemma sum_src {β : Type*} [AddCommMonoid β] (hS : 0 < S) {H : ℤ × ℤ → β} (hH : ∀ p, ¬(p ∈ gridSite S x y z w ∧ HalfStrip.isSource S p = true) → H p = 0) {Z : ℕ}
    (hZ : ∀ n ≤ S, ∀ k, Z ≤ k → H (srcSite S n k) = 0) : ∑ p : gridSite S x y z w, H p = ∑ n ∈ range (S + 1), ∑ k ∈ range Z, H (srcSite S n k) := by
  rw [sum_coe_sort (gridSite S x y z w) H, ← sum_product']
  symm
  refine sum_bij_ne_zero (fun q _ _ => srcSite S q.1 q.2) (fun q _ h => ?_) (fun q _ _ q' _ _ h => ?_) (fun p hp h => ?_) fun _ _ _ => rfl
  · by_contra h1; exact h (hH _ fun h2 => h1 h2.1)
  · unfold srcSite at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact Prod.ext (by omega) (by omega)
  · have h1 : HalfStrip.isSource S p = true := by by_contra h2; exact h (hH p fun h3 => h2 h3.2)
    obtain ⟨k, hk⟩ := exists_src hS hp h1
    have hn := (site_facts hS hp).2.1
    refine ⟨(dia S p, k), ?_, by rw [← hk]; exact h, hk.symm⟩
    rw [mem_product, mem_range, mem_range]
    refine ⟨Nat.lt_succ_of_le hn, ?_⟩
    by_contra h2
    exact h (by rw [hk]; exact hZ _ hn _ (not_lt.1 h2))

/-- A sum over outputs. -/
lemma sum_out_le {Q : ℤ × ℤ → ℝ} (hQ : ∀ p, 0 ≤ Q p) (Z : ℕ) [∀ n k, Decidable (outSite S n k ∈ gridSite S x y z w)] :
    ∑ n ∈ range (S + 1), ∑ k ∈ range Z, (if outSite S n k ∈ gridSite S x y z w then Q (outSite S n k) else 0) ≤ ∑ p ∈ gridSite S x y z w, Q p := by
  rw [← sum_product' (f := fun n k => if outSite S n k ∈ gridSite S x y z w then Q (outSite S n k) else 0), ← sum_filter]
  rw [← sum_image (s := (range (S + 1) ×ˢ range Z).filter fun q => outSite S q.1 q.2 ∈ gridSite S x y z w) (g := fun q => outSite S q.1 q.2) (f := Q)]
  · exact sum_le_sum_of_subset_of_nonneg (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      exact (mem_filter.1 hq).2) fun p _ _ => hQ p
  · intro q _ q' _ h
    unfold outSite at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact Prod.ext (by omega) (by omega)

lemma sq_amp {F : ℤ × ℤ → ℝ} {n : ℕ} (hn : n ≤ S) (k : ℕ) : F (srcSite S n k) ^ 2 = amp S F n k ^ 2 / (rk S k * S.choose n) := by
  have h1 : (0 : ℝ) < S.choose n := by exact_mod_cast Nat.choose_pos hn
  have h2 := rk_pos S k
  unfold amp
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt h2.le, sq_sqrt h1.le, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]
  field_simp

/-- The norm in the coordinates. -/
lemma norm_amp (hS : 0 < S) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {Z : ℕ} (hZ : ∀ n ≤ S, ∀ k, Z ≤ k → amp S F n k = 0) :
    ∑ p : gridSite S x y z w, F p ^ 2 = ∑ n ∈ range (S + 1), ∑ k ∈ range Z, amp S F n k ^ 2 / (rk S k * S.choose n) := by
  rw [sum_src (H := fun p => F p ^ 2) hS (fun p hp => by rw [hF p hp]; ring) (Z := Z) fun n hn k hk => by rw [sq_amp hn, hZ n hn k hk]; simp]
  exact sum_congr rfl fun n hn => sum_congr rfl fun k _ => sq_amp (Nat.lt_succ_iff.1 (mem_range.1 hn)) k

/-- **The assumptions `Small`.** -/
theorem small_of (hS : 0 < S) (hd : S % 2 = (z + w) % 2) (P : Pat S lam x y z w M D) (hM : 8 * D ≤ M) (hL : 0 < Real.log M) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F)
    (h1 : ∑ p : gridSite S x y z w, F p ^ 2 = Real.log M) {c : ℝ}
    (h2 : ∑ p : gridSite S x y z w, (∑ q : gridSite S x y z w, gridMatrix 2 2 S x y z w p q * F q) ^ 2 ≤ (c * (2 * M / Real.log M)) ^ 2 * Real.log M) :
    Small S x y z w M ((S + 1) * 2 ^ S * (1 + 4 * c ^ 2)) F ⌊2 * M⌋₊ := by
  classical
  have hD := P.one
  have hM0 : 0 < M := by linarith
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hz : ∀ n ≤ S, ∀ k, ⌊2 * M⌋₊ ≤ k → amp S F n k = 0 := fun n _ k hk => by
    by_contra h
    have h3 := (src_le hF h).1
    have r1 := abs_le.1 P.left
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h4 := Nat.lt_floor_add_one (2 * M)
    have h5 : ((⌊2 * M⌋₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    unfold pl at h3; linarith
  have hch : ∀ n, n ∈ range (S + 1) → 0 < (S.choose n : ℝ) ∧ (S.choose n : ℝ) ≤ 2 ^ S := fun n hn =>
    ⟨by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hn)), by exact_mod_cast Nat.choose_le_two_pow S n⟩
  have cs : ∀ f : ℕ → ℝ, (∑ n ∈ range (S + 1), f n) ^ 2 ≤ (S + 1) * ∑ n ∈ range (S + 1), f n ^ 2 := fun f => by
    have := sq_sum_le_card_mul_sum_sq (s := range (S + 1)) (f := f)
    rw [card_range] at this; push_cast at this; exact this
  refine ⟨hF, hz, (Nat.floor_le (by positivity)).trans (by linarith), ?_, ?_⟩
  · rw [norm_amp hS hF hz] at h1
    have h3 : ∑ k ∈ range ⌊2 * M⌋₊, T S (amp S F) k ^ 2 / rk S k ≤ ∑ k ∈ range ⌊2 * M⌋₊, ∑ n ∈ range (S + 1), (S + 1) * 2 ^ S * (amp S F n k ^ 2 / (rk S k * S.choose n)) :=
      sum_le_sum fun k _ => by
        have hr := rk_pos S k
        rw [div_le_iff₀ hr]
        unfold T
        refine (cs _).trans ?_
        rw [mul_sum, sum_mul]
        refine sum_le_sum fun n hn => ?_
        obtain ⟨c1, c2⟩ := hch n hn
        rw [sq_abs, show (S + 1 : ℝ) * 2 ^ S * (amp S F n k ^ 2 / (rk S k * S.choose n)) * rk S k = (S + 1) * (amp S F n k ^ 2 * (2 ^ S / S.choose n)) by field_simp]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) ((one_le_div c1).2 c2)) (by positivity)
    refine h3.trans ?_
    rw [sum_comm]
    simp only [← mul_sum]
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ hL.le
    exact le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg c])
  · set AF : ℤ × ℤ → ℝ := fun p => if hp : p ∈ gridSite S x y z w then ∑ q : gridSite S x y z w, gridMatrix 2 2 S x y z w ⟨p, hp⟩ q * F q else 0 with hAF
    have h3 : ∑ p ∈ gridSite S x y z w, AF p ^ 2 ≤ (c * (2 * M / Real.log M)) ^ 2 * Real.log M := by
      rw [← sum_coe_sort (gridSite S x y z w) fun p => AF p ^ 2]
      refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) h2
      rw [hAF]; simp only [Subtype.coe_eta, p.2, ↓reduceDIte]
    have h4 : ∑ k ∈ range ⌊2 * M⌋₊, (rk S k + 1 / 2) * G S x y z w (amp S F) k ^ 2 ≤ ∑ k ∈ range ⌊2 * M⌋₊, ∑ n ∈ range (S + 1),
        (S + 1) * 2 ^ S * (if outSite S n k ∈ gridSite S x y z w then AF (outSite S n k) ^ 2 else 0) := sum_le_sum fun k _ => by
      have hr := rk_pos S k
      have h5 : G S x y z w (amp S F) k ^ 2 ≤ (S + 1) * ∑ n ∈ range (S + 1), (if outSite S n k ∈ gridSite S x y z w then |Low.out S x y z w (amp S F) n k| else 0) ^ 2 := by
        unfold G; convert cs _
      refine (mul_le_mul_of_nonneg_left h5 (by linarith)).trans ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨c1, c2⟩ := hch n hn
      split_ifs with hp
      · have h6 := out_eq hS hF hd hp
        have h7 : AF (outSite S n k) ^ 2 = 4 * (rk S k + 1 / 2) * (Low.out S x y z w (amp S F) n k) ^ 2 / S.choose n := by rw [← h6, hAF]; simp only [hp, ↓reduceDIte]
        rw [h7, sq_abs]
        have h8 : (S + 1 : ℝ) * 2 ^ S * (4 * (rk S k + 1 / 2) * Low.out S x y z w (amp S F) n k ^ 2 / S.choose n) =
            (rk S k + 1 / 2) * ((S + 1) * Low.out S x y z w (amp S F) n k ^ 2) * (4 * (2 ^ S / S.choose n)) := by field_simp
        rw [h8]
        exact le_mul_of_one_le_right (by positivity) (by have := (one_le_div c1).2 c2; linarith)
      · simp
    refine h4.trans ?_
    rw [sum_comm]
    simp only [← mul_sum]
    have h5 := (sum_out_le (S := S) (x := x) (y := y) (z := z) (w := w) (Q := fun p => AF p ^ 2) (fun p => sq_nonneg _) ⌊2 * M⌋₊).trans h3
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
    have h6 : (c * (2 * M / Real.log M)) ^ 2 * Real.log M = 4 * c ^ 2 * (M ^ 2 / Real.log M) := by field_simp; ring
    rw [h6, mul_div_assoc, mul_assoc _ (1 + 4 * c ^ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)

end TwoReflections.Low
