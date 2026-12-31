/-
"Square-root growth for four outer spins of bounded diameter", Section 5, proof of Lemma (base): the sums of the
propagator over one level and against the inverse weights.
-/
import SquareRootGrowth.DiamSums
import SquareRootGrowth.DiamBaseDuhamel

namespace SquareRootGrowth.Diam.Wave

open Finset

variable {M : ℕ}

/-! ### Power sums -/

lemma psum {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (n : ℕ) : ∑ x ∈ range n, ((x : ℝ) + 1) ^ (s - 1) ≤ 1 / s * (n : ℝ) ^ s := by
  induction n with
  | zero => simp [Real.zero_rpow h0.ne']
  | succ n ih =>
    rw [sum_range_succ]
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h2 : (n : ℝ) ^ s + s * ((n : ℝ) + 1) ^ (s - 1) ≤ ((n : ℝ) + 1) ^ s := by
      have h3 := rpow_one_add_le_one_add_mul_self (s := -(1 / ((n : ℝ) + 1))) (p := s)
        (by rw [neg_le_neg_iff, div_le_one hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) h0.le h1
      have h4 : (n : ℝ) = (n + 1) * (1 + -(1 / ((n : ℝ) + 1))) := by field_simp; ring
      have h5 : 0 ≤ 1 + -(1 / ((n : ℝ) + 1)) := by
        by_contra hc; push Not at hc
        have := mul_neg_of_pos_of_neg hn hc; rw [← h4] at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h6 : ((n : ℝ) + 1) ^ (s - 1) = ((n : ℝ) + 1) ^ s / (n + 1) := by rw [Real.rpow_sub hn, Real.rpow_one]
      have h7 : (n : ℝ) ^ s = ((n : ℝ) + 1) ^ s * (1 + -(1 / ((n : ℝ) + 1))) ^ s := by
        rw [← Real.mul_rpow hn.le h5, ← h4]
      have h8 : 0 < ((n : ℝ) + 1) ^ s := Real.rpow_pos_of_pos hn s
      rw [h6, h7]
      calc _ ≤ ((n : ℝ) + 1) ^ s * (1 + s * -(1 / ((n : ℝ) + 1))) + s * (((n : ℝ) + 1) ^ s / (n + 1)) := by gcongr
        _ = _ := by ring
    have h9 : ((n : ℝ) + 1) ^ (s - 1) ≤ 1 / s * ((n : ℝ) + 1) ^ s - 1 / s * (n : ℝ) ^ s := by
      rw [← mul_sub, one_div, le_inv_mul_iff₀ h0]; linarith
    push_cast; linarith

lemma uu_pow (x : ℕ) : uu x ^ (4 / 3 : ℝ) ≤ ((x : ℝ) + 1) ^ ((1 / 3 : ℝ) - 1) := by
  have hx : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have h1 : uu x ≤ ((x : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by
    unfold uu
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← one_div]
    gcongr; linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
  refine (Real.rpow_le_rpow (uu_nonneg x) h1 (by norm_num)).trans (le_of_eq ?_)
  rw [← Real.rpow_mul hx.le]; norm_num

lemma uu_psum (n : ℕ) : ∑ x ∈ range n, uu x ^ (4 / 3 : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  refine (sum_le_sum fun x _ => uu_pow x).trans ((psum (by norm_num) (by norm_num) n).trans (le_of_eq ?_))
  norm_num

/-! ### One level -/

/-- The sites of the level `p` in the rectangle. -/
def lev (i l p : ℕ) : Finset (ℕ × ℕ) := (range i ×ˢ range l).filter fun q => q.1 + q.2 = p

lemma mem_lev {i l p : ℕ} {q : ℕ × ℕ} : q ∈ lev i l p ↔ (q.1 < i ∧ q.2 < l) ∧ q.1 + q.2 = p := by
  unfold lev; rw [mem_filter, mem_product, mem_range, mem_range]

lemma sum_lev (i l : ℕ) (f : ℕ × ℕ → ℝ) : ∑ q ∈ range i ×ˢ range l, f q = ∑ p ∈ range (i + l), ∑ q ∈ lev i l p, f q :=
  (sum_fiberwise_of_maps_to (fun q hq => by rw [mem_product, mem_range, mem_range] at hq; rw [mem_range]; omega) f).symm

lemma lev_inj (i l p : ℕ) : Set.InjOn (fun q : ℕ × ℕ => q.1) (lev i l p) := fun q hq q' hq' h => by
  have h1 := mem_lev.1 hq; have h2 := mem_lev.1 hq'
  simp only at h
  ext <;> omega

lemma lev_card (i l p : ℕ) : (lev i l p).card ≤ i ∧ (lev i l p).card ≤ p + 1 := by
  constructor
  · refine (card_le_card_of_injOn _ (fun q hq => ?_) (lev_inj i l p)).trans (card_range i).le
    have := mem_lev.1 hq; simp; omega
  · refine (card_le_card_of_injOn _ (fun q hq => ?_) (lev_inj i l p)).trans (card_range (p + 1)).le
    have := mem_lev.1 hq; simp; omega

lemma lev8 (σ : ℤ) (i l p : ℕ) : ∑ q ∈ lev i l p, |gk M σ i l q.1 q.2| ^ 8 ≤ cW M * (i + l) := by
  have hc := cW_pos M
  by_cases hp : i + l ≤ p + 1
  · rw [sum_eq_zero fun q hq => by have := mem_lev.1 hq; omega]; positivity
  push Not at hp
  have h := wave (M := M) (i + l - 2 - p) (σ + i - l) ((lev i l p).image fun q => σ + q.1 - q.2)
  rw [sum_image fun q hq q' hq' h => by
    have h1 := mem_lev.1 hq; have h2 := mem_lev.1 hq'
    have h : σ + q.1 - q.2 = σ + q'.1 - q'.2 := h
    ext <;> omega] at h
  refine le_trans (le_of_eq (sum_congr rfl fun q hq => ?_)) (h.trans ?_)
  · have := mem_lev.1 hq
    unfold gk
    rw [show (i : ℤ) + l - 2 - q.1 - q.2 = ((i + l - 2 - p : ℕ) : ℤ) by omega]
  · have : ((i + l - 2 - p : ℕ) : ℝ) + 1 ≤ i + l := by exact_mod_cast (by omega : i + l - 2 - p + 1 ≤ i + l)
    gcongr

/-- The absolute sum over one level. -/
lemma lev1 (σ : ℤ) (i l p : ℕ) : ∑ q ∈ lev i l p, |gk M σ i l q.1 q.2| ≤
    (cW M * (i + l) * i) ^ (1 / 8 : ℝ) * ((p : ℝ) + 1) ^ (3 / 4 : ℝ) := by
  have hc := cW_pos M
  have h0 : 0 ≤ ∑ q ∈ lev i l p, |gk M σ i l q.1 q.2| := sum_nonneg fun _ _ => abs_nonneg _
  have h1 := pow_sum_le_card_mul_sum_pow (s := lev i l p) (f := fun q => |gk M σ i l q.1 q.2|) (fun _ _ => abs_nonneg _) 7
  have h2 := lev8 (M := M) σ i l p
  obtain ⟨c1, c2⟩ := lev_card i l p
  have c1' : ((lev i l p).card : ℝ) ≤ i := by exact_mod_cast c1
  have c2' : ((lev i l p).card : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast c2
  have h3 : (∑ q ∈ lev i l p, |gk M σ i l q.1 q.2|) ^ 8 ≤ (cW M * (i + l) * i) * ((p : ℝ) + 1) ^ 6 := by
    calc _ ≤ ((lev i l p).card : ℝ) ^ 7 * ∑ q ∈ lev i l p, |gk M σ i l q.1 q.2| ^ 8 := h1
      _ = ((lev i l p).card : ℝ) * ((lev i l p).card : ℝ) ^ 6 * ∑ q ∈ lev i l p, |gk M σ i l q.1 q.2| ^ 8 := by ring
      _ ≤ i * ((p : ℝ) + 1) ^ 6 * (cW M * (i + l)) := by gcongr
      _ = _ := by ring
  have h4 := Real.rpow_le_rpow (pow_nonneg h0 8) h3 (show (0 : ℝ) ≤ 1 / 8 by norm_num)
  have e1 : ((∑ q ∈ lev i l p, |gk M σ i l q.1 q.2|) ^ 8) ^ (1 / 8 : ℝ) = ∑ q ∈ lev i l p, |gk M σ i l q.1 q.2| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  have e2 : (((p : ℝ) + 1) ^ 6) ^ (1 / 8 : ℝ) = ((p : ℝ) + 1) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rwa [e1, Real.mul_rpow (by positivity) (by positivity), e2] at h4

/-! ### The propagator against the inverse weights -/

lemma hold (σ : ℤ) (i l L : ℕ) (v : ℕ → ℝ) (hv : ∀ m, 0 ≤ v m)
    (h : ∑ m ∈ range l, v m ^ (4 / 3 : ℝ) ≤ 3 * (L : ℝ) ^ (1 / 3 : ℝ)) :
    ∑ q ∈ range i ×ˢ range l, gk M σ i l q.1 q.2 ^ 2 * (uu q.1 * v q.2) ≤
      9 * (cW M * (i + l) ^ 2) ^ (1 / 4 : ℝ) * ((i : ℝ) * L) ^ (1 / 4 : ℝ) := by
  have hc := cW_pos M
  have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg (range i ×ˢ range l) (p := 4) (q := 4 / 3)
    (f := fun q => gk M σ i l q.1 q.2 ^ 2) (g := fun q => uu q.1 * v q.2)
    (by rw [Real.holderConjugate_iff]; norm_num) (fun _ _ => sq_nonneg _) (fun q _ => mul_nonneg (uu_nonneg _) (hv _))
  refine h1.trans ?_
  have h2 : ∑ q ∈ range i ×ˢ range l, (gk M σ i l q.1 q.2 ^ 2) ^ (4 : ℝ) ≤ cW M * (i + l) ^ 2 := by
    have e : ∀ q : ℕ × ℕ, (gk M σ i l q.1 q.2 ^ 2) ^ (4 : ℝ) = |gk M σ i l q.1 q.2| ^ 8 := fun q => by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← sq_abs]; ring
    simp only [e]
    rw [sum_lev]
    refine (sum_le_sum fun p _ => lev8 (M := M) σ i l p).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have h3 : ∑ q ∈ range i ×ˢ range l, (uu q.1 * v q.2) ^ (4 / 3 : ℝ) ≤ 9 * ((i : ℝ) * L) ^ (1 / 3 : ℝ) := by
    calc _ = (∑ j ∈ range i, uu j ^ (4 / 3 : ℝ)) * ∑ m ∈ range l, v m ^ (4 / 3 : ℝ) := by
          rw [sum_mul_sum, sum_product]
          exact sum_congr rfl fun j _ => sum_congr rfl fun m _ => Real.mul_rpow (uu_nonneg _) (hv _)
      _ ≤ (3 * (i : ℝ) ^ (1 / 3 : ℝ)) * (3 * (L : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul (uu_psum i) h (sum_nonneg fun m _ => Real.rpow_nonneg (hv m) _) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have h4 : (9 * ((i : ℝ) * L) ^ (1 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) ≤ 9 * ((i : ℝ) * L) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
    have : (9 : ℝ) ^ (1 / (4 / 3) : ℝ) ≤ 9 := by
      calc _ ≤ (9 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 9 := Real.rpow_one 9
    rw [show (1 / 3 * (1 / (4 / 3)) : ℝ) = 1 / 4 by norm_num]
    gcongr
  calc _ ≤ (cW M * (i + l) ^ 2) ^ (1 / 4 : ℝ) * (9 * ((i : ℝ) * L) ^ (1 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) := by
        refine mul_le_mul (Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) h2 (by norm_num))
          (Real.rpow_le_rpow (sum_nonneg fun q _ => Real.rpow_nonneg (mul_nonneg (uu_nonneg _) (hv _)) _) h3 (by norm_num))
          (Real.rpow_nonneg (sum_nonneg fun q _ => Real.rpow_nonneg (mul_nonneg (uu_nonneg _) (hv _)) _) _) (by positivity)
    _ ≤ (cW M * (i + l) ^ 2) ^ (1 / 4 : ℝ) * (9 * ((i : ℝ) * L) ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

/-- `∑ |g|² / D² ≲ (i / K)^{1/4}`, before the powers of `K` are collected. -/
lemma green_weight (σ : ℤ) {S i l : ℕ} (hS : 1 ≤ S) (hl : l ≤ LL S) :
    ∑ q ∈ range i ×ˢ range l, gk M σ i l q.1 q.2 ^ 2 / Do S q.1 q.2 ≤
      36 / S * ((cW M * (i + l) ^ 2) ^ (1 / 4 : ℝ) * ((i : ℝ) * LL S) ^ (1 / 4 : ℝ)) := by
  have hL : ((l : ℝ)) ^ (1 / 3 : ℝ) ≤ (LL S : ℝ) ^ (1 / 3 : ℝ) := by
    have : (l : ℝ) ≤ LL S := by exact_mod_cast hl
    gcongr
  have h1 := hold (M := M) σ i l (LL S) uu uu_nonneg ((uu_psum l).trans (by linarith))
  have h2 := hold (M := M) σ i l (LL S) (fun m => uu (LL S - 1 - m)) (fun m => uu_nonneg _) (by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hl) fun m _ _ => Real.rpow_nonneg (uu_nonneg _) _) ?_
    rw [sum_range_reflect (fun m => uu m ^ (4 / 3 : ℝ))]; exact uu_psum _)
  have h3 : ∀ q ∈ range i ×ˢ range l, gk M σ i l q.1 q.2 ^ 2 / Do S q.1 q.2 ≤
      2 / S * (gk M σ i l q.1 q.2 ^ 2 * (uu q.1 * uu q.2)) +
        2 / S * (gk M σ i l q.1 q.2 ^ 2 * (uu q.1 * uu (LL S - 1 - q.2))) := fun q hq => by
    rw [mem_product, mem_range, mem_range] at hq
    have := inv_Do (i := q.1) hS (hq.2.trans_le hl)
    calc _ = gk M σ i l q.1 q.2 ^ 2 * (1 / Do S q.1 q.2) := by ring
      _ ≤ gk M σ i l q.1 q.2 ^ 2 * (2 / S * (uu q.1 * (uu q.2 + uu (LL S - 1 - q.2)))) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum h3).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show (0 : ℝ) ≤ 2 / S by positivity)
  rw [mul_add] at h4
  refine h4.trans (le_of_eq (by ring))

end SquareRootGrowth.Diam.Wave
