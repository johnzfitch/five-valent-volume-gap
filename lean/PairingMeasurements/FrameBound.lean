/-
**The frame bound**, with constants that depend only on the parameters of the sector and on the bound of the energy.
-/
import PairingMeasurements.FrameMain

namespace PairingMeasurements.Frame

open Finset Radial SectorRow Box Wave

lemma tiny {X b : ℝ} (hX : 0 ≤ X) (hb : 0 < b) : ∃ t : ℝ, 0 < t ∧ ∀ t', 0 ≤ t' → t' ≤ t → X * t' ≤ b := by
  refine ⟨b / (X + 1), by positivity, fun t' h0 h => ?_⟩
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

/-- The labels near the two ends. -/
def isBad (n l i : ℕ) : Prop := i < l ∨ (n : ℝ) ≤ 32 * (1 + i)

open Classical in
lemma bad_sum {n l : ℕ} (hn : 0 < n) : ∑ i ∈ range n with isBad n l i, 1 / (1 + (i : ℝ)) ≤ l + 32 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∀ i ∈ (range n).filter (isBad n l), 1 / (1 + (i : ℝ)) ≤ (if i < l then 1 else 0) + 32 / n := fun i hi => by
    have hx : (0 : ℝ) < 1 + i := by positivity
    rcases (mem_filter.1 hi).2 with h | h
    · rw [ite_eq_left h]
      have : 1 / (1 + (i : ℝ)) ≤ 1 := by rw [div_le_one hx]; linarith [i.cast_nonneg (α := ℝ)]
      have : 0 < 32 / (n : ℝ) := by positivity
      linarith
    · have : 1 / (1 + (i : ℝ)) ≤ 32 / n := by rw [div_le_div_iff₀ hx hn']; linarith
      split_ifs <;> linarith
  refine (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by split_ifs <;> positivity).trans ?_)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_div_cancel₀ _ hn'.ne']
  have : ((range n).filter (· < l)).card ≤ (range l).card := card_le_card fun i hi => mem_range.2 (mem_filter.1 hi).2
  rw [card_range] at this
  have : (((range n).filter (· < l)).card : ℝ) ≤ l := by exact_mod_cast this
  linarith

/-- The geometry of the blocks. -/
lemma geometry {n k m r₁ r₂ R l : ℕ} {η L lam : ℝ} (hη : 0 < η) (hη1 : 2 ^ k * η ≤ 1) (hn : 12 ≤ n) (hm : m = n / 4) (hr₁ : r₁ = ⌈lam / (2 ^ k * η)⌉₊ + 1) (hlam : 0 ≤ lam)
    (hr₂ : r₂ = ⌊(Real.log (1 + (m : ℝ)) - 1) / (2 ^ k * η)⌋₊) (hl : l = ⌈Real.exp (lam + 2)⌉₊) (hL : L = η * R) (hLn : Real.log n - 1 ≤ L) :
    2 ^ k * r₂ ≤ R ∧ lam ≤ r₁ * (2 ^ k * η) ∧ r₂ * (2 ^ k * η) ≤ Real.log (1 + (m : ℝ)) - 1 ∧ ∀ i ∈ range n \ lab m (2 ^ k * η) r₁ r₂, isBad n l i := by
  set ζ := 2 ^ k * η with hζd
  have hζ : 0 < ζ := by positivity
  have hm3 : 3 ≤ m := by omega
  have hm4 : (n : ℝ) ≤ 4 * (1 + m) := by exact_mod_cast (by omega : n ≤ 4 * (1 + m))
  have hmn : 1 + (m : ℝ) ≤ n := by exact_mod_cast (by omega : 1 + m ≤ n)
  have hx1 : 1 ≤ Real.log (1 + (m : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    linarith [Real.exp_one_lt_d9]
  have a1 : r₂ * ζ ≤ Real.log (1 + (m : ℝ)) - 1 := by
    rw [← le_div_iff₀ hζ, hr₂]; exact Nat.floor_le (div_nonneg (by linarith) hζ.le)
  have a2 : Real.log (1 + (m : ℝ)) - 1 < (r₂ + 1) * ζ := by
    rw [← div_lt_iff₀ hζ, hr₂]; exact Nat.lt_floor_add_one _
  have a3 : lam ≤ r₁ * ζ := by
    have := Nat.le_ceil (lam / ζ)
    rw [div_le_iff₀ hζ] at this
    rw [hr₁]; push_cast; nlinarith
  have a4 : r₁ * ζ ≤ lam + 2 := by
    have := Nat.ceil_lt_add_one (div_nonneg hlam hζ.le)
    have h2 := mul_lt_mul_of_pos_right this hζ
    rw [add_mul, div_mul_cancel₀ _ hζ.ne'] at h2
    rw [hr₁]; push_cast; nlinarith
  refine ⟨?_, a3, a1, fun i hi => ?_⟩
  · have h1 := Real.log_le_log (by positivity) hmn
    have h2 : ((2 ^ k * r₂ : ℕ) : ℝ) * η ≤ R * η := by push_cast; rw [hζd] at a1; nlinarith
    exact_mod_cast le_of_mul_le_mul_right h2 hη
  · obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
    have hx : (0 : ℝ) < 1 + i := by positivity
    by_cases him : i < m
    swap
    · right
      have : (m : ℝ) ≤ i := by exact_mod_cast (by omega : m ≤ i)
      linarith
    have h3 : ¬(r₁ ≤ blk ζ i ∧ blk ζ i < r₂) := fun h => hi2 (mem_filter.2 ⟨mem_range.2 him, h⟩)
    obtain ⟨b1, b2⟩ := (blk_iff hζ i _).1 rfl
    by_cases h4 : blk ζ i < r₁
    · left
      have h5 : ((blk ζ i : ℝ) + 1) ≤ r₁ := by exact_mod_cast h4
      have h6 : Real.log (1 + (i : ℝ)) < lam + 2 := by nlinarith
      rw [Real.log_lt_iff_lt_exp hx] at h6
      have h7 : ((1 + i : ℕ) : ℝ) < l := by rw [hl]; push_cast; exact h6.trans_le (Nat.le_ceil _)
      have : 1 + i < l := by exact_mod_cast h7
      omega
    · right
      have h5 : (r₂ : ℝ) ≤ blk ζ i := by exact_mod_cast (by omega : r₂ ≤ blk ζ i)
      have h6 : Real.log (1 + (m : ℝ)) - 2 ≤ Real.log (1 + i) := by nlinarith
      have h7 := Real.exp_le_exp.2 h6
      rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log hx, div_le_iff₀ (Real.exp_pos _)] at h7
      have h8 : Real.exp 2 ≤ 8 := by
        have := Real.exp_one_lt_d9
        have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [e]; nlinarith [Real.exp_pos 1]
      nlinarith

end PairingMeasurements.Frame
