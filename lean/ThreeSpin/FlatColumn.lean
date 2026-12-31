/-
Helper for Section 3 of "The Three-Spin Limit of the Five-Valent Volume Operator": Lemma 3.1 for any
`n ≥ 4` consecutive integers of one parity, `q = q₀ + 2k`, `k < n`. (The frozen `column_bound` is the case
of a set symmetric about `0`; Proposition 3.2 needs the shifted sets.)
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace ThreeSpin

open Finset

/-- A sum along steps of two, bounded by a potential. -/
lemma sum_le_potential {F Ψ : ℤ → ℝ} (q₀ : ℤ) (n : ℕ)
    (h : ∀ q, (q - q₀) % 2 = 0 → F q ≤ Ψ (q + 2) - Ψ q) :
    ∑ k ∈ range n, F (q₀ + 2 * k) ≤ Ψ (q₀ + 2 * n) - Ψ q₀ := by
  have e := sum_range_sub (fun k : ℕ => Ψ (q₀ + 2 * k)) n
  simp only [Nat.cast_zero, mul_zero, add_zero] at e
  rw [← e]
  refine sum_le_sum fun k _ => ?_
  have := h (q₀ + 2 * k) (by omega)
  rwa [show q₀ + 2 * (k : ℤ) + 2 = q₀ + 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- The term of the telescoping sums. -/
lemma inv_le_tele {x : ℝ} (h : 1 < x ∨ x < -1) :
    1 / (x ^ 2 - 51 / 100) ≤ 1 / (2 * (x - 1)) - 1 / (2 * (x + 1)) := by
  have h1 : 0 < (x - 1) * (x + 1) := by
    rcases h with h | h
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h2 : x - 1 ≠ 0 := by rcases h with h | h <;> intro h' <;> linarith
  have h3 : x + 1 ≠ 0 := by rcases h with h | h <;> intro h' <;> linarith
  have e : 1 / (2 * (x - 1)) - 1 / (2 * (x + 1)) = 1 / ((x - 1) * (x + 1)) := by
    field_simp; ring
  rw [e]
  exact one_div_le_one_div_of_le h1 (by nlinarith)

/-- The sum over odd integers: at most `2/(1 - t) + 1/2 < 4.6`. -/
lemma sum_odd_le {q₀ : ℤ} (h0 : q₀ % 2 = 1) (n : ℕ) :
    ∑ k ∈ range n, 1 / (((q₀ + 2 * k : ℤ) : ℝ) ^ 2 - 51 / 100) ≤ 46 / 10 := by
  set Ψ : ℤ → ℝ := fun q => if 3 ≤ q then 1 / 4 + 100 / 49 - 1 / (2 * ((q : ℝ) - 1)) else
    if q = 1 then 0 else -(1 / 4 + 100 / 49) - 1 / (2 * ((q : ℝ) - 1)) with hΨ
  have hb : ∀ q : ℤ, q % 2 = 1 → |Ψ q| ≤ 1 / 4 + 100 / 49 := by
    intro q hq
    simp only [hΨ]
    split_ifs with h1 h2
    · have h : (3 : ℝ) ≤ q := by exact_mod_cast h1
      have h3 : 0 < 1 / (2 * ((q : ℝ) - 1)) := by apply one_div_pos.2; linarith
      have h4 : 1 / (2 * ((q : ℝ) - 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [abs_le]; constructor <;> linarith
    · norm_num
    · have h : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
      have h3 : 0 < 1 / (2 * (1 - (q : ℝ))) := by apply one_div_pos.2; linarith
      have h4 : 1 / (2 * (1 - (q : ℝ))) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have e : 1 / (2 * ((q : ℝ) - 1)) = -(1 / (2 * (1 - (q : ℝ)))) := by
        rw [← one_div_neg_eq_neg_one_div]; congr 1; ring
      rw [e, abs_le]; constructor <;> linarith
  have key := sum_le_potential (F := fun q => 1 / ((q : ℝ) ^ 2 - 51 / 100)) (Ψ := Ψ) q₀ n fun q hq => by
    have hq1 : q % 2 = 1 := by omega
    simp only [hΨ]
    rcases lt_trichotomy q (-1) with h | h | h
    · have h' : (q : ℝ) < -1 := by exact_mod_cast h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      have := inv_le_tele (Or.inr h')
      push_cast
      rw [show (q : ℝ) + 2 - 1 = q + 1 by ring]
      linarith
    · subst h; norm_num
    · by_cases h1 : q = 1
      · subst h1; norm_num
      · have h' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        have := inv_le_tele (Or.inl h')
        push_cast
        rw [show (q : ℝ) + 2 - 1 = q + 1 by ring]
        linarith
  have h1 := abs_le.1 (hb (q₀ + 2 * n) (by omega))
  have h2 := abs_le.1 (hb q₀ h0)
  refine key.trans ?_
  linarith [h1.2, h2.1]

/-- The sum over the positive even integers is at most `1/2`. -/
lemma sum_even_pos_le {q₀ : ℤ} (h0 : q₀ % 2 = 0) (n : ℕ) :
    ∑ k ∈ range n, (if 0 < q₀ + 2 * (k : ℤ) then 1 / (((q₀ + 2 * k : ℤ) : ℝ) ^ 2 - 51 / 100) else 0) ≤
      1 / 2 := by
  set Ψ : ℤ → ℝ := fun q => if 2 ≤ q then - (1 / (2 * ((q : ℝ) - 1))) else -(1 / 2) with hΨ
  have hb : ∀ q : ℤ, -(1 / 2) ≤ Ψ q ∧ Ψ q ≤ 0 := by
    intro q
    simp only [hΨ]
    split_ifs with h1
    · have h : (2 : ℝ) ≤ q := by exact_mod_cast h1
      have h3 : 0 < 1 / (2 * ((q : ℝ) - 1)) := by apply one_div_pos.2; linarith
      have h4 : 1 / (2 * ((q : ℝ) - 1)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      constructor <;> linarith
    · norm_num
  have key := sum_le_potential (F := fun q => if 0 < q then 1 / ((q : ℝ) ^ 2 - 51 / 100) else 0)
    (Ψ := Ψ) q₀ n fun q hq => by
    simp only [hΨ]
    rcases lt_trichotomy q 0 with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
    · subst h; norm_num
    · have h' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
      rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega)]
      have := inv_le_tele (Or.inl h')
      push_cast
      rw [show (q : ℝ) + 2 - 1 = q + 1 by ring]
      linarith
  have h1 := hb (q₀ + 2 * n)
  have h2 := hb q₀
  refine key.trans ?_
  linarith [h1.2, h2.1]

/-- The sum over the negative even integers is at most `1/2`. -/
lemma sum_even_neg_le {q₀ : ℤ} (h0 : q₀ % 2 = 0) (n : ℕ) :
    ∑ k ∈ range n, (if q₀ + 2 * (k : ℤ) < 0 then 1 / (((q₀ + 2 * k : ℤ) : ℝ) ^ 2 - 51 / 100) else 0) ≤
      1 / 2 := by
  have h := sum_even_pos_le (q₀ := -(q₀ + 2 * (n - 1 : ℤ))) (by omega) n
  rw [← sum_range_reflect] at h
  refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_)) h
  have hk := mem_range.1 hk
  have e : -(q₀ + 2 * ((n : ℤ) - 1)) + 2 * ((n - 1 - k : ℕ) : ℤ) = -(q₀ + 2 * k) := by omega
  rw [e, Int.cast_neg, neg_sq]
  simp only [Left.neg_pos_iff]

section Column

variable {ι : Type*} {s : Finset ι} {w q a : ι → ℝ}

/-- Expanding the completed square: the dual bound with the multipliers `l`, `m`. -/
lemma dual_bound (hw : ∀ i ∈ s, 0 < w i) (l m : ℝ) :
    2 * l * ∑ i ∈ s, a i + 2 * m * ∑ i ∈ s, q i * a i - l ^ 2 * ∑ i ∈ s, 1 / w i -
      2 * l * m * ∑ i ∈ s, q i / w i - m ^ 2 * ∑ i ∈ s, q i ^ 2 / w i ≤ ∑ i ∈ s, w i * a i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, (w i * a i - (l + m * q i)) ^ 2 / w i :=
    sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le
  have e : ∑ i ∈ s, (w i * a i - (l + m * q i)) ^ 2 / w i = ∑ i ∈ s, (w i * a i ^ 2 - 2 * l * a i -
      2 * m * (q i * a i) + l ^ 2 * (1 / w i) + 2 * l * m * (q i / w i) + m ^ 2 * (q i ^ 2 / w i)) :=
    sum_congr rfl fun i hi => by have := (hw i hi).ne'; field_simp; ring
  rw [e] at h
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  linarith

end Column

/-- **Lemma 3.1** for `n ≥ 4` consecutive integers `q₀ + 2k` of one parity, `t = 51/100`. -/
theorem column_general {n : ℕ} (hn : 4 ≤ n) (q₀ : ℤ) {a : ℕ → ℝ} (h0 : ∑ k ∈ range n, a k = 0)
    (hx : ∃ k ∈ range n, a k ≠ 0) :
    0 < ∑ k ∈ range n, (((q₀ + 2 * k : ℤ) : ℝ) ^ 2 - 51 / 100) * a k ^ 2 ∧
      (∑ k ∈ range n, ((q₀ + 2 * k : ℤ) : ℝ) * a k) ^ 2 ≤ 17 / 10 * n *
        ∑ k ∈ range n, (((q₀ + 2 * k : ℤ) : ℝ) ^ 2 - 51 / 100) * a k ^ 2 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  set q : ℕ → ℝ := fun k => ((q₀ + 2 * k : ℤ) : ℝ) with hq
  set w : ℕ → ℝ := fun k => q k ^ 2 - 51 / 100 with hwd
  have hw1 : ∀ k : ℕ, q₀ + 2 * (k : ℤ) ≠ 0 → 0 < w k := fun k hk => by
    have h1 : (1 : ℤ) ≤ (q₀ + 2 * k) ^ 2 := by have := sq_pos_of_ne_zero hk; omega
    have h2 : (1 : ℝ) ≤ q k ^ 2 := by simp only [hq]; exact_mod_cast h1
    simp only [hwd]; linarith
  change 0 < ∑ k ∈ range n, w k * a k ^ 2 ∧
    (∑ k ∈ range n, q k * a k) ^ 2 ≤ 17 / 10 * n * ∑ k ∈ range n, w k * a k ^ 2
  -- the sum of the inverses, without zero
  have hKs : ∀ s ⊆ range n, (∀ k ∈ s, q₀ + 2 * (k : ℤ) ≠ 0) → q₀ % 2 = 0 → ∑ k ∈ s, 1 / w k ≤ 1 := by
    intro s hs hz hpar
    have h1 := sum_even_pos_le hpar n
    have h2 := sum_even_neg_le hpar n
    have h3 : ∑ k ∈ s, 1 / w k ≤ ∑ k ∈ range n, ((if 0 < q₀ + 2 * (k : ℤ) then 1 / w k else 0) +
        if q₀ + 2 * (k : ℤ) < 0 then 1 / w k else 0) := by
      calc _ = ∑ k ∈ s, ((if 0 < q₀ + 2 * (k : ℤ) then 1 / w k else 0) +
            if q₀ + 2 * (k : ℤ) < 0 then 1 / w k else 0) := by
            refine sum_congr rfl fun k hk => ?_
            rcases lt_or_gt_of_ne (hz k hk) with h | h
            · rw [ite_eq_right (by omega), ite_eq_left h, zero_add]
            · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
        _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg hs fun k _ _ => add_nonneg ?_ ?_ <;>
            · split_ifs with h
              · exact (one_div_pos.2 (hw1 k (by omega))).le
              · exact le_rfl
    rw [sum_add_distrib] at h3
    have h1' : ∑ k ∈ range n, (if 0 < q₀ + 2 * (k : ℤ) then 1 / w k else 0) ≤ 1 / 2 := h1
    have h2' : ∑ k ∈ range n, (if q₀ + 2 * (k : ℤ) < 0 then 1 / w k else 0) ≤ 1 / 2 := h2
    linarith
  have hNs : ∀ s ⊆ range n, (∀ k ∈ s, q₀ + 2 * (k : ℤ) ≠ 0) →
      ∑ k ∈ s, q k ^ 2 / w k = s.card + 51 / 100 * ∑ k ∈ s, 1 / w k := by
    intro s hs hz
    rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have := (hw1 k (hz k hk)).ne'
    have e : q k ^ 2 = w k + 51 / 100 := by simp only [hwd]; ring
    rw [e]; field_simp; push_cast; ring
  by_cases hz : ∀ k ∈ range n, q₀ + 2 * (k : ℤ) ≠ 0
  · -- no zero: Cauchy-Schwarz
    have hL : 0 < ∑ k ∈ range n, w k * a k ^ 2 := by
      obtain ⟨k, hk, hk0⟩ := hx
      exact sum_pos' (fun k hk => mul_nonneg (hw1 k (hz k hk)).le (sq_nonneg _))
        ⟨k, hk, mul_pos (hw1 k (hz k hk)) (sq_pos_of_ne_zero hk0)⟩
    refine ⟨hL, ?_⟩
    have hcs : (∑ k ∈ range n, q k * a k) ^ 2 ≤
        (∑ k ∈ range n, q k ^ 2 / w k) * ∑ k ∈ range n, w k * a k ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k hk => div_nonneg (sq_nonneg _) (hw1 k (hz k hk)).le)
        (fun k hk => mul_nonneg (hw1 k (hz k hk)).le (sq_nonneg _)) fun k hk => by
          have := (hw1 k (hz k hk)).ne'; exact le_of_eq (by field_simp)
    refine hcs.trans (mul_le_mul_of_nonneg_right ?_ hL.le)
    have hK : ∑ k ∈ range n, 1 / w k ≤ 46 / 10 := by
      rcases Int.emod_two_eq_zero_or_one q₀ with h | h
      · exact (hKs _ subset_rfl hz h).trans (by norm_num)
      · exact sum_odd_le h n
    rw [hNs _ subset_rfl hz, card_range]
    linarith
  · push Not at hz
    obtain ⟨k₀, hk₀, hz₀⟩ := hz
    have hpar : q₀ % 2 = 0 := by omega
    set s := (range n).erase k₀ with hs
    have hss : s ⊆ range n := erase_subset _ _
    have hsz : ∀ k ∈ s, q₀ + 2 * (k : ℤ) ≠ 0 := fun k hk h => (mem_erase.1 hk).1 (by omega)
    have hws : ∀ k ∈ s, 0 < w k := fun k hk => hw1 k (hsz k hk)
    have hq₀ : q k₀ = 0 := by simp only [hq]; rw [hz₀]; norm_num
    have hw₀ : w k₀ = -(51 / 100) := by simp only [hwd]; rw [hq₀]; norm_num
    have hA : a k₀ = -∑ k ∈ s, a k := by
      rw [← add_sum_erase _ _ hk₀] at h0; linarith
    have hcard : (s.card : ℝ) = n - 1 := by
      rw [hs, card_erase_of_mem hk₀, card_range, Nat.cast_sub (by omega)]; norm_num
    have hK := hKs s hss hsz hpar
    have hN := hNs s hss hsz
    have hK0 : 0 ≤ ∑ k ∈ s, 1 / w k := sum_nonneg fun k hk => (one_div_pos.2 (hws k hk)).le
    -- the cross term
    have hc : (∑ k ∈ s, q k / w k) ^ 2 ≤ 1 / 2 * ∑ k ∈ s, q k ^ 2 / w k := by
      have side : ∀ (P : ℕ → Prop) [DecidablePred P], ∑ k ∈ s.filter P, 1 / w k ≤ 1 / 2 →
          (∑ k ∈ s.filter P, q k / w k) ^ 2 ≤ 1 / 2 * ∑ k ∈ s, q k ^ 2 / w k := by
        intro P _ hP
        have hnn : ∀ k ∈ s, 0 ≤ q k ^ 2 / w k := fun k hk => div_nonneg (sq_nonneg _) (hws k hk).le
        have h1 : (∑ k ∈ s.filter P, q k / w k) ^ 2 ≤
            (∑ k ∈ s.filter P, 1 / w k) * ∑ k ∈ s.filter P, q k ^ 2 / w k :=
          sum_sq_le_sum_mul_sum_of_sq_le_mul _
            (fun k hk => (one_div_pos.2 (hws k (mem_filter.1 hk).1)).le)
            (fun k hk => hnn k (mem_filter.1 hk).1) fun k hk => by
              have := (hws k (mem_filter.1 hk).1).ne'; exact le_of_eq (by field_simp)
        exact h1.trans (mul_le_mul hP (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun k hk _ => hnn k hk) (sum_nonneg fun k hk => hnn k (mem_filter.1 hk).1) (by norm_num))
      have hpos := side (fun k => 0 < q₀ + 2 * (k : ℤ)) (by
        rw [sum_filter]
        refine le_trans (sum_le_sum_of_subset_of_nonneg hss fun k _ _ => ?_) (sum_even_pos_le hpar n)
        split_ifs with h
        · exact (one_div_pos.2 (hw1 k (by omega))).le
        · exact le_rfl)
      have hneg := side (fun k => ¬0 < q₀ + 2 * (k : ℤ)) (by
        rw [sum_filter]
        have e : ∀ k ∈ s, (if ¬0 < q₀ + 2 * (k : ℤ) then 1 / w k else 0) =
            if q₀ + 2 * (k : ℤ) < 0 then 1 / w k else 0 := fun k hk => by
          have := hsz k hk
          by_cases h : q₀ + 2 * (k : ℤ) < 0
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]
        rw [sum_congr rfl e]
        refine le_trans (sum_le_sum_of_subset_of_nonneg hss fun k _ _ => ?_) (sum_even_neg_le hpar n)
        split_ifs with h
        · exact (one_div_pos.2 (hw1 k (by omega))).le
        · exact le_rfl)
      have h1 : 0 ≤ ∑ k ∈ s.filter (fun k : ℕ => 0 < q₀ + 2 * (k : ℤ)), q k / w k :=
        sum_nonneg fun k hk => by
          have h2 : (0 : ℝ) < q k := by simp only [hq]; exact_mod_cast (mem_filter.1 hk).2
          exact div_nonneg h2.le (hws k (mem_filter.1 hk).1).le
      have h2 : ∑ k ∈ s.filter (fun k : ℕ => ¬0 < q₀ + 2 * (k : ℤ)), q k / w k ≤ 0 :=
        sum_nonpos fun k hk => by
          have h2 : q k ≤ 0 := by simp only [hq]; exact_mod_cast not_lt.1 (mem_filter.1 hk).2
          exact div_nonpos_of_nonpos_of_nonneg h2 (hws k (mem_filter.1 hk).1).le
      rw [← sum_filter_add_sum_filter_not s (fun k : ℕ => 0 < q₀ + 2 * (k : ℤ)) fun k => q k / w k]
      nlinarith [mul_nonneg h1 (neg_nonneg.2 h2)]
    rw [← add_sum_erase _ _ hk₀, ← add_sum_erase _ (fun k => q k * a k) hk₀, hq₀, hw₀, hA]
    rw [hN, hcard] at hc
    have d := dual_bound (q := q) (a := a) hws
    rw [hN, hcard] at d
    have hE0 : ∀ k ∈ s, 0 ≤ w k * a k ^ 2 := fun k hk => mul_nonneg (hws k hk).le (sq_nonneg _)
    have hEpos : (∑ k ∈ s, a k) = 0 → 0 < ∑ k ∈ s, w k * a k ^ 2 := fun h => by
      obtain ⟨k, hk, hk0⟩ := hx
      have : k ∈ s := mem_erase.2 ⟨fun h' => hk0 (by rw [h', hA, h, neg_zero]), hk⟩
      exact sum_pos' hE0 ⟨k, this, mul_pos (hws k this) (sq_pos_of_ne_zero hk0)⟩
    change 0 < _ + ∑ k ∈ s, w k * a k ^ 2 ∧ (_ + ∑ k ∈ s, q k * a k) ^ 2 ≤
      _ * (_ + ∑ k ∈ s, w k * a k ^ 2)
    generalize ∑ k ∈ s, w k * a k ^ 2 = E at *
    generalize ∑ k ∈ s, q k * a k = B at *
    generalize ∑ k ∈ s, a k = A at *
    generalize ∑ k ∈ s, q k / w k = c at *
    generalize ∑ k ∈ s, 1 / w k = K at *
    constructor
    · by_cases hA0 : A = 0
      · have := hEpos hA0
        rw [hA0]; linarith
      · have h1 := d A 0
        have h2 := sq_pos_of_ne_zero hA0
        nlinarith [mul_le_mul_of_nonneg_left hK h2.le]
    · have hR : (0 : ℝ) < 17 / 10 * n := by linarith
      set b := B / (17 / 10 * n) with hb
      have hB : B = 17 / 10 * n * b := by rw [hb]; field_simp
      have h1 := d (51 / 100 * A) b
      rw [hB] at h1 ⊢
      set p := 51 / 100 * (1 - 51 / 100 * K) with hp
      have hp0 : 51 / 100 * (49 / 100) ≤ p := by rw [hp]; linarith
      have h2 : (51 / 100) ^ 2 * c ^ 2 ≤ p * (17 / 10 * n - ((n : ℝ) - 1 + 51 / 100 * K)) := by
        have h3 : 51 / 100 * (49 / 100) * (17 / 10 * n - ((n : ℝ) - 1 + 51 / 100 * K)) ≤
            p * (17 / 10 * n - ((n : ℝ) - 1 + 51 / 100 * K)) :=
          mul_le_mul_of_nonneg_right hp0 (by linarith)
        linarith
      -- `p (p A² - 2 t c A b + (R - N) b²) = (p A - t c b)² + (p (R - N) - t² c²) b² ≥ 0`
      have h4 : 0 ≤ p * A ^ 2 - 2 * (51 / 100) * c * A * b +
          (17 / 10 * n - ((n : ℝ) - 1 + 51 / 100 * K)) * b ^ 2 := by
        refine nonneg_of_mul_nonneg_right (a := p) ?_ (by linarith)
        have h5 := mul_nonneg (sub_nonneg.2 h2) (sq_nonneg b)
        have h6 := sq_nonneg (p * A - 51 / 100 * c * b)
        nlinarith
      have h7 : 17 / 10 * n * b ^ 2 ≤ -(51 / 100) * (-A) ^ 2 + E := by
        rw [hp] at h4
        nlinarith
      calc (0 * -A + 17 / 10 * n * b) ^ 2 = 17 / 10 * n * (17 / 10 * n * b ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 hR.le

end ThreeSpin
