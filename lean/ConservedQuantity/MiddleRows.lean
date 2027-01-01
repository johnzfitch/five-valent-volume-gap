/-
"The Other Conserved Quantity" (`conserved.tex`), Theorems 1.3 and 1.4: sums over the grid of functions of the row, as integrals (`packet_sum`), and the size of
a window of rows (`window_sum`).
-/
import ConservedQuantity.MiddleSum
import TwoReflections.ModeMain
import TwoReflections.ModeNorm

namespace ConservedQuantity.Middle

open Set VolumeGap HalfStrip TwoReflections.Mode Finset

theorem nu_row (p : ℤ × ℤ) : nu p = row p := by unfold nu row; ring

/-- The rows of the diagonals. -/
theorem rows {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w →
    C₀ ≤ secondSmallest x y z w + 1 → ∀ n ≤ S, ∃ (N₀ : ℝ) (k : ℕ), 1 / 2 ≤ N₀ ∧ N₀ ≤ C₀ ∧ (secondSmallest x y z w : ℝ) + 1 - C₀ ≤ N₀ + k ∧
      ∀ G : ℝ → ℂ, ∑ q ∈ (gridSite S x y z w).filter (fun q => dia S q = n), G (nu q) = ∑ i ∈ range k, G (N₀ + i) := by
  set D : ℝ := S + 2 * m + 2 * dn + |(lam : ℝ)| + 1 with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg (lam : ℝ); rw [hD]; nlinarith [Nat.cast_nonneg (α := ℝ) S, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) dn]
  have q1 := Nat.cast_nonneg (α := ℝ) S
  have q2 := Nat.cast_nonneg (α := ℝ) m
  have q3 := Nat.cast_nonneg (α := ℝ) dn
  refine ⟨10 * D + 2 * m + dn + 2 * S + 2, by linarith, fun x y z w hp hM n hnS => ?_⟩
  obtain ⟨N₀, k, h1, h2, h3, h4⟩ := TwoReflections.Mode.diagonal hn hS hp (pat_of_pattern hp) (by push_cast; linarith) hnS
  refine ⟨N₀, k, h1, by linarith, by have := (abs_le.1 h3).1; push_cast at this; linarith, fun G => ?_⟩
  simp only [nu_row]
  apply Complex.ext
  · simpa using h4 fun t => (G t).re
  · simpa using h4 fun t => (G t).im

theorem dia_le {S x y z w : ℕ} {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) : dia S q ≤ S := by
  have := mem_gridSite.1 hq; unfold dia; omega

theorem ker_zero {F : ℝ → ℂ} {R t : ℝ} (hs : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → F x = 0) (hR : 0 < R) (ht : 0 < t) (h : t < R ∨ 3 * R < t) : ker F R t = 0 := by
  unfold ker
  rw [hs _ fun hx => ?_, mul_zero]
  rcases h with h | h
  · linarith [hx.1, Real.log_lt_log ht h]
  · have h1 := Real.log_lt_log (by positivity) h
    rw [Real.log_mul (by norm_num) hR.ne'] at h1
    have h3 : 1 ≤ Real.log 3 := by rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
    linarith [hx.2]

/-- The sum along one diagonal. -/
theorem riemann_rows {F F' : ℝ → ℂ} {B R : ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (b0 : ∀ x, ‖F x‖ ≤ B) (b1 : ∀ x, ‖F' x‖ ≤ B) (hs : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → F x = 0)
    (hR : 2 ≤ R) {N₀ : ℝ} {k : ℕ} (h0 : 0 < N₀) (h1 : N₀ ≤ R) (h2 : 3 * R + 2 ≤ N₀ + k) :
    ‖∑ i ∈ range k, ker F R (N₀ + i) - ∫ x in (0 : ℝ)..1, F x‖ ≤ 24 * B / R := by
  set i₀ := ⌊R - N₀⌋₊
  have a1 : (i₀ : ℝ) ≤ R - N₀ := Nat.floor_le (by linarith)
  have a2 : R - N₀ < i₀ + 1 := Nat.lt_floor_add_one _
  set n := ⌈2 * R + 1⌉₊
  have a3 : 2 * R + 1 ≤ n := Nat.le_ceil _
  have a4 : (n : ℝ) < 2 * R + 1 + 1 := Nat.ceil_lt_add_one (by linarith)
  have a5 : i₀ + n ≤ k := by
    have : ((i₀ + n : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨k₂, rfl⟩ : ∃ k₂, k = i₀ + (n + k₂) := ⟨k - (i₀ + n), by omega⟩
  rw [sum_range_add, sum_range_add]
  have z1 : ∑ i ∈ range i₀, ker F R (N₀ + i) = 0 := sum_eq_zero fun i hi => by
    have : (i : ℝ) + 1 ≤ i₀ := by exact_mod_cast mem_range.1 hi
    exact ker_zero hs (by linarith) (by positivity) (Or.inl (by linarith))
  have z2 : ∑ i ∈ range k₂, ker F R (N₀ + ((i₀ + (n + i) : ℕ) : ℝ)) = 0 := sum_eq_zero fun i _ => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    refine ker_zero hs (by linarith) (by positivity) (Or.inr ?_)
    push_cast; linarith
  rw [z1, z2, zero_add, add_zero]
  have := riemann hF b0 b1 hs hR (a := N₀ + i₀) (by linarith) (by linarith) a3 (by linarith)
  refine le_of_eq_of_le ?_ this
  congr 2
  refine sum_congr rfl fun j _ => ?_
  push_cast; rw [add_assoc]

/-- **Sums over the grid.** -/
theorem packet_sum {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) : ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ R : ℝ, C₀ ≤ R →
    5 * R ≤ secondSmallest x y z w + 1 → ∀ (F F' : ℝ → ℂ) (B : ℝ), (∀ x, HasDerivAt F (F' x) x) → (∀ x, ‖F x‖ ≤ B) → (∀ x, ‖F' x‖ ≤ B) →
      (∀ x, x ∉ Set.Icc (0 : ℝ) 1 → F x = 0) → ∀ c : ℕ → ℂ,
        ‖∑ q ∈ gridSite S x y z w, ker F R (nu q) * c (dia S q) - (∫ x in (0 : ℝ)..1, F x) * ∑ n ∈ range (S + 1), c n‖ ≤ 24 * B / R * ∑ n ∈ range (S + 1), ‖c n‖ := by
  obtain ⟨C₀, h0, h⟩ := rows (m := m) (lam := lam) hS hn
  refine ⟨C₀ + 2, by linarith, fun x y z w hp R hR hM F F' B hF b0 b1 hs c => ?_⟩
  have e1 : ∑ q ∈ gridSite S x y z w, ker F R (nu q) * c (dia S q) = ∑ n ∈ range (S + 1), (∑ q ∈ (gridSite S x y z w).filter (fun q => dia S q = n), ker F R (nu q)) * c n := by
    rw [← sum_fiberwise_of_maps_to (t := range (S + 1)) (g := dia S) fun q hq => mem_range.2 (Nat.lt_succ_of_le (dia_le hq))]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).2]
  rw [e1, mul_sum, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn' => ?_)
  obtain ⟨N₀, k, k1, k2, k3, k4⟩ := h x y z w hp (by linarith) n (Nat.lt_succ_iff.1 (mem_range.1 hn'))
  rw [k4 (ker F R), ← sub_mul, norm_mul]
  gcongr
  exact riemann_rows hF b0 b1 hs (by linarith) (by linarith) (by linarith) (by linarith)

/-- The size of a window. -/
theorem window_sum {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) : ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ R : ℝ, C₀ ≤ R →
    5 * R ≤ secondSmallest x y z w + 1 → ∑ q ∈ (gridSite S x y z w).filter (fun q => R / 2 ≤ nu q ∧ nu q ≤ 3 * R), (nu q)⁻¹ ≤ 8 * (S + 1) := by
  obtain ⟨C₀, h0, h⟩ := rows (m := m) (lam := lam) hS hn
  refine ⟨C₀ + 2, by linarith, fun x y z w hp R hR hM => ?_⟩
  have hR0 : 0 < R := by linarith
  set G : ℝ → ℝ := fun t => if R / 2 ≤ t ∧ t ≤ 3 * R then t⁻¹ else 0
  have e1 : ∑ q ∈ (gridSite S x y z w).filter (fun q => R / 2 ≤ nu q ∧ nu q ≤ 3 * R), (nu q)⁻¹ =
      ∑ n ∈ range (S + 1), ∑ q ∈ (gridSite S x y z w).filter (fun q => dia S q = n), G (nu q) := by
    rw [sum_fiberwise_of_maps_to (t := range (S + 1)) (g := dia S) fun q hq => mem_range.2 (Nat.lt_succ_of_le (dia_le hq)), sum_filter]
  rw [e1]
  have : ∀ n ∈ range (S + 1), ∑ q ∈ (gridSite S x y z w).filter (fun q => dia S q = n), G (nu q) ≤ 8 := fun n hn' => by
    obtain ⟨N₀, k, k1, k2, k3, k4⟩ := h x y z w hp (by linarith) n (Nat.lt_succ_iff.1 (mem_range.1 hn'))
    have k5 : ∑ q ∈ (gridSite S x y z w).filter (fun q => dia S q = n), G (nu q) = ∑ i ∈ range k, G (N₀ + i) := by
      have := k4 fun t => (G t : ℂ)
      exact_mod_cast this
    rw [k5]
    have hsub : ∑ i ∈ range k, G (N₀ + i) = ∑ i ∈ (range k).filter (fun i : ℕ => R / 2 ≤ N₀ + i ∧ N₀ + i ≤ 3 * R), (N₀ + i)⁻¹ := by rw [sum_filter]
    rw [hsub]
    have hcard : (((range k).filter (fun i : ℕ => R / 2 ≤ N₀ + i ∧ N₀ + i ≤ 3 * R)).card : ℝ) ≤ 3 * R + 1 := by
      have hs' : (range k).filter (fun i : ℕ => R / 2 ≤ N₀ + i ∧ N₀ + i ≤ 3 * R) ⊆ range (⌊3 * R⌋₊ + 1) := fun i hi => by
        have h5 := (mem_filter.1 hi).2.2
        exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (by linarith)))
      have h6 : (((range k).filter (fun i : ℕ => R / 2 ≤ N₀ + i ∧ N₀ + i ≤ 3 * R)).card : ℝ) ≤ (⌊3 * R⌋₊ + 1 : ℕ) := by
        exact_mod_cast (Finset.card_le_card hs').trans (card_range _).le
      push_cast at h6
      linarith [Nat.floor_le (by positivity : 0 ≤ 3 * R)]
    refine (sum_le_card_nsmul _ _ (2 / R) fun i hi => ?_).trans ?_
    · have h5 := (mem_filter.1 hi).2.1
      rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]; exact h5
    · rw [nsmul_eq_mul]
      calc _ ≤ (3 * R + 1) * (2 / R) := by gcongr
        _ = 6 + 2 / R := by field_simp; ring
        _ ≤ 8 := by have : 2 / R ≤ 2 := by rw [div_le_iff₀ hR0]; linarith
                    linarith
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end ConservedQuantity.Middle
