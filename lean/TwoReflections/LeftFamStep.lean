/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the shift maps families of solutions to families of solutions, first part.
The shifted family solves the two equations and is annihilated by the lowering operator.
-/
import TwoReflections.LeftFamily
import TwoReflections.LeftLowShift
import TwoReflections.LeftRaiseLow

namespace TwoReflections.Left

variable {S : ℕ} {m dn i k : ℤ} {g : Fun}

/-- A family with the parity counted from the row `f`. -/
structure Fam' (S : ℕ) (m dn f : ℤ) (G : ℂ → Fun) : Prop where
  supp : ∀ x i k, ¬OnGrid S m dn i k → G x i k = 0
  eqM : ∀ x i k, OnGrid S m dn i k → opM (off S) (S / 2) m (dn / 2) (G x) i k = S * x * G x i k
  eqC : ∀ x i k, OnGrid S m dn i k → opC (off S) (S / 2) m (dn / 2) (G x) i k = ((S / 2) ^ 2 + x ^ 2) * G x i k
  low : ∀ x i k, OnGrid S m dn i k → lower' (off S) (S / 2) m (dn / 2) (G x) i k = 0
  poly : ∀ i k, ∃ P : Polynomial ℂ, ∀ x, G x i k = P.eval x
  par : ∀ x i k, G (-x) i k = (-1) ^ ((2 * (i + k) + S % 2 - f) / 2) * G x i k

lemma Fam.fam' {G : ℂ → Fun} (h : Fam S m dn G) : Fam' S m dn (first S m dn) G := ⟨h.supp, h.eqM, h.eqC, h.low, h.poly, h.par⟩

/-- The lowering operator vanishes at the sites outside the grid that are read below. -/
lemma low_off (hpar : (dn - S) % 2 = 0) (hs : ∀ i k, ¬OnGrid S m dn i k → g i k = 0) (hoff : ¬OnGrid S m dn i k) (hm : m ≤ 0)
    (hn : |dn| ≤ 2 * k + S % 2) (hu : (S : ℤ) ≤ 2 * i + (2 * k + S % 2)) : lower' (off S) (S / 2) m (dn / 2) g i k = 0 := by
  have dp : 2 * i - (2 * k + S % 2) = S + 2 → (S : ℂ) / 2 - (i - (off S + k)) + 1 = 0 := fun h => by rw [diff_eq h]; push_cast; ring
  have dm : 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2 → (S : ℂ) / 2 + (i - (off S + k)) + 1 = 0 := fun h => by rw [diff_eq h]; push_cast; ring
  have hW : lW (S / 2) m i (off S + k) * g (i - 1) k = 0 := by
    by_cases h : OnGrid S m dn (i - 1) k
    · rw [lW, dp (by unfold OnGrid at h hoff; grind)]; simp
    · rw [hs _ _ h, mul_zero]
  have hE : lE (S / 2) m i (off S + k) * g (i + 1) k = 0 := by
    by_cases h : OnGrid S m dn (i + 1) k
    · have h1 : i + 1 + m = 0 ∨ 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2 := by unfold OnGrid at h hoff; grind
      rcases h1 with h1 | h1
      · rw [lE, show (i : ℂ) + 1 + m = 0 by exact_mod_cast h1]; simp
      · rw [lE, dm h1]; simp
    · rw [hs _ _ h, mul_zero]
  have hS : lS (S / 2) (dn / 2) i (off S + k) * g i (k - 1) = 0 := by
    by_cases h : OnGrid S m dn i (k - 1)
    · rw [lS, dm (by unfold OnGrid at h hoff; grind)]; simp
    · rw [hs _ _ h, mul_zero]
  have hN : lN (S / 2) (dn / 2) i (off S + k) * g i (k + 1) = 0 := by
    by_cases h : OnGrid S m dn i (k + 1)
    · rw [lN, dp (by unfold OnGrid at h hoff; grind)]; simp
    · rw [hs _ _ h, mul_zero]
  rw [lower', hW, hE, hS, hN]; ring

/-- The shifted function vanishes beyond the first and the last diagonal. -/
lemma shift_diag (hpar : (dn - S) % 2 = 0) (hs : ∀ i k, ¬OnGrid S m dn i k → g i k = 0) (hi : (S : ℤ) < |2 * i - (2 * k + S % 2)|) :
    shift (off S) (S / 2) g i k = 0 := by
  have a1 : sNW (S / 2) i (off S + k) * g (i - 1) (k + 1) = 0 := by
    by_cases h : OnGrid S m dn (i - 1) (k + 1)
    · have h1 : 2 * i - (2 * k + S % 2) = (S : ℤ) + 2 ∨ 2 * i - (2 * k + S % 2) = (S : ℤ) + 4 := by unfold OnGrid at h; grind
      rcases h1 with h1 | h1 <;> · rw [sNW, diff_eq h1]; push_cast; ring
    · rw [hs _ _ h, mul_zero]
  have a2 : sSE (S / 2) i (off S + k) * g (i + 1) (k - 1) = 0 := by
    by_cases h : OnGrid S m dn (i + 1) (k - 1)
    · have h1 : 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2 ∨ 2 * i - (2 * k + S % 2) = -(S : ℤ) - 4 := by unfold OnGrid at h; grind
      rcases h1 with h1 | h1 <;> · rw [sSE, diff_eq h1]; push_cast; ring
    · rw [hs _ _ h, mul_zero]
  rw [shift, a1, a2, hs i k, hs (i - 1) (k - 1), hs (i + 1) (k + 1)]
  · ring
  all_goals unfold OnGrid; grind

/-- Far from the corner a site reads the cut function as the function itself. -/
lemma cut_shift_far (hpar : (dn - S) % 2 = 0) (hs : ∀ i k, ¬OnGrid S m dn i k → g i k = 0) (hi : |m + 1| ≤ i) (hk : |dn + 2| ≤ 2 * k + S % 2)
    (hu : (S : ℤ) ≤ 2 * i + (2 * k + S % 2)) : cut S (m + 1) (dn + 2) (shift (off S) (S / 2) g) i k = shift (off S) (S / 2) g i k := by
  by_cases h : OnGrid S (m + 1) (dn + 2) i k
  · exact cut_on h
  · rw [cut_off h, shift_diag hpar hs (by unfold OnGrid at h; grind)]

/-- If the lowering operator gives zero in the rows above `k`, so it does in the row `k`. -/
lemma low_down {x : ℂ} (hS : 0 < S) (hm : m ≤ 0) (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn S x g)
    (ih : ∀ i' k', k + 1 ≤ k' → OnGrid S m dn i' k' → lower' (off S) (S / 2) m (dn / 2) g i' k' = 0) (hon : OnGrid S m dn i k) :
    lower' (off S) (S / 2) m (dn / 2) g i k = 0 := by
  have hs := h.support
  by_cases hd : 2 * i - (2 * k + S % 2) = -(S : ℤ)
  · have e : (S : ℂ) / 2 + (i - (off S + k)) = 0 := by rw [diff_eq hd]; push_cast; ring
    rw [lower', hs (i - 1) k (by unfold OnGrid; grind), hs i (k + 1) (by unfold OnGrid; grind), lE, lS, e]
    simp
  have hon' : OnGrid S m dn i (k + 1) := by unfold OnGrid at hon ⊢; grind
  have q : |dn| ≤ 2 * k + S % 2 ∧ (S : ℤ) ≤ 2 * i + (2 * k + S % 2) := by unfold OnGrid at hon; grind
  have Z : ∀ i' k', k + 1 ≤ k' → i + k ≤ i' + k' → lower' (off S) (S / 2) m (dn / 2) g i' k' = 0 := fun i' k' h1 h2 => by
    by_cases h0 : OnGrid S m dn i' k'
    · exact ih i' k' h1 h0
    · exact low_off hpar hs h0 hm (by omega) (by omega)
  have E : ∀ i' k', k ≤ k' → i + k ≤ i' + k' → opM (off S) (S / 2) m (dn / 2) g i' k' = S * x * g i' k' := fun i' k' h1 h2 => by
    by_cases h0 : OnGrid S m dn i' k'
    · exact h.eqM i' k' h0
    · rw [(op_off hpar hs h0 (.inl hm) (.inr (by omega)) (by omega)).1, hs _ _ h0, mul_zero]
  have e3 := snd_eq (S := S) (k := k) rfl
  have w : ∀ c : ℤ, 2 * k + S % 2 + c ≠ 0 → 2 * (off S + k) + c ≠ 0 := fun c hc h => hc (by
    rw [e3] at h
    have h1 : ((2 * k + S % 2 + c : ℤ) : ℂ) = 0 := by push_cast at h ⊢; linear_combination h
    exact Int.cast_eq_zero.1 h1)
  have w1 := w 1 (by grind)
  have w3 := w 3 (by grind)
  have w5 := w 5 (by grind)
  push_cast at w1 w3 w5
  have R := raise_low (J := S / 2) (m := m) (n := dn / 2) (off S) g i (k + 1)
    (by push_cast; intro h; exact w3 (by linear_combination h)) (by push_cast; intro h; exact w1 (by linear_combination h))
    (by push_cast; intro h; exact w5 (by linear_combination h))
  have M : opM (off S) (S / 2) m (dn / 2) (opM (off S) (S / 2) m (dn / 2) g) i (k + 1) = (S * x) ^ 2 * g i (k + 1) := by
    rw [opM, E _ _ (by omega) (by omega), E _ _ (by omega) (by omega), E _ _ (by omega) (by omega), E _ _ (by omega) (by omega)]
    have := E i (k + 1) (by omega) (by omega)
    rw [opM] at this
    linear_combination S * x * this
  rw [M, h.eqC _ _ hon', raise, Z _ _ (by omega) (by omega), Z _ _ (by omega) (by omega), Z _ (k + 1 + 1) (by omega) (by omega), add_sub_cancel_right] at R
  have R' : rS ((dn : ℂ) / 2) (off S + ((k + 1 : ℤ) : ℂ)) * lower' (off S) (S / 2) m (dn / 2) g i k = 0 := by linear_combination R
  refine (mul_eq_zero.1 R').resolve_left ?_
  rw [rS]
  refine div_ne_zero (neg_ne_zero.2 ?_) (by push_cast; intro h; exact w3 (by linear_combination h))
  intro h1
  have h2 : ((2 * k + S % 2 + 2 - dn : ℤ) : ℂ) = 0 := by push_cast at h1 e3 ⊢; linear_combination 2 * h1 - 2 * e3
  have := Int.cast_eq_zero.1 h2
  grind

/-- The shifted function is annihilated by the lowering operator. -/
lemma shift_low {x : ℂ} (hS : 0 < S) (hm : m + 1 ≤ 0) (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn S x g)
    (hl : ∀ i k, OnGrid S m dn i k → lower' (off S) (S / 2) m (dn / 2) g i k = 0) :
    ∀ i k, OnGrid S (m + 1) (dn + 2) i k →
      lower' (off S) (S / 2) ((m + 1 : ℤ) : ℂ) (((dn + 2 : ℤ) : ℂ) / 2) (cut S (m + 1) (dn + 2) (shift (off S) (S / 2) g)) i k = 0 := by
  have hs := h.support
  have c1 : ((m + 1 : ℤ) : ℂ) = m + 1 := by push_cast; rfl
  have c2 : ((dn + 2 : ℤ) : ℂ) / 2 = dn / 2 + 1 := by push_cast; ring
  have hL : IsLeft S (m + 1) (dn + 2) S x _ := left_shift_aux hpar h
  set G := cut S (m + 1) (dn + 2) (shift (off S) (S / 2) g) with hG
  have w : ∀ (k c : ℤ), 2 * k + S % 2 ≠ -c → 2 * (off S + k) + c ≠ 0 := fun k c hc h => hc (by
    rw [snd_eq rfl] at h
    have h1 : ((2 * k + S % 2 + c : ℤ) : ℂ) = 0 := by push_cast at h ⊢; linear_combination h
    have := Int.cast_eq_zero.1 h1; omega)
  have hl' : ∀ i k, |dn| ≤ 2 * k + S % 2 → (S : ℤ) ≤ 2 * i + (2 * k + S % 2) → lower' (off S) (S / 2) m (dn / 2) g i k = 0 := fun i k h1 h2 => by
    by_cases h0 : OnGrid S m dn i k
    · exact hl i k h0
    · exact low_off hpar hs h0 (by omega) h1 h2
  have far : ∀ i k, |m| + |dn| + S + 4 ≤ k → OnGrid S (m + 1) (dn + 2) i k → lower' (off S) (S / 2) ((m + 1 : ℤ) : ℂ) (((dn + 2 : ℤ) : ℂ) / 2) G i k = 0 :=
    fun i k h1 h2 => by
      unfold OnGrid at h2
      have e : ∀ i' k', i - 1 ≤ i' → k - 1 ≤ k' → G i' k' = shift (off S) (S / 2) g i' k' := fun i' k' h3 h4 =>
        cut_shift_far hpar hs (by grind) (by grind) (by grind)
      have e1 : lower' (off S) (S / 2) (m + 1) (dn / 2 + 1) G i k = lower' (off S) (S / 2) (m + 1) (dn / 2 + 1) (shift (off S) (S / 2) g) i k := by
        rw [lower', lower', e _ _ (by omega) (by omega), e _ _ (by omega) (by omega), e _ _ (by omega) (by omega), e _ _ (by omega) (by omega)]
      rw [c1, c2, e1, low_shift _ _ _ _ (by simpa using w k 1 (by grind)) (by simpa [sub_eq_add_neg] using w k (-1) (by grind)) (by simpa using w k 3 (by grind)),
        shift, hl' _ _ (by grind) (by grind), hl' _ _ (by grind) (by grind), hl' _ _ (by grind) (by grind), hl' _ _ (by grind) (by grind),
        hl' _ _ (by grind) (by grind)]
      ring
  have down : ∀ N : ℕ, ∀ i k, |m| + |dn| + S + 4 ≤ k + N → OnGrid S (m + 1) (dn + 2) i k →
      lower' (off S) (S / 2) ((m + 1 : ℤ) : ℂ) (((dn + 2 : ℤ) : ℂ) / 2) G i k = 0 := fun N => by
    induction N with
    | zero => exact fun i k h1 h2 => far i k (by simpa using h1) h2
    | succ N ih =>
      intro i k h1 h2
      push_cast at h1
      exact low_down hS hm (by omega) hL (fun i' k' h3 h4 => ih i' k' (by omega) h4) h2
  exact fun i k h1 => down (|m| + |dn| + S + 4 - k).toNat i k (by omega) h1

end TwoReflections.Left
