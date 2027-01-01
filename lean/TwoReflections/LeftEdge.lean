/-
"Two Reflections at Fixed Common Spin", the left problem: the two ladder operators on the grid. The coefficients of the links that leave the grid vanish
at the diagonals and at the sum `ℓ + t = J`; at a wall `ℓ = |m|` or `t = |n|` one of the two directions vanishes.
-/
import TwoReflections.LeftDefs
import TwoReflections.LeftGridNeg

namespace TwoReflections.Left

variable {S : ℕ} {m dn i k : ℤ} {g h : Fun}

lemma off_eq (S : ℕ) : off S = (((S : ℤ) % 2 : ℤ) : ℂ) / 2 := by rw [off]; push_cast; rfl

lemma sum_eq {c : ℤ} (h : 2 * i + (2 * k + S % 2) = c) : (i : ℂ) + (off S + k) = c / 2 := by
  rw [off_eq, ← h]; push_cast; ring

lemma diff_eq {c : ℤ} (h : 2 * i - (2 * k + S % 2) = c) : (i : ℂ) - (off S + k) = c / 2 := by
  rw [off_eq, ← h]; push_cast; ring

lemma snd_eq {c : ℤ} (h : 2 * k + S % 2 = c) : off S + (k : ℂ) = c / 2 := by
  rw [off_eq, ← h]; push_cast; ring

section Zeros

variable {J a b l t : ℂ}

lemma mW_zero (h : l = a ∨ l - t = J + 1 ∨ l + t = J) : mW J a l t = 0 := by
  rcases h with h | h | h
  · rw [mW, h]; ring
  · rw [mW, h]; ring
  · rw [mW, h]; ring

lemma mE_zero (h : l + 1 + a = 0 ∨ l - t = -J - 1) : mE J a l t = 0 := by
  rcases h with h | h
  · rw [mE, h]; ring
  · rw [mE, h]; ring

lemma mS_zero (h : t = b ∨ l - t = -J - 1 ∨ l + t = J) : mS J b l t = 0 := by
  rcases h with h | h | h
  · rw [mS, h]; ring
  · rw [mS, h]; ring
  · rw [mS, h]; ring

lemma mN_zero (h : t + 1 + b = 0 ∨ l - t = J + 1) : mN J b l t = 0 := by
  rcases h with h | h
  · rw [mN, h]; ring
  · rw [mN, h]; ring

lemma cSW_zero (h : l = a ∨ t = b ∨ l + t = J ∨ l + t = J + 1) : cSW J a b l t = 0 := by
  rcases h with h | h | h | h <;> · rw [cSW, h]; ring

lemma cNE_zero (h : l + 1 + a = 0 ∨ t + 1 + b = 0) : cNE J a b l t = 0 := by
  rcases h with h | h <;> · rw [cNE, h]; ring

lemma cNW_zero (h : l = a ∨ t + 1 + b = 0 ∨ l - t = J + 1 ∨ l - t = J + 2) : cNW J a b l t = 0 := by
  rcases h with h | h | h | h <;> · rw [cNW, h]; ring

lemma cSE_zero (h : t = b ∨ l + 1 + a = 0 ∨ l - t = -J - 1 ∨ l - t = -J - 2) : cSE J a b l t = 0 := by
  rcases h with h | h | h | h <;> · rw [cSE, h]; ring

end Zeros

/-- The operators vanish at the sites outside the grid that the ladder operators read. -/
lemma op_off (hpar : (dn - S) % 2 = 0) (hs : ∀ i k, ¬OnGrid S m dn i k → g i k = 0) (hoff : ¬OnGrid S m dn i k) (hm : m ≤ 0 ∨ |m| ≤ i) (hn : dn ≤ 0 ∨ |dn| ≤ 2 * k + S % 2)
    (hu : (S : ℤ) ≤ 2 * i + (2 * k + S % 2)) :
    opM (off S) (S / 2) m (dn / 2) g i k = 0 ∧ opC (off S) (S / 2) m (dn / 2) g i k = 0 := by
  have hW : mW (S / 2) m i (off S + k) * g (i - 1) k = 0 := by
    by_cases h : OnGrid S m dn (i - 1) k
    · have h1 : 2 * i - (2 * k + S % 2) = S + 2 := by unfold OnGrid at h hoff; grind
      rw [mW_zero (.inr (.inl (by rw [diff_eq h1]; push_cast; ring))), zero_mul]
    · rw [hs _ _ h, mul_zero]
  have hE : mE (S / 2) m i (off S + k) * g (i + 1) k = 0 := by
    by_cases h : OnGrid S m dn (i + 1) k
    · have h1 : i + 1 + m = 0 ∨ 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2 := by unfold OnGrid at h hoff; grind
      rcases h1 with h1 | h1
      · rw [mE_zero (.inl (by exact_mod_cast h1)), zero_mul]
      · rw [mE_zero (.inr (by rw [diff_eq h1]; push_cast; ring)), zero_mul]
    · rw [hs _ _ h, mul_zero]
  have hS : mS (S / 2) (dn / 2) i (off S + k) * g i (k - 1) = 0 := by
    by_cases h : OnGrid S m dn i (k - 1)
    · have h1 : 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2 := by unfold OnGrid at h hoff; grind
      rw [mS_zero (.inr (.inl (by rw [diff_eq h1]; push_cast; ring))), zero_mul]
    · rw [hs _ _ h, mul_zero]
  have hN : mN (S / 2) (dn / 2) i (off S + k) * g i (k + 1) = 0 := by
    by_cases h : OnGrid S m dn i (k + 1)
    · have h1 : 2 * k + S % 2 = -dn - 2 ∨ 2 * i - (2 * k + S % 2) = S + 2 := by unfold OnGrid at h hoff; grind
      rcases h1 with h1 | h1
      · rw [mN_zero (.inl (by rw [snd_eq h1]; push_cast; ring)), zero_mul]
      · rw [mN_zero (.inr (by rw [diff_eq h1]; push_cast; ring)), zero_mul]
    · rw [hs _ _ h, mul_zero]
  have hSW : cSW (S / 2) m (dn / 2) i (off S + k) * g (i - 1) (k - 1) = 0 := by
    rw [hs _ _ (by unfold OnGrid at hoff ⊢; grind), mul_zero]
  have hNE : cNE (S / 2) m (dn / 2) i (off S + k) * g (i + 1) (k + 1) = 0 := by
    by_cases h : OnGrid S m dn (i + 1) (k + 1)
    · have h1 : i + 1 + m = 0 ∨ 2 * k + S % 2 = -dn - 2 := by unfold OnGrid at h hoff; grind
      rcases h1 with h1 | h1
      · rw [cNE_zero (.inl (by exact_mod_cast h1)), zero_mul]
      · rw [cNE_zero (.inr (by rw [snd_eq h1]; push_cast; ring)), zero_mul]
    · rw [hs _ _ h, mul_zero]
  have hNW : cNW (S / 2) m (dn / 2) i (off S + k) * g (i - 1) (k + 1) = 0 := by
    by_cases h : OnGrid S m dn (i - 1) (k + 1)
    · have h1 : 2 * k + S % 2 = -dn - 2 ∨ 2 * i - (2 * k + S % 2) = S + 2 ∨ 2 * i - (2 * k + S % 2) = S + 4 := by unfold OnGrid at h hoff; grind
      rcases h1 with h1 | h1 | h1
      · rw [cNW_zero (.inr (.inl (by rw [snd_eq h1]; push_cast; ring))), zero_mul]
      · rw [cNW_zero (.inr (.inr (.inl (by rw [diff_eq h1]; push_cast; ring)))), zero_mul]
      · rw [cNW_zero (.inr (.inr (.inr (by rw [diff_eq h1]; push_cast; ring)))), zero_mul]
    · rw [hs _ _ h, mul_zero]
  have hSE : cSE (S / 2) m (dn / 2) i (off S + k) * g (i + 1) (k - 1) = 0 := by
    by_cases h : OnGrid S m dn (i + 1) (k - 1)
    · have h1 : i + 1 + m = 0 ∨ 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2 ∨ 2 * i - (2 * k + S % 2) = -S - 4 := by unfold OnGrid at h hoff; grind
      rcases h1 with h1 | h1 | h1
      · rw [cSE_zero (.inr (.inl (by exact_mod_cast h1))), zero_mul]
      · rw [cSE_zero (.inr (.inr (.inl (by rw [diff_eq h1]; push_cast; ring)))), zero_mul]
      · rw [cSE_zero (.inr (.inr (.inr (by rw [diff_eq h1]; push_cast; ring)))), zero_mul]
    · rw [hs _ _ h, mul_zero]
  exact ⟨by rw [opM, hW, hE, hS, hN]; ring, by rw [opC, hSW, hNE, hNW, hSE, hs _ _ hoff]; ring⟩

lemma cut_on (h1 : OnGrid S m dn i k) : cut S m dn g i k = g i k := by rw [cut, ite_eq_left h1]
lemma cut_off (h1 : ¬OnGrid S m dn i k) : cut S m dn g i k = 0 := by rw [cut, ite_eq_right h1]

/-- The operators on a site of the grid do not see whether a function is cut. -/
lemma op_cut (hpar : (dn - S) % 2 = 0) (hm : m ≤ 0 → ∀ i k : ℤ, i < |m| → g i k = 0) (hn : dn ≤ 0 → ∀ i k : ℤ, 2 * k + S % 2 < |dn| → g i k = 0)
    (hd : ∀ i k : ℤ, (S : ℤ) < |2 * i - (2 * k + S % 2)| → g i k = 0) (hon : OnGrid S m dn i k) :
    opM (off S) (S / 2) m (dn / 2) (cut S m dn g) i k = opM (off S) (S / 2) m (dn / 2) g i k ∧
      opC (off S) (S / 2) m (dn / 2) (cut S m dn g) i k = opC (off S) (S / 2) m (dn / 2) g i k := by
  have key : ∀ (c : ℂ) (i' k' : ℤ), (¬OnGrid S m dn i' k' → c = 0 ∨ g i' k' = 0) → c * cut S m dn g i' k' = c * g i' k' := fun c i' k' h => by
    by_cases h1 : OnGrid S m dn i' k'
    · rw [cut_on h1]
    · rw [cut_off h1]
      rcases h h1 with h2 | h2 <;> rw [h2] <;> ring
  have hoff : ∀ i' k', ¬OnGrid S m dn i' k' → g i' k' = 0 ∨ ((0 < m ∧ i' < m) ∨ (0 < dn ∧ 2 * k' + S % 2 < dn) ∨ 2 * i' + (2 * k' + S % 2) < S) :=
    fun i' k' h => by
      by_cases h1 : m ≤ 0 ∧ i' < |m|
      · exact .inl (hm h1.1 _ _ h1.2)
      by_cases h2 : dn ≤ 0 ∧ 2 * k' + S % 2 < |dn|
      · exact .inl (hn h2.1 _ _ h2.2)
      by_cases h3 : (S : ℤ) < |2 * i' - (2 * k' + S % 2)|
      · exact .inl (hd _ _ h3)
      · right; unfold OnGrid at h; grind
  have hW := key (mW (S / 2) m i (off S + k)) (i - 1) k fun h => by
    rcases hoff _ _ h with h1 | h1
    · exact .inr h1
    · have h2 : i = m ∨ 2 * i + (2 * k + S % 2) = S := by unfold OnGrid at hon; grind
      rcases h2 with h2 | h2
      · exact .inl (mW_zero (.inl (by exact_mod_cast h2)))
      · exact .inl (mW_zero (.inr (.inr (by rw [sum_eq h2]; push_cast; ring))))
  have hE := key (mE (S / 2) m i (off S + k)) (i + 1) k fun h => by
    rcases hoff _ _ h with h1 | h1
    · exact .inr h1
    · exfalso; unfold OnGrid at hon; grind
  have hS := key (mS (S / 2) (dn / 2) i (off S + k)) i (k - 1) fun h => by
    rcases hoff _ _ h with h1 | h1
    · exact .inr h1
    · have h2 : 2 * k + S % 2 = dn ∨ 2 * i + (2 * k + S % 2) = S := by unfold OnGrid at hon; grind
      rcases h2 with h2 | h2
      · exact .inl (mS_zero (.inl (snd_eq h2)))
      · exact .inl (mS_zero (.inr (.inr (by rw [sum_eq h2]; push_cast; ring))))
  have hN := key (mN (S / 2) (dn / 2) i (off S + k)) i (k + 1) fun h => by
    rcases hoff _ _ h with h1 | h1
    · exact .inr h1
    · exfalso; unfold OnGrid at hon; grind
  have hSW := key (cSW (S / 2) m (dn / 2) i (off S + k)) (i - 1) (k - 1) fun h => by
    rcases hoff _ _ h with h1 | h1
    · exact .inr h1
    · have h2 : i = m ∨ 2 * k + S % 2 = dn ∨ 2 * i + (2 * k + S % 2) = S ∨ 2 * i + (2 * k + S % 2) = S + 2 := by unfold OnGrid at hon; grind
      rcases h2 with h2 | h2 | h2 | h2
      · exact .inl (cSW_zero (.inl (by exact_mod_cast h2)))
      · exact .inl (cSW_zero (.inr (.inl (snd_eq h2))))
      · exact .inl (cSW_zero (.inr (.inr (.inl (by rw [sum_eq h2]; push_cast; ring)))))
      · exact .inl (cSW_zero (.inr (.inr (.inr (by rw [sum_eq h2]; push_cast; ring)))))
  have hNE := key (cNE (S / 2) m (dn / 2) i (off S + k)) (i + 1) (k + 1) fun h => by
    rcases hoff _ _ h with h1 | h1
    · exact .inr h1
    · exfalso; unfold OnGrid at hon; grind
  have hNW := key (cNW (S / 2) m (dn / 2) i (off S + k)) (i - 1) (k + 1) fun h => by
    rcases hoff _ _ h with h1 | h1
    · exact .inr h1
    · have h2 : i = m := by unfold OnGrid at hon; grind
      exact .inl (cNW_zero (.inl (by exact_mod_cast h2)))
  have hSE := key (cSE (S / 2) m (dn / 2) i (off S + k)) (i + 1) (k - 1) fun h => by
    rcases hoff _ _ h with h1 | h1
    · exact .inr h1
    · have h2 : 2 * k + S % 2 = dn := by unfold OnGrid at hon; grind
      exact .inl (cSE_zero (.inl (snd_eq h2)))
  exact ⟨by rw [opM, opM, hW, hE, hS, hN], by rw [opC, opC, hSW, hNE, hNW, hSE, cut_on hon]⟩

/-- **The shift stays on the grid.** -/
theorem left_shift_aux {R : ℕ} {x : ℂ} (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn R x g) :
    IsLeft S (m + 1) (dn + 2) R x (cut S (m + 1) (dn + 2) (shift (off S) (S / 2) g)) := by
  have hs := h.support
  have c1 : ((m + 1 : ℤ) : ℂ) = m + 1 := by push_cast; rfl
  have c2 : ((dn + 2 : ℤ) : ℂ) / 2 = dn / 2 + 1 := by push_cast; ring
  have sNW0 : ∀ i k : ℤ, 2 * i - (2 * k + S % 2) = (S : ℤ) + 2 ∨ 2 * i - (2 * k + S % 2) = (S : ℤ) + 4 → sNW (S / 2) i (off S + k) = 0 := fun i k h => by
    rcases h with h | h <;> · rw [sNW, diff_eq h]; push_cast; ring
  have sSE0 : ∀ i k : ℤ, 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2 ∨ 2 * i - (2 * k + S % 2) = -(S : ℤ) - 4 → sSE (S / 2) i (off S + k) = 0 := fun i k h => by
    rcases h with h | h <;> · rw [sSE, diff_eq h]; push_cast; ring
  have sSW0 : ∀ i k : ℤ, 2 * i + (2 * k + S % 2) = (S : ℤ) ∨ 2 * i + (2 * k + S % 2) = (S : ℤ) + 2 → sSW (S / 2) i (off S + k) = 0 := fun i k h => by
    rcases h with h | h <;> · rw [sSW, sum_eq h]; push_cast; ring
  have hcut := fun (i k : ℤ) => op_cut (S := S) (m := m + 1) (dn := dn + 2) (i := i) (k := k) (g := shift (off S) (S / 2) g) (by omega)
    (fun hm (i k : ℤ) hi => by
      rw [shift, hs i k, hs (i - 1), hs (i + 1) (k + 1), hs (i - 1) (k + 1), hs (i + 1) (k - 1)]
      · ring
      all_goals unfold OnGrid; grind)
    (fun hm (i k : ℤ) hi => by
      rw [shift, hs i k, hs (i - 1), hs (i + 1) (k + 1), hs (i - 1) (k + 1), hs (i + 1) (k - 1)]
      · ring
      all_goals unfold OnGrid; grind)
    (fun (i k : ℤ) hi => by
      have a1 : sNW (S / 2) i (off S + k) * g (i - 1) (k + 1) = 0 := by
        by_cases h1 : 2 * i - (2 * k + S % 2) = S + 2 ∨ 2 * i - (2 * k + S % 2) = (S : ℤ) + 4
        · rw [sNW0 _ _ h1, zero_mul]
        · rw [hs _ _ (by unfold OnGrid; grind), mul_zero]
      have a2 : sSE (S / 2) i (off S + k) * g (i + 1) (k - 1) = 0 := by
        by_cases h1 : 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2 ∨ 2 * i - (2 * k + S % 2) = -(S : ℤ) - 4
        · rw [sSE0 _ _ h1, zero_mul]
        · rw [hs _ _ (by unfold OnGrid; grind), mul_zero]
      rw [shift, a1, a2, hs i k, hs (i - 1) (k - 1), hs (i + 1) (k + 1)]
      · ring
      all_goals unfold OnGrid; grind)
  have hop : ∀ i k, OnGrid S (m + 1) (dn + 2) i k → shift (off S) (S / 2) (opM (off S) (S / 2) m (dn / 2) g) i k = R * x * shift (off S) (S / 2) g i k ∧
      shift (off S) (S / 2) (opC (off S) (S / 2) m (dn / 2) g) i k = ((R / 2) ^ 2 + x ^ 2) * shift (off S) (S / 2) g i k := fun i k hon => by
    have hsite : ∀ i' k', (m ≤ 0 ∨ |m| ≤ i') → (dn ≤ 0 ∨ |dn| ≤ 2 * k' + S % 2) → (S : ℤ) ≤ 2 * i' + (2 * k' + S % 2) →
        opM (off S) (S / 2) m (dn / 2) g i' k' = R * x * g i' k' ∧ opC (off S) (S / 2) m (dn / 2) g i' k' = ((R / 2) ^ 2 + x ^ 2) * g i' k' :=
      fun i' k' a b c => by
        by_cases h1 : OnGrid S m dn i' k'
        · exact ⟨h.eqM _ _ h1, h.eqC _ _ h1⟩
        · obtain ⟨h2, h3⟩ := op_off hpar hs h1 a b c
          rw [h2, h3, hs _ _ h1]; simp
    have e0 := hsite i k (by unfold OnGrid at hon; grind) (by unfold OnGrid at hon; grind) (by unfold OnGrid at hon; grind)
    have e1 := hsite (i + 1) (k + 1) (by unfold OnGrid at hon; grind) (by unfold OnGrid at hon; grind) (by unfold OnGrid at hon; grind)
    have e2 := hsite (i - 1) (k + 1) (by unfold OnGrid at hon; grind) (by unfold OnGrid at hon; grind) (by unfold OnGrid at hon; grind)
    have e3 := hsite (i + 1) (k - 1) (by unfold OnGrid at hon; grind) (by unfold OnGrid at hon; grind) (by unfold OnGrid at hon; grind)
    by_cases h1 : 2 * i + (2 * k + S % 2) = S ∨ 2 * i + (2 * k + S % 2) = (S : ℤ) + 2
    · simp only [shift, sSW0 _ _ h1, e0, e1, e2, e3]
      constructor <;> ring
    · have e4 := hsite (i - 1) (k - 1) (by unfold OnGrid at hon; grind) (by unfold OnGrid at hon; grind) (by unfold OnGrid at hon; grind)
      simp only [shift, e0, e1, e2, e3, e4]
      constructor <;> ring
  have hcomm : ∀ i k, OnGrid S (m + 1) (dn + 2) i k →
      opM (off S) (S / 2) (m + 1) (dn / 2 + 1) (shift (off S) (S / 2) g) i k = shift (off S) (S / 2) (opM (off S) (S / 2) m (dn / 2) g) i k ∧
      opC (off S) (S / 2) (m + 1) (dn / 2 + 1) (shift (off S) (S / 2) g) i k = shift (off S) (S / 2) (opC (off S) (S / 2) m (dn / 2) g) i k := fun i k hon => by
    have q0 : (0 : ℤ) ≤ 2 * k + S % 2 := by unfold OnGrid at hon; grind
    have w : ∀ c : ℤ, 2 * k + S % 2 ≠ -c → 2 * (off S + k) + c ≠ 0 := fun c hc h => hc (by
      rw [snd_eq rfl] at h
      have h1 : ((2 * k + S % 2 + c : ℤ) : ℂ) = 0 := by push_cast at h ⊢; linear_combination h
      have := Int.cast_eq_zero.1 h1; omega)
    have t0 : 2 * (off S + k) + 1 ≠ 0 := by simpa using w 1 (by omega)
    have t2 : 2 * (off S + k) + 3 ≠ 0 := by simpa using w 3 (by omega)
    by_cases hk : 2 * k + S % 2 = 1
    · have hk0 : k = 0 := by omega
      by_cases hd : dn = -1
      · have hh : off S + (k : ℂ) = 1 / 2 := by rw [snd_eq hk]; push_cast; ring
        have hn : (dn : ℂ) / 2 = -1 / 2 := by rw [hd]; push_cast; ring
        rw [hn]
        have hg : ∀ i j, j < k → g i j = 0 := fun i j hj => hs _ _ (by unfold OnGrid; grind)
        have hi : 2 * i = S - 1 ∨ 2 * i = S + 1 := by unfold OnGrid at hon; grind
        have h3 : g (i + 1 + 1) k = 0 := hs _ _ (by unfold OnGrid; grind)
        have hi' : 2 * (i : ℂ) = S - 1 ∨ 2 * (i : ℂ) = S + 1 := hi.imp (fun h => by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h) fun h => by
          exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h
        have h1 : ((i : ℂ) + 1 / 2 - S / 2) * (i - 1 / 2 - S / 2) = 0 := by
          rcases hi' with h | h
          · rw [show (i : ℂ) + 1 / 2 - S / 2 = 0 by linear_combination h / 2, zero_mul]
          · rw [show (i : ℂ) - 1 / 2 - S / 2 = 0 by linear_combination h / 2, mul_zero]
        have h2 : ((S : ℂ) / 2 - i - 1 / 2) * g (i + 1) k = 0 := by
          rcases hi with h | h
          · rw [show (S : ℂ) / 2 - i - 1 / 2 = 0 by
              have h' : 2 * (i : ℂ) = S - 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h
              linear_combination -h' / 2, zero_mul]
          · rw [hs _ _ (by unfold OnGrid; grind), mul_zero]
        exact ⟨shift_opM_neg hh hg h1 h2 h3, shift_opC_neg hh hg h1 h2 h3⟩
      · have hg : ∀ i j, j ≤ k → g i j = 0 := fun i j hj => hs _ _ (by unfold OnGrid at hon ⊢; grind)
        exact ⟨shift_M_first _ _ _ _ _ _ _ t0 t2 hg, shift_C_first _ _ _ _ _ _ _ t0 t2 hg⟩
    · have t1 : 2 * (off S + k) - 1 ≠ 0 := by simpa [sub_eq_add_neg] using w (-1) (by omega)
      exact ⟨shift_opM _ _ _ _ _ _ _ t0 t1 t2, shift_opC _ _ _ _ _ _ _ t0 t1 t2⟩
  refine ⟨fun i k h1 => cut_off h1, fun i k hon => ?_, fun i k hon => ?_⟩
  · rw [(hcut i k hon).1, c1, c2, (hcomm i k hon).1, (hop i k hon).1, cut_on hon]
  · rw [(hcut i k hon).2, c1, c2, (hcomm i k hon).2, (hop i k hon).2, cut_on hon]

end TwoReflections.Left
