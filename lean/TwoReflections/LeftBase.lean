/-
"Two Reflections at Fixed Common Spin", the left problem: a solution for `J = r` at the patterns where the grid begins at one site,
`|m| = a > |n| + J`. It is defined row by row from the first-order system of `LeftFirst.lean`, which is consistent by `east_of_north`.
-/
import TwoReflections.LeftConsistent
import TwoReflections.LeftEdge

namespace TwoReflections.Left

/-- The first-order equation for the value at `(i, k)` from the centre `(i - 1, k)`. -/
def EastAt (S : ℕ) (m dn : ℤ) (x : ℂ) (g : Fun) (i k : ℤ) : Prop :=
  East (S / 2) m (dn / 2) x (i - 1) (off S + k) (g i k) (g (i - 2) k) (g (i - 1) (k - 1)) (g (i - 1) k)

/-- The first-order equation for the value at `(i, k)` from the centre `(i, k - 1)`. -/
def NorthAt (S : ℕ) (m dn : ℤ) (x : ℂ) (g : Fun) (i k : ℤ) : Prop :=
  North (S / 2) m (dn / 2) x i (off S + k - 1) (g i k) (g (i - 1) (k - 1)) (g i (k - 2)) (g i (k - 1))

variable {S : ℕ} {a dn : ℤ} {x : ℂ} {g : Fun}

section Trivial

variable (hS : 0 < S) (hpar : (dn - S) % 2 = 0) (ha : |dn| + S + 2 ≤ 2 * a) (hg : ∀ i k, ¬OnGrid S (-a) dn i k → g i k = 0)
include hS hpar ha hg

/-- East of the grid and at its west wall the equation is empty. -/
lemma eastAt_off {i k : ℤ} (h : ¬OnGrid S (-a) dn i k ∨ i = a) : EastAt S (-a) dn x g i k := by
  have e1 : ((i : ℂ) - 1 + 1 + ((-a : ℤ) : ℂ)) * g i k = 0 := by
    rcases h with h | h
    · rw [hg _ _ h, mul_zero]
    · rw [h]; push_cast; ring
  have e2 : g (i - 1) (k - 1) = 0 := hg _ _ (by unfold OnGrid at h ⊢; grind)
  have e3 : ((S : ℂ) / 2 - (i - 1 - (off S + k))) * g (i - 1) k = 0 := by
    by_cases h1 : 2 * i - (2 * k + S % 2) = S + 2
    · rw [show (S : ℂ) / 2 - (i - 1 - (off S + k)) = 0 by linear_combination -(diff_eq h1) - (by push_cast; ring : (((S + 2 : ℤ) : ℂ)) / 2 = S / 2 + 1), zero_mul]
    · rw [hg _ _ (by unfold OnGrid at h ⊢; grind), mul_zero]
  have e4 : ((S : ℂ) / 2 - (i - 1 - (off S + k))) * ((S : ℂ) / 2 + 1 - (i - 1 - (off S + k))) * g (i - 2) k = 0 := by
    by_cases h1 : 2 * i - (2 * k + S % 2) = S + 2
    · rw [show (S : ℂ) / 2 - (i - 1 - (off S + k)) = 0 by linear_combination -(diff_eq h1) - (by push_cast; ring : (((S + 2 : ℤ) : ℂ)) / 2 = S / 2 + 1), zero_mul, zero_mul]
    by_cases h2 : 2 * i - (2 * k + S % 2) = S + 4
    · rw [show (S : ℂ) / 2 + 1 - (i - 1 - (off S + k)) = 0 by linear_combination -(diff_eq h2) - (by push_cast; ring : (((S + 4 : ℤ) : ℂ)) / 2 = S / 2 + 2), mul_zero, zero_mul]
    · rw [hg _ _ (by unfold OnGrid at h ⊢; grind), mul_zero]
  unfold EastAt East
  rw [e2]
  linear_combination ((i : ℂ) - 1 + (off S + k) + S / 2 + 1) * ((S / 2 + 1 + (i - 1 - (off S + k))) * (i - 1 + (off S + k) + S / 2 + 2)) * e1 -
    (i - 1 - ((-a : ℤ) : ℂ)) * (i - 1 + (off S + k) - S / 2) * e4 + (2 * (i - 1) + 1) * (i - 1 + (off S + k) + S / 2 + 1) * x * e3

/-- Off the grid and on its first diagonal the other equation is empty. -/
lemma northAt_off {i k : ℤ} (h : ¬OnGrid S (-a) dn i k ∨ 2 * i - (2 * k + S % 2) = S) : NorthAt S (-a) dn x g i k := by
  have c1 : 2 * i - (2 * k + S % 2) = S → (S : ℂ) / 2 + 1 - (i - (off S + k - 1)) = 0 := fun h1 => by
    linear_combination -(diff_eq h1) + (by push_cast; ring : (((S : ℤ) : ℂ)) / 2 = S / 2)
  have c2 : 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2 → (S : ℂ) / 2 + (i - (off S + k - 1)) = 0 := fun h1 => by
    linear_combination (diff_eq h1) + (by push_cast; ring : (((-(S : ℤ) - 2 : ℤ) : ℂ)) / 2 = -S / 2 - 1)
  have c3 : 2 * i - (2 * k + S % 2) = -(S : ℤ) - 4 → (S : ℂ) / 2 + 1 + (i - (off S + k - 1)) = 0 := fun h1 => by
    linear_combination (diff_eq h1) + (by push_cast; ring : (((-(S : ℤ) - 4 : ℤ) : ℂ)) / 2 = -S / 2 - 2)
  have e1 : ((S : ℂ) / 2 + 1 - (i - (off S + k - 1))) * g i k = 0 := by
    rcases h with h | h
    · rw [hg _ _ h, mul_zero]
    · rw [c1 h, zero_mul]
  have e2 : ((S : ℂ) / 2 + 1 - (i - (off S + k - 1))) * g (i - 1) (k - 1) = 0 := by
    by_cases h1 : 2 * i - (2 * k + S % 2) = S
    · rw [c1 h1, zero_mul]
    · rw [hg _ _ (by unfold OnGrid at h ⊢; grind), mul_zero]
  have e3 : ((S : ℂ) / 2 + (i - (off S + k - 1))) * g i (k - 1) = 0 := by
    by_cases h1 : 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2
    · rw [c2 h1, zero_mul]
    · rw [hg _ _ (by unfold OnGrid at h ⊢; grind), mul_zero]
  have e4 : ((S : ℂ) / 2 + (i - (off S + k - 1))) * ((S : ℂ) / 2 + 1 + (i - (off S + k - 1))) * g i (k - 2) = 0 := by
    by_cases h1 : 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2
    · rw [c2 h1, zero_mul, zero_mul]
    by_cases h2 : 2 * i - (2 * k + S % 2) = -(S : ℤ) - 4
    · rw [c3 h2, mul_zero, zero_mul]
    · rw [hg _ _ (by unfold OnGrid at h ⊢; grind), mul_zero]
  unfold NorthAt North
  linear_combination ((i : ℂ) + (off S + k - 1) + S / 2 + 1) * ((off S + k - 1 + 1 + dn / 2) * (i + (off S + k - 1) + S / 2 + 2)) * e1 -
    (off S + k - 1 - dn / 2) * (i + (off S + k - 1) - S / 2) * e4 -
    (2 * (off S + k - 1) + 1) * ((i - ((-a : ℤ) : ℂ)) * (i + (off S + k - 1) - S / 2)) * e2 +
    (2 * (off S + k - 1) + 1) * (i + (off S + k - 1) + S / 2 + 1) * x * e3

/-- **All equations** follow from one for each site. -/
theorem first_order (hE : ∀ i k, OnGrid S (-a) dn i k → 2 * i - (2 * k + S % 2) = S → i ≠ a → EastAt S (-a) dn x g i k)
    (hN : ∀ i k, OnGrid S (-a) dn i k → 2 * i - (2 * k + S % 2) ≠ S → NorthAt S (-a) dn x g i k) (N : ℕ) :
    ∀ i k, i + k < a + N → EastAt S (-a) dn x g i k ∧ NorthAt S (-a) dn x g i k := by
  induction N with
  | zero => exact fun i k h => ⟨eastAt_off hS hpar ha hg (.inl (by unfold OnGrid; grind)), northAt_off hS hpar ha hg (.inl (by unfold OnGrid; grind))⟩
  | succ N ih =>
    intro i k h
    by_cases h0 : OnGrid S (-a) dn i k
    swap
    · exact ⟨eastAt_off hS hpar ha hg (.inl h0), northAt_off hS hpar ha hg (.inl h0)⟩
    by_cases h1 : 2 * i - (2 * k + S % 2) = S
    · refine ⟨?_, northAt_off hS hpar ha hg (.inr h1)⟩
      by_cases h2 : i = a
      · exact eastAt_off hS hpar ha hg (.inr h2)
      · exact hE i k h0 h1 h2
    refine ⟨?_, hN i k h0 h1⟩
    push_cast at h
    have n11 : North (S / 2) ((-a : ℤ) : ℂ) (dn / 2) x ((i : ℂ) - 1) ((off S + k) - 1) (g (i - 1) k) (g (i - 2) (k - 1)) (g (i - 1) (k - 2)) (g (i - 1) (k - 1)) := by
      have h2 := (ih (i - 1) k (by omega)).2
      unfold NorthAt at h2
      push_cast at h2 ⊢
      ring_nf at h2 ⊢
      exact h2
    have e11 : East (S / 2) ((-a : ℤ) : ℂ) (dn / 2) x ((i : ℂ) - 1) ((off S + k) - 1) (g i (k - 1)) (g (i - 2) (k - 1)) (g (i - 1) (k - 2)) (g (i - 1) (k - 1)) := by
      have h2 := (ih i (k - 1) (by omega)).1
      unfold EastAt at h2
      push_cast at h2 ⊢
      ring_nf at h2 ⊢
      exact h2
    have n21 : North (S / 2) ((-a : ℤ) : ℂ) (dn / 2) x ((i : ℂ) - 2) ((off S + k) - 1) (g (i - 2) k) (g (i - 3) (k - 1)) (g (i - 2) (k - 2)) (g (i - 2) (k - 1)) := by
      have h2 := (ih (i - 2) k (by omega)).2
      unfold NorthAt at h2
      push_cast at h2 ⊢
      ring_nf at h2 ⊢
      exact h2
    have e12 : East (S / 2) ((-a : ℤ) : ℂ) (dn / 2) x ((i : ℂ) - 1) ((off S + k) - 2) (g i (k - 2)) (g (i - 2) (k - 2)) (g (i - 1) (k - 3)) (g (i - 1) (k - 2)) := by
      have h2 := (ih i (k - 2) (by omega)).1
      unfold EastAt at h2
      push_cast at h2 ⊢
      ring_nf at h2 ⊢
      exact h2
    have e21 : East (S / 2) ((-a : ℤ) : ℂ) (dn / 2) x ((i : ℂ) - 2) ((off S + k) - 1) (g (i - 1) (k - 1)) (g (i - 3) (k - 1)) (g (i - 2) (k - 2)) (g (i - 2) (k - 1)) := by
      have h2 := (ih (i - 1) (k - 1) (by omega)).1
      unfold EastAt at h2
      push_cast at h2 ⊢
      ring_nf at h2 ⊢
      exact h2
    have n12 : North (S / 2) ((-a : ℤ) : ℂ) (dn / 2) x ((i : ℂ) - 1) ((off S + k) - 2) (g (i - 1) (k - 1)) (g (i - 2) (k - 2)) (g (i - 1) (k - 3)) (g (i - 1) (k - 2)) := by
      have h2 := (ih (i - 1) (k - 1) (by omega)).2
      unfold NorthAt at h2
      push_cast at h2 ⊢
      ring_nf at h2 ⊢
      exact h2
    have n0 := hN i k h0 h1
    have q1 : (0 : ℤ) < 2 * k + S % 2 + dn ∧ 2 * a ≤ 2 * i := by unfold OnGrid at h0; grind
    have q2 : (2 : ℤ) ≤ 2 * k + S % 2 := by unfold OnGrid at h0; grind
    have ne : ∀ c : ℤ, c ≠ 0 → (c : ℂ) / 2 ≠ 0 := fun c hc => div_ne_zero (Int.cast_ne_zero.2 hc) two_ne_zero
    have hs := sum_eq (S := S) (i := i) (k := k) rfl
    have hd := diff_eq (S := S) (i := i) (k := k) rfl
    have ht := snd_eq (S := S) (k := k) rfl
    have z1 : (i : ℂ) + (off S + k) + S / 2 - 1 ≠ 0 := by
      rw [hs]; convert ne (2 * i + (2 * k + S % 2) + S - 2) (by unfold OnGrid at h0; grind) using 1; push_cast; ring
    have z2 : (i : ℂ) + (off S + k) + S / 2 - 2 ≠ 0 := by
      rw [hs]; convert ne (2 * i + (2 * k + S % 2) + S - 4) (by unfold OnGrid at h0; grind) using 1; push_cast; ring
    have z3 : off S + k + (dn : ℂ) / 2 ≠ 0 := by
      rw [ht]; convert ne (2 * k + S % 2 + dn) (by omega) using 1; push_cast; ring
    have z4 : (S : ℂ) / 2 - (i - (off S + k)) ≠ 0 := by
      rw [hd]; convert ne (S - (2 * i - (2 * k + S % 2))) (by omega) using 1; push_cast; ring
    refine (east_of_north (l := i) (t := off S + k) z1 z2 z3 z4 n0 n11 e11 n21 e12 e21 n12)

end Trivial

end TwoReflections.Left
