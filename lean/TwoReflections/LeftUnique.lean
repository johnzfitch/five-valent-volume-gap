/-
"Two Reflections at Fixed Common Spin", the left problem: the joint eigenfunction is unique up to a factor.

If `|m| ≥ |n| + J`, the grid starts at one corner and the two equations determine all values from there (`corner_zero`). Otherwise the shift
`(m, n) → (m + 1, n + 1)` is injective, because `back` inverts it up to a factor that is not zero for `r, p > 0` (`shift_zero`), and a path of shifts and
of changes of the sign of `n` leads to the first case.
-/
import TwoReflections.LeftSolution
import TwoReflections.LeftFlip
import TwoReflections.LeftBackShift

namespace TwoReflections.Left

open Complex

variable {S R : ℕ} {m dn : ℤ} {x : ℂ} {g g' : Fun}

/-- A linear combination. -/
lemma IsLeft.comb (h : IsLeft S m dn R x g) (h' : IsLeft S m dn R x g') (c : ℂ) : IsLeft S m dn R x fun i k => g' i k - c * g i k where
  support i k hk := by rw [h.support i k hk, h'.support i k hk, mul_zero, sub_zero]
  eqM i k hk := by
    have a := h.eqM i k hk
    have b := h'.eqM i k hk
    rw [opM] at a b ⊢; linear_combination b - c * a
  eqC i k hk := by
    have a := h.eqC i k hk
    have b := h'.eqC i k hk
    rw [opC] at a b ⊢; linear_combination b - c * a

/-- The solutions are multiples of one another. -/
def Uniq (S : ℕ) (m dn : ℤ) (R : ℕ) (x : ℂ) : Prop := ∀ g g', IsLeft S m dn R x g → IsLeft S m dn R x g' → g ≠ 0 → ∃ c : ℂ, ∀ i k, g' i k - c * g i k = 0

lemma halfZ_ne {z : ℂ} {c : ℤ} (h : z = c / 2) (hc : c ≠ 0) : z ≠ 0 := by
  rw [h]; exact div_ne_zero (Int.cast_ne_zero.2 hc) two_ne_zero

/-- **The first case**: a solution that vanishes at the corner vanishes. -/
theorem corner_zero (hS : 0 < S) (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn R x g) (hm : |dn| + S ≤ 2 * m)
    (h0 : ∀ i k, i = m → 2 * i - (2 * k + S % 2) = S → g i k = 0) : g = 0 := by
  have key : ∀ N : ℕ, ∀ i k : ℤ, i + k < N → g i k = 0 := by
    intro N
    induction N with
    | zero => exact fun i k hu => h.support _ _ fun hh => by have := abs_nonneg m; have := abs_nonneg dn; unfold OnGrid at hh; push_cast at hu; omega
    | succ N ih =>
      have ne1 : ∀ i k : ℤ, i + k < N + 1 → m < i → g i k = 0 := fun i k hu hi => by
        by_cases hon : OnGrid S m dn i k
        · have hon' : OnGrid S m dn (i - 1) (k - 1) := by unfold OnGrid at hon ⊢; grind
          have E := h.eqC _ _ hon'
          rw [opC, ih (i - 1) (k - 1) (by omega), ih (i - 1 - 1) (k - 1 - 1) (by omega), ih (i - 1 - 1) (k - 1 + 1) (by omega), ih (i - 1 + 1) (k - 1 - 1) (by omega),
            sub_add_cancel, sub_add_cancel] at E
          have E' : cNE (S / 2) m (dn / 2) ((i - 1 : ℤ) : ℂ) (off S + ((k - 1 : ℤ) : ℂ)) * g i k = 0 := by linear_combination E
          refine (mul_eq_zero.1 E').resolve_left ?_
          have e := snd_eq (S := S) (k := k) rfl
          have hk := hon'.2.1
          have hu' := hon'.2.2.2
          have hd := abs_nonneg dn
          have hd' := neg_abs_le dn
          have hs := off_half S
          rw [cNE]
          push_cast at e ⊢
          refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) (mul_ne_zero ?_ ?_)
          · exact halfZ_ne (c := 2 * (i + m)) (by push_cast; ring) (by omega)
          · exact halfZ_ne (c := 2 * k + S % 2 + dn) (by push_cast; linear_combination e) (by omega)
          · exact halfZ_ne (c := 2 * i + (2 * k + S % 2) + S) (by push_cast; linear_combination e) (by omega)
          · exact halfZ_ne (c := 2 * i + (2 * k + S % 2) + S + 2) (by push_cast; linear_combination e) (by omega)
          · exact halfZ_ne (c := 4 * i - 2) (by push_cast; ring) (by omega)
          · exact halfZ_ne (c := 2 * (2 * k + S % 2) - 2) (by push_cast; linear_combination 2 * e) (by omega)
        · exact h.support _ _ hon
      intro i k hu
      push_cast at hu
      by_cases hon : OnGrid S m dn i k
      · rcases lt_or_ge m i with hi | hi
        · exact ne1 i k hu hi
        · have hi' : i = m := by have := hon.1; have := le_abs_self m; omega
          by_cases hc : 2 * i - (2 * k + S % 2) = S
          · exact h0 i k hi' hc
          · have hon' : OnGrid S m dn i (k - 1) := by unfold OnGrid at hon ⊢; grind
            have E := h.eqM _ _ hon'
            rw [opM, ih i (k - 1) (by omega), ih (i - 1) (k - 1) (by omega), ne1 (i + 1) (k - 1) (by omega) (by omega), ih i (k - 1 - 1) (by omega), sub_add_cancel] at E
            have E' : mN (S / 2) (dn / 2) (i : ℂ) (off S + ((k - 1 : ℤ) : ℂ)) * g i k = 0 := by linear_combination E
            refine (mul_eq_zero.1 E').resolve_left ?_
            have e := snd_eq (S := S) (k := k) rfl
            have hk := hon'.2.1
            have hu' := hon'.2.2.2
            have hw := (abs_le.1 hon'.2.2.1).2
            have hd := abs_nonneg dn
            have hd' := neg_abs_le dn
            rw [mN]
            push_cast at e ⊢
            refine div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)) ?_
            · exact halfZ_ne (c := 2 * k + S % 2 + dn) (by push_cast; linear_combination e) (by omega)
            · exact halfZ_ne (c := S - 2 * i + (2 * k + S % 2)) (by push_cast; linear_combination e) (by omega)
            · exact halfZ_ne (c := 2 * i + (2 * k + S % 2) + S + 2) (by push_cast; linear_combination e) (by omega)
            · exact halfZ_ne (c := 2 * (2 * k + S % 2) - 2) (by push_cast; linear_combination 2 * e) (by omega)
      · exact h.support _ _ hon
  funext i k
  exact key ((i + k).toNat + 1) i k (by push_cast; omega)

lemma uniq_corner (hS : 0 < S) (hpar : (dn - S) % 2 = 0) (hm : |dn| + S ≤ 2 * m) : Uniq S m dn R x := fun g g' h h' hg => by
  have hc : g m (m - (S + S % 2) / 2) ≠ 0 := fun h0 => hg (corner_zero hS hpar h hm fun i k h1 h2 => by
    rw [show k = m - (S + S % 2) / 2 by omega, h1]; exact h0)
  refine ⟨g' m (m - (S + S % 2) / 2) / g m (m - (S + S % 2) / 2), fun i k => congrFun (congrFun (corner_zero hS hpar (h.comb h' _) hm fun i k h1 h2 => ?_) i) k⟩
  rw [show k = m - (S + S % 2) / 2 by omega, h1, div_mul_cancel₀ _ hc, sub_self]

/-- The factor of `back ∘ shift` is not zero. -/
lemma factor_ne {p : ℝ} (hR0 : 0 < R) (hp : 0 < p) (μ : ℤ) :
    ((μ / 2 : ℂ) ^ 4 - 2 * (μ / 2) ^ 2 * ((R / 2) ^ 2 + (p * I) ^ 2) + ((R / 2) ^ 2 + (p * I) ^ 2) ^ 2 - (R * (p * I)) ^ 2) ≠ 0 := fun h => by
  have hR : (0 : ℝ) < R := by exact_mod_cast hR0
  have e : (((((μ : ℝ) / 2) ^ 2 - (R / 2) ^ 2 + p ^ 2) ^ 2 + (R * p) ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination h + (2 * ((μ : ℂ) / 2) ^ 2 * p ^ 2 - 2 * (R / 2 : ℂ) ^ 2 * p ^ 2 - (I ^ 2 - 1) * p ^ 4 + R ^ 2 * p ^ 2) * I_sq
  have : 0 < (R * p) ^ 2 := by positivity
  have := ofReal_eq_zero.1 e
  nlinarith [sq_nonneg (((μ : ℝ) / 2) ^ 2 - (R / 2) ^ 2 + p ^ 2)]

end TwoReflections.Left
