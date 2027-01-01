/-
"Two Reflections at Fixed Common Spin", the left problem: the moments `S_s(t) = ∑_ℓ s^(ℓ + t) (2ℓ + 1) g(ℓ, t)`, `s = ±1`, of a row.

In the rational gauge `S_s(t)` is the component of the common spin along the axis of the first pair, with the extreme value `± J`. On it the
combination `opC - s opM`, which has the eigenvalue `(r - s x)²`, closes: it is a three-term operator in `t` alone, symmetric in the three numbers
`J`, `J + m`, `n`. The raising operator and the shift also act on the moments. No boundary condition is used here; the rows are finite.
-/
import TwoReflections.LeftGrid

namespace TwoReflections.Left

open Function

/-- All rows of `g` are finite. -/
def RowFinite (g : Fun) : Prop := ∀ k, (support fun i => g i k).Finite

/-- The moment of a row. -/
noncomputable def moment (s : ℂ) (g : Fun) (k : ℤ) : ℂ := ∑ᶠ i : ℤ, s ^ (i + k) * (2 * i + 1) * g i k

/-- The numerators of the three-term operator: `(t - J) (t - n) (t - J - m)`, and `(t + J) (t + n) (t + J + m)`. -/
noncomputable def lower (J m n t : ℂ) : ℂ := 2 * ((t - J) * (t - n) * (t - (J + m))) / (2 * t + 1)
noncomputable def upper (J m n t : ℂ) : ℂ := 2 * ((t + 1 + J) * (t + 1 + n) * (t + 1 + (J + m))) / (2 * t + 1)
noncomputable def middle (J m n t : ℂ) : ℂ := J ^ 2 + (J + m) ^ 2 + n ^ 2 - 2 * t * (t + 1) - 1

variable {g : Fun} {s : ℂ}

lemma fin_mul (hg : RowFinite g) (c : ℤ → ℂ) (k : ℤ) : (support fun i => c i * g i k).Finite :=
  (hg k).subset fun i hi => by
    rw [mem_support] at hi ⊢
    exact right_ne_zero_of_mul hi

lemma fin_west (hg : RowFinite g) (c : ℤ → ℂ) (k : ℤ) : (support fun i => c i * g (i - 1) k).Finite :=
  (((hg k).preimage (sub_left_injective (b := (1 : ℤ))).injOn)).subset fun i hi => by
    rw [mem_support] at hi
    exact right_ne_zero_of_mul hi

lemma fin_east (hg : RowFinite g) (c : ℤ → ℂ) (k : ℤ) : (support fun i => c i * g (i + 1) k).Finite :=
  (((hg k).preimage (add_left_injective (1 : ℤ)).injOn)).subset fun i hi => by
    rw [mem_support] at hi
    exact right_ne_zero_of_mul hi

lemma sum_west (c : ℤ → ℂ) (k : ℤ) : ∑ᶠ i : ℤ, c i * g (i - 1) k = ∑ᶠ i : ℤ, c (i + 1) * g i k := by
  rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ))]
  simp

lemma sum_east (c : ℤ → ℂ) (k : ℤ) : ∑ᶠ i : ℤ, c i * g (i + 1) k = ∑ᶠ i : ℤ, c (i - 1) * g i k := by
  rw [← finsum_comp_equiv (Equiv.subRight (1 : ℤ))]
  simp

/-- The moment of a nine-point operator: the coefficients are collected on each of the three rows. -/
lemma moment_nine (hg : RowFinite g) (w a0 aW aE aS aN aSW aNE aNW aSE : ℤ → ℂ) (k : ℤ) {pS p0 pN : ℂ} {z : ℤ → ℂ}
    (hS : ∀ i, w i * aS i + w (i + 1) * aSW (i + 1) + w (i - 1) * aSE (i - 1) = pS * z i)
    (h0 : ∀ i, w i * a0 i + w (i + 1) * aW (i + 1) + w (i - 1) * aE (i - 1) = p0 * z i)
    (hN : ∀ i, w i * aN i + w (i + 1) * aNW (i + 1) + w (i - 1) * aNE (i - 1) = pN * z i) :
    ∑ᶠ i : ℤ, w i * (a0 i * g i k + aW i * g (i - 1) k + aE i * g (i + 1) k + aS i * g i (k - 1) + aN i * g i (k + 1) +
      aSW i * g (i - 1) (k - 1) + aNE i * g (i + 1) (k + 1) + aNW i * g (i - 1) (k + 1) + aSE i * g (i + 1) (k - 1)) =
      pS * ∑ᶠ i, z i * g i (k - 1) + p0 * ∑ᶠ i, z i * g i k + pN * ∑ᶠ i, z i * g i (k + 1) := by
  have key : ∀ (b bW bE : ℤ → ℂ) (p : ℂ) (k : ℤ), (∀ i, w i * b i + w (i + 1) * bW (i + 1) + w (i - 1) * bE (i - 1) = p * z i) →
      (support fun i => w i * b i * g i k + w i * bW i * g (i - 1) k + w i * bE i * g (i + 1) k).Finite ∧
      ∑ᶠ i : ℤ, (w i * b i * g i k + w i * bW i * g (i - 1) k + w i * bE i * g (i + 1) k) = p * ∑ᶠ i, z i * g i k := by
    intro b bW bE p k h
    have f1 := fin_mul hg (fun i => w i * b i) k
    have f2 := fin_west hg (fun i => w i * bW i) k
    have f3 := fin_east hg (fun i => w i * bE i) k
    have f12 : (support fun i => w i * b i * g i k + w i * bW i * g (i - 1) k).Finite := (f1.union f2).subset (support_add _ _)
    refine ⟨(f12.union f3).subset (support_add _ _), ?_⟩
    rw [finsum_add_distrib f12 f3, finsum_add_distrib f1 f2, sum_west (fun i => w i * bW i), sum_east (fun i => w i * bE i),
      ← finsum_add_distrib f1 (fin_mul hg (fun i => w (i + 1) * bW (i + 1)) k), ← finsum_add_distrib _ (fin_mul hg (fun i => w (i - 1) * bE (i - 1)) k),
      mul_finsum]
    · refine finsum_congr fun i => ?_
      linear_combination g i k * h i
    · exact ((fin_mul hg (fun i => w i * b i) k).union (fin_mul hg (fun i => w (i + 1) * bW (i + 1)) k)).subset (support_add _ _)
  obtain ⟨f1, e1⟩ := key aS aSW aSE pS (k - 1) hS
  obtain ⟨f2, e2⟩ := key a0 aW aE p0 k h0
  obtain ⟨f3, e3⟩ := key aN aNW aNE pN (k + 1) hN
  rw [← e1, ← e2, ← e3, ← finsum_add_distrib f1 f2, ← finsum_add_distrib ((f1.union f2).subset (support_add _ _)) f3]
  refine finsum_congr fun i => ?_
  ring

section Algebra

variable (J m n : ℂ) {l t : ℂ}

lemma cancel_den {a : ℂ} (ha : a ≠ 0) (b c : ℂ) : a * (b / (a * c)) = b / c := by
  rw [mul_div_assoc', mul_div_mul_left _ _ ha]

lemma row_middle (t : ℂ) (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) :
    (2 * l + 1) * c0 J m n l t - ((2 * (l + 1) + 1) * mW J m (l + 1) t + (2 * (l - 1) + 1) * mE J m (l - 1) t) = middle J m n t * (2 * l + 1) := by
  simp only [c0, mW, mE, middle, den_sub, den_add, mul_div_cancel₀ _ l1, mul_div_cancel₀ _ l2]
  ring

lemma row_south (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t0 : 2 * t + 1 ≠ 0) :
    (2 * (l + 1) + 1) * cSW J m n (l + 1) t + (2 * (l - 1) + 1) * cSE J m n (l - 1) t - (2 * l + 1) * mS J n l t = lower J m n t * (2 * l + 1) := by
  simp only [cSW, cSE, mS, lower, den_sub, den_add, cancel_den l1, cancel_den l2]
  rw [mul_comm (2 : ℂ) t] at t0
  field_simp
  ring

lemma row_north (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t0 : 2 * t + 1 ≠ 0) :
    (2 * (l + 1) + 1) * cNW J m n (l + 1) t + (2 * (l - 1) + 1) * cNE J m n (l - 1) t - (2 * l + 1) * mN J n l t = upper J m n t * (2 * l + 1) := by
  simp only [cNW, cNE, mN, upper, den_sub, den_add, cancel_den l1, cancel_den l2]
  rw [mul_comm (2 : ℂ) t] at t0
  field_simp
  ring

lemma shift_south (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t0 : 2 * t + 1 ≠ 0) :
    (2 * (l + 1) + 1) * sSW J (l + 1) t + (2 * (l - 1) + 1) * sSE J (l - 1) t = -(2 * (t - J) / (2 * t + 1)) * (2 * l + 1) := by
  simp only [sSW, sSE, den_sub, den_add, cancel_den l1, cancel_den l2]
  rw [mul_comm (2 : ℂ) t] at t0
  field_simp
  ring

lemma shift_north (l1 : 2 * l - 1 ≠ 0) (l2 : 2 * l + 3 ≠ 0) (t0 : 2 * t + 1 ≠ 0) :
    (2 * (l + 1) + 1) * sNW J (l + 1) t + (2 * (l - 1) + 1) * sNE J (l - 1) t = -(2 * (t + 1 + J) / (2 * t + 1)) * (2 * l + 1) := by
  simp only [sNW, sNE, den_sub, den_add, cancel_den l1, cancel_den l2]
  rw [mul_comm (2 : ℂ) t] at t0
  field_simp
  ring

end Algebra

section Rows

variable {β J m n : ℂ} {k : ℤ}

lemma pow_next (hs : s * s = 1) (i k : ℤ) : s ^ (i + 1 + k) = s ^ (i + k) * s := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [show i + 1 + k = i + k + 1 by ring, zpow_add_one₀ h0]

lemma pow_prev (hs : s * s = 1) (i k : ℤ) : s ^ (i - 1 + k) = s ^ (i + k) * s := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [show i - 1 + k = i + k - 1 by ring, zpow_sub_one₀ h0, inv_eq_of_mul_eq_one_left hs]

/-- A row of weights read on the next or the previous row changes by the factor `s`. -/
lemma moment_shift_row (hs : s * s = 1) (g : Fun) (k : ℤ) :
    ∑ᶠ i : ℤ, s ^ (i + k) * (2 * i + 1) * g i (k - 1) = s * moment s g (k - 1) ∧
      ∑ᶠ i : ℤ, s ^ (i + k) * (2 * i + 1) * g i (k + 1) = s * moment s g (k + 1) := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have key : ∀ k' : ℤ, (∀ i : ℤ, s ^ (i + k) = s * s ^ (i + k')) →
      ∑ᶠ i : ℤ, s ^ (i + k) * (2 * i + 1) * g i k' = s * moment s g k' := fun k' h => by
    rw [moment, ← smul_eq_mul, smul_finsum]
    exact finsum_congr fun i => by rw [h i, smul_eq_mul]; ring
  refine ⟨key _ fun i => ?_, key _ fun i => ?_⟩
  · rw [← zpow_one_add₀ h0]
    congr 1
    ring
  · rw [show i + (k + 1) = i + k + 1 by ring, zpow_add_one₀ h0]
    linear_combination -(s ^ (i + k)) * hs

/-- **The three-term operator.** `∑_ℓ s^(ℓ+t) (2ℓ+1) ((C - s M) g)(ℓ, t)` contains only the moments at `t - 1`, `t`, `t + 1`. -/
theorem moment_three (hs : s * s = 1) (hg : RowFinite g) (t0 : 2 * (β + k) + 1 ≠ 0) :
    moment s (fun i k => opC β J m n g i k - s * opM β J m n g i k) k =
      lower J m n (β + k) * moment s g (k - 1) + middle J m n (β + k) * moment s g k + upper J m n (β + k) * moment s g (k + 1) := by
  have H := moment_nine hg (fun i => s ^ (i + k) * (2 * i + 1)) (fun i => c0 J m n i (β + k)) (fun i => -s * mW J m i (β + k))
    (fun i => -s * mE J m i (β + k)) (fun i => -s * mS J n i (β + k)) (fun i => -s * mN J n i (β + k)) (fun i => cSW J m n i (β + k))
    (fun i => cNE J m n i (β + k)) (fun i => cNW J m n i (β + k)) (fun i => cSE J m n i (β + k)) k
    (pS := s * lower J m n (β + k)) (p0 := middle J m n (β + k)) (pN := s * upper J m n (β + k)) (z := fun i => s ^ (i + k) * (2 * i + 1)) ?_ ?_ ?_
  · obtain ⟨e1, e2⟩ := moment_shift_row hs g k
    rw [e1, e2] at H
    rw [show moment s (fun i k => opC β J m n g i k - s * opM β J m n g i k) k = _ from (finsum_congr fun i => ?_).trans H]
    · rw [← moment]
      linear_combination (lower J m n (β + k) * moment s g (k - 1) + upper J m n (β + k) * moment s g (k + 1)) * hs
    · simp only [opC, opM]
      ring
  all_goals
    intro i
    simp only [pow_next hs, pow_prev hs, Int.cast_add, Int.cast_sub, Int.cast_one]
  · linear_combination s ^ (i + k) * s * row_south J m n (odd_ne_sub i) (odd_ne_add i) t0
  · linear_combination s ^ (i + k) * row_middle J m n (β + k) (odd_ne_sub i) (odd_ne_add i) -
      s ^ (i + k) * ((2 * (i + 1) + 1) * mW J m (i + 1) (β + k) + (2 * (i - 1) + 1) * mE J m (i - 1) (β + k)) * hs
  · linear_combination s ^ (i + k) * s * row_north J m n (odd_ne_sub i) (odd_ne_add i) t0

/-- The raising operator on the moments. -/
theorem moment_raise (hs : s * s = 1) (hg : RowFinite g) :
    moment s (raise β m n g) k = s * (moment s g k -
      ((β + k - n) * moment s g (k - 1) + (β + k + 1 + n) * moment s g (k + 1)) / (2 * (β + k) + 1)) := by
  have H := moment_nine hg (fun i => s ^ (i + k) * (2 * i + 1)) (fun _ => 0) (fun i => rW m i) (fun i => rE m i) (fun _ => rS n (β + k))
    (fun _ => rN n (β + k)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) k
    (pS := rS n (β + k)) (p0 := s) (pN := rN n (β + k)) (z := fun i => s ^ (i + k) * (2 * i + 1)) (fun i => by ring) (fun i => ?_) (fun i => by ring)
  · obtain ⟨e1, e2⟩ := moment_shift_row hs g k
    rw [e1, e2] at H
    rw [show moment s (raise β m n g) k = _ from (finsum_congr fun i => ?_).trans H]
    · rw [← moment, rS, rN]
      ring
    · simp only [raise]
      ring
  · have l1 := odd_ne_sub i
    have l2 := odd_ne_add i
    simp only [pow_next hs, pow_prev hs, rW, rE, Int.cast_add, Int.cast_sub, Int.cast_one, den_sub, den_add]
    linear_combination s ^ (i + k) * s * ((i + 1 - m) * mul_inv_cancel₀ l2 + (i - 1 + 1 + m) * mul_inv_cancel₀ l1)

/-- The shift on the moments. -/
theorem moment_shift (hs : s * s = 1) (hg : RowFinite g) (t0 : 2 * (β + k) + 1 ≠ 0) :
    moment s (shift β J g) k = 2 * moment s g k -
      2 * ((β + k - J) * moment s g (k - 1) + (β + k + 1 + J) * moment s g (k + 1)) / (2 * (β + k) + 1) := by
  have H := moment_nine hg (fun i => s ^ (i + k) * (2 * i + 1)) (fun _ => 2) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun i => sSW J i (β + k)) (fun i => sNE J i (β + k)) (fun i => sNW J i (β + k)) (fun i => sSE J i (β + k)) k
    (pS := -s * (2 * (β + k - J) / (2 * (β + k) + 1))) (p0 := 2) (pN := -s * (2 * (β + k + 1 + J) / (2 * (β + k) + 1)))
    (z := fun i => s ^ (i + k) * (2 * i + 1)) (fun i => ?_) (fun i => by ring) (fun i => ?_)
  · obtain ⟨e1, e2⟩ := moment_shift_row hs g k
    rw [e1, e2] at H
    rw [show moment s (shift β J g) k = _ from (finsum_congr fun i => ?_).trans H]
    · rw [← moment]
      linear_combination -(2 * ((β + k - J) * moment s g (k - 1) + (β + k + 1 + J) * moment s g (k + 1)) / (2 * (β + k) + 1)) * hs
    · simp only [shift]
      ring
  all_goals
    have l1 := odd_ne_sub i
    have l2 := odd_ne_add i
    simp only [pow_next hs, pow_prev hs, Int.cast_add, Int.cast_sub, Int.cast_one]
  · linear_combination s ^ (i + k) * s * shift_south J l1 l2 t0
  · linear_combination s ^ (i + k) * s * shift_north J l1 l2 t0

end Rows

end TwoReflections.Left
