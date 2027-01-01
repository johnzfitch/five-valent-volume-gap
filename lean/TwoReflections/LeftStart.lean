/-
"Two Reflections at Fixed Common Spin", the left problem: what the shift `(m, n) → (m + 1, n + 1)` does to the first moment.

The three numbers of the three-term equation are `J`, `J + m`, `n`; the first row is `T = max |n| |J + m|`. The shift raises two of them by one.
There are three cases: the larger one is positive (`start_up`, the first row moves up), it is negative and stays the larger one in absolute value
(`start_down`, the first row moves down), or it passes the role on to the other one (`start_stay`).
In all cases the new first moment is the old one times a polynomial in `y²`, `y = r - s x`.
-/
import TwoReflections.LeftMoment

namespace TwoReflections.Left

variable {J m n y s S0 S1 S2 : ℂ}

/-- The algebra of `start_up`, for the three numbers `J`, `T`, `L`. -/
lemma up_algebra {J T L y S0 S1 S2 : ℂ} (h1 : 2 * T + 1 ≠ 0) (h3 : 2 * T + 3 ≠ 0) (hT : T + 1 ≠ 0) (hJ : T + 1 + J ≠ 0) (hL : T + 1 + L ≠ 0)
    (hL2 : T + 2 + L ≠ 0)
    (e0 : (J ^ 2 + T ^ 2 + L ^ 2 - 2 * T * (T + 1) - 1) * S0 + 2 * ((T + 1 + J) * (T + 1 + T) * (T + 1 + L)) / (2 * T + 1) * S1 = y ^ 2 * S0)
    (e1 : 2 * ((T + 1 - J) * (T + 1 - T) * (T + 1 - L)) / (2 * T + 3) * S0 + (J ^ 2 + T ^ 2 + L ^ 2 - 2 * (T + 1) * (T + 2) - 1) * S1 +
      2 * ((T + 2 + J) * (T + 2 + T) * (T + 2 + L)) / (2 * T + 3) * S2 = y ^ 2 * S1) :
    2 * S1 - 2 * ((T + 1 - J) * S0 + (T + 2 + J) * S2) / (2 * T + 3) =
      -((y ^ 2 - (T + L + 1 - J) ^ 2) * (y ^ 2 - (T + L + 1 + J) ^ 2)) / (4 * (T + 1) * (T + 1 + J) * (T + 1 + L) * (T + 2 + L)) * S0 := by
  have e0' : 2 * ((T + 1 + J) * (T + 1 + L)) * S1 = (y ^ 2 - (J ^ 2 + T ^ 2 + L ^ 2 - 2 * T * (T + 1) - 1)) * S0 := by
    have : 2 * ((T + 1 + J) * (T + 1 + T) * (T + 1 + L)) / (2 * T + 1) = 2 * ((T + 1 + J) * (T + 1 + L)) := by
      rw [div_eq_iff h1]; ring
    rw [this] at e0
    linear_combination e0
  have e1' : 4 * ((T + 2 + J) * (T + 1) * (T + 2 + L)) * S2 = (2 * T + 3) * (y ^ 2 - (J ^ 2 + T ^ 2 + L ^ 2 - 2 * (T + 1) * (T + 2) - 1)) * S1 -
      2 * ((T + 1 - J) * (T + 1 - L)) * S0 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at e1
    have e2 : 2 * ((T + 1 - J) * (T + 1 - T) * (T + 1 - L)) * S0 + (2 * T + 3) * (J ^ 2 + T ^ 2 + L ^ 2 - 2 * (T + 1) * (T + 2) - 1) * S1 +
        2 * ((T + 2 + J) * (T + 2 + T) * (T + 2 + L)) * S2 = (2 * T + 3) * (y ^ 2 * S1) := by
      rw [← e1]
      field_simp
    linear_combination e2
  have k1 : S1 = (y ^ 2 - (J ^ 2 + T ^ 2 + L ^ 2 - 2 * T * (T + 1) - 1)) * S0 / (2 * ((T + 1 + J) * (T + 1 + L))) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero hJ hL))]
    linear_combination e0'
  have k2 : (T + 2 + J) * S2 = ((2 * T + 3) * (y ^ 2 - (J ^ 2 + T ^ 2 + L ^ 2 - 2 * (T + 1) * (T + 2) - 1)) * S1 -
      2 * ((T + 1 - J) * (T + 1 - L)) * S0) / (4 * ((T + 1) * (T + 2 + L))) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero hT hL2))]
    linear_combination e1'
  rw [k2, k1]
  field_simp
  ring

/-- The algebra of `start_stay`, for the three numbers `J`, `-T`, `T - 1`. -/
lemma stay_algebra {J T y S0 S1 : ℂ} (_h1 : 2 * T + 1 ≠ 0) (hT : T ≠ 0)
    (e0 : (J ^ 2 + T ^ 2 + (T - 1) ^ 2 - 2 * T * (T + 1) - 1) * S0 + 2 * ((T + 1 + J) * (T + 1 - T) * (T + 1 + (T - 1))) / (2 * T + 1) * S1 =
      y ^ 2 * S0) :
    2 * S0 - 2 * ((T + 1 + J) * S1) / (2 * T + 1) = -(y ^ 2 - J ^ 2) / (2 * T) * S0 := by
  field_simp at e0 ⊢
  linear_combination -e0

variable {β r x : ℂ} {g : Fun} {k : ℤ}

/-- **The first moment, first row moving up.** `T` and `L` are the numbers `n` and `J + m` in one of the two orders, and the moment of the row below
`T` vanishes. The new first row is `T + 1`. -/
theorem start_up (hs : s * s = 1) (hg : RowFinite g) {T L : ℂ} (hTk : β + k = T) (hTL : (T = n ∧ L = J + m) ∨ (T = J + m ∧ L = n))
    (h1 : 2 * T + 1 ≠ 0) (h3 : 2 * T + 3 ≠ 0) (hT : T + 1 ≠ 0) (hJ : T + 1 + J ≠ 0) (hL : T + 1 + L ≠ 0) (hL2 : T + 2 + L ≠ 0)
    (e0 : middle J m n T * moment s g k + upper J m n T * moment s g (k + 1) = y ^ 2 * moment s g k)
    (e1 : lower J m n (T + 1) * moment s g k + middle J m n (T + 1) * moment s g (k + 1) + upper J m n (T + 1) * moment s g (k + 1 + 1) =
      y ^ 2 * moment s g (k + 1)) :
    moment s (shift β J g) (k + 1) =
      -((y ^ 2 - (T + L + 1 - J) ^ 2) * (y ^ 2 - (T + L + 1 + J) ^ 2)) / (4 * (T + 1) * (T + 1 + J) * (T + 1 + L) * (T + 2 + L)) * moment s g k := by
  have hc : β + ((k + 1 : ℤ) : ℂ) = T + 1 := by push_cast; linear_combination hTk
  have e3 : 2 * (T + 1) + 1 = 2 * T + 3 := by ring
  rw [moment_shift hs hg (by rw [hc, e3]; exact h3), hc, e3, add_sub_cancel_right,
    ← up_algebra (S1 := moment s g (k + 1)) (S2 := moment s g (k + 1 + 1)) h1 h3 hT hJ hL hL2 ?_ ?_]
  · ring
  · rw [← e0, middle, upper]
    rcases hTL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  · rw [← e1, middle, upper, lower, e3]
    rcases hTL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

/-- **The first moment, first row unchanged.** The two numbers are `-T` and `T - 1`, and become `-T + 1` and `T`. -/
theorem start_stay (hs : s * s = 1) (hg : RowFinite g) {T : ℂ} (hTk : β + k = T) (hTL : (n = -T ∧ J + m = T - 1) ∨ (n = T - 1 ∧ J + m = -T))
    (h1 : 2 * T + 1 ≠ 0) (hT : T ≠ 0) (hz : moment s g (k - 1) = 0)
    (e0 : middle J m n T * moment s g k + upper J m n T * moment s g (k + 1) = y ^ 2 * moment s g k) :
    moment s (shift β J g) k = -(y ^ 2 - J ^ 2) / (2 * T) * moment s g k := by
  rw [moment_shift hs hg (by rw [hTk]; exact h1), hTk, hz, ← stay_algebra (S1 := moment s g (k + 1)) h1 hT ?_]
  · ring
  · rw [← e0, middle, upper]
    rcases hTL with ⟨h2, h4⟩ | ⟨h2, h4⟩ <;> rw [h2, h4] <;> ring

/-- **The first moment, first row moving down.** All rows below `T` have the moment zero; the new first row is `T - 1`. -/
theorem start_down (hs : s * s = 1) (hg : RowFinite g) {T : ℂ} (hTk : β + k = T) (h1 : 2 * T - 1 ≠ 0) (hz : moment s g (k - 1) = 0)
    (hz' : moment s g (k - 1 - 1) = 0) : moment s (shift β J g) (k - 1) = -(2 * (T + J)) / (2 * T - 1) * moment s g k := by
  have hc : β + ((k - 1 : ℤ) : ℂ) = T - 1 := by push_cast; linear_combination hTk
  have e3 : 2 * (T - 1) + 1 = 2 * T - 1 := by ring
  rw [moment_shift hs hg (by rw [hc, e3]; exact h1), hc, e3, hz, hz', sub_add_cancel]
  ring

end TwoReflections.Left
