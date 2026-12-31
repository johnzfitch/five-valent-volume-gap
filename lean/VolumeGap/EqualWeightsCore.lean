/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the inequality of the weights for the first chain.
Real variables only: `n = r²`, `d = 1/r`, a column `c`, `A = n - c`, and the reduced links `π`, `κ`.
-/
import Mathlib

namespace VolumeGap

/-- The quadratic part of `n f (f + d)`, `f = 1/4 + d c`. -/
noncomputable def coreG (r c : ℝ) : ℝ := r ^ 2 / 16 + r * c / 2 + r / 4 + c ^ 2 + c

section Core

variable {r d c m : ℝ}

lemma core_main_zero (hr : 36 ≤ r) (hd : d * r = 1) (hc : 1 ≤ c) (hA : c + 1 ≤ r ^ 2) :
    (r ^ 2 - c) * coreG r c ≤ 0.15 * ((r ^ 2 - c) * (r ^ 2 + c) * c) + 0.2 * (d * c ^ 3 * (c - 1)) := by
  have hr0 : 0 < r := by linarith
  have hd0 : 0 < d := by
    by_contra h
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) hr0.le]
  have hA0 : 0 < r ^ 2 - c := by linarith
  unfold coreG
  by_cases h : c ≤ r ^ 2 / 13
  · have h1 : r ^ 2 / 16 + r * c / 2 + r / 4 + c ^ 2 + c ≤ 0.15 * ((r ^ 2 + c) * c) := by
      have e1 : r ^ 2 / 16 ≤ r ^ 2 / 16 * c := le_mul_of_one_le_right (by positivity) hc
      have e2 : r / 4 ≤ r / 4 * c := le_mul_of_one_le_right (by positivity) hc
      have e3 : 0 ≤ c * (0.15 * r ^ 2 - r ^ 2 / 16 - 0.75 * r - 1 - 0.85 * c) :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hA0.le
    have h3 : 0 ≤ d * c ^ 3 * (c - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  · push Not at h
    -- `c = x n`; the cubic term is above its tangent at `x = 1/5`
    set n := r ^ 2 with hn
    have hn1 : 1296 ≤ n := by nlinarith
    have hc0 : 0 < c := by linarith
    have hc99 : 99 ≤ c := by linarith
    have t1 : 0 ≤ (c - n / 5) ^ 2 * (c + 2 * n / 5) := by positivity
    have t2 : c ^ 3 ≥ 3 * n ^ 2 / 25 * c - 2 * n ^ 3 / 125 := by nlinarith
    -- `d c⁴ ≥ 36 A c⁴ / n²` since `d = r / n` and `A ≤ n`
    have hdn : d * n = r := by rw [hn]; linear_combination r * hd
    have t3 : 36 * (c ^ 3 * c) * (n - c) ≤ d * n ^ 2 * (c ^ 3 * c) := by
      have e : d * n ^ 2 = r * n := by rw [sq, ← mul_assoc, hdn]
      rw [e]
      have : 36 * (n - c) ≤ r * n := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ c ^ 3 * c)]
    have t4 : (0.98 : ℝ) * c ≤ c - 1 := by linarith
    have t5 : 0.98 * (36 * (c ^ 3 * c) * (n - c)) ≤ n ^ 2 * (d * c ^ 3 * (c - 1)) := by
      have := mul_le_mul_of_nonneg_left t4 (by positivity : 0 ≤ d * n ^ 2 * c ^ 3)
      nlinarith
    have hrn : r ≤ n / 36 := by rw [hn]; nlinarith
    have t6 : (n / 16 + r * c / 2 + r / 4 + c ^ 2 + c) * n ^ 2 ≤
        0.15 * ((n + c) * c) * n ^ 2 + 0.2 * (0.98 * (36 * (c ^ 3 * c))) := by
      have u1 : r * c / 2 + r / 4 ≤ n / 72 * c + n / 144 := by nlinarith
      have u2 : 0.2 * (0.98 * 36) * (c * (3 * n ^ 2 / 25 * c - 2 * n ^ 3 / 125)) ≤
          0.2 * (0.98 * (36 * (c ^ 3 * c))) := by nlinarith
      have u3 : (n / 16 + (n / 72 * c + n / 144) + c ^ 2 + c) * n ^ 2 ≤
          0.15 * ((n + c) * c) * n ^ 2 + 0.2 * (0.98 * 36) * (c * (3 * n ^ 2 / 25 * c - 2 * n ^ 3 / 125)) := by
        have : 0 ≤ n ^ 2 * (0.15 * ((n + c) * c) + 0.2 * (0.98 * 36) * (c * (3 / 25 * c - 2 * n / 125)) -
            (n / 16 + (n / 72 * c + n / 144) + c ^ 2 + c)) := by
          refine mul_nonneg (by positivity) ?_
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c - 99) (by linarith : (0 : ℝ) ≤ n - 1296)]
        nlinarith
      have u4 := mul_le_mul_of_nonneg_right u1 (by positivity : 0 ≤ n ^ 2)
      nlinarith
    have t7 := mul_le_mul_of_nonneg_right t6 hA0.le
    have hn2 : 0 < n ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hn2
    nlinarith

lemma core_main_one (hr : 36 ≤ r) (hd : d * r = 1) (hc : 1 ≤ c) (hA : c + 1 ≤ r ^ 2) :
    coreG r c ≤ 0.6 * ((r ^ 2 + c) * (c / 4 + d * (c - 1) * c)) := by
  have hr0 : 0 < r := by linarith
  have e : r ^ 2 * d = r := by linear_combination r * hd
  have hd0 : 0 < d := by
    by_contra h
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) hr0.le]
  have h1 : 0 ≤ (c - 1) * c := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ d * c * ((c - 1) * c) := by positivity
  have h3 : (r ^ 2 + c) * (c / 4 + d * (c - 1) * c) =
      (r ^ 2 + c) * c / 4 + r * ((c - 1) * c) + d * c * ((c - 1) * c) := by
    linear_combination ((c - 1) * c) * e
  rw [h3]; unfold coreG
  have h4 : r ^ 2 / 16 ≤ r ^ 2 / 16 * c := le_mul_of_one_le_right (by positivity) hc
  have h5 := mul_le_mul_of_nonneg_right hr h1
  have h6 : 36 * (r * c) ≤ r ^ 2 * c := by nlinarith [mul_nonneg (sub_nonneg.2 hr) (by positivity : 0 ≤ r * c)]
  have h7 : 36 * r ≤ r ^ 2 := by nlinarith
  nlinarith

end Core

end VolumeGap
