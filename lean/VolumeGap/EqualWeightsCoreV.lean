/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the weights of the first chain, `n₂ ≤ n₁`.
-/
import VolumeGap.EqualWeightsCore

namespace VolumeGap

lemma endpoint_le {G a s m M : ℝ} (h0 : G ≤ a) (h1 : G ≤ a + M * s) (hm0 : 0 ≤ m) (hm : m ≤ M) :
    G ≤ a + m * s := by
  by_cases hs : 0 ≤ s
  · linarith [mul_nonneg hm0 hs]
  · linarith [mul_le_mul_of_nonpos_right hm (not_le.1 hs).le]

section Core

variable {r d c m κ t : ℝ}

lemma d_pos (hr : 36 ≤ r) (hd : d * r = 1) : 0 < d := by
  by_contra h
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (by linarith : 0 ≤ r)]

lemma d_le (hr : 36 ≤ r) (hd : d * r = 1) : d ≤ 1 / 36 := by
  have := d_pos hr hd
  nlinarith

lemma core_main (hr : 36 ≤ r) (hd : d * r = 1) (hc : 1 ≤ c) (hA : c + 1 ≤ r ^ 2) (hm0 : 0 ≤ m)
    (hm : m ≤ c - 1) (k1 : c * (c - m - 1) ≤ κ) :
    (r ^ 2 - c) * coreG r c ≤
      0.6 * ((r ^ 2 - c) * (r ^ 2 + c) * (c / 4 + d * m * c)) + 0.2 * (d * c ^ 2 * κ) := by
  have hd0 := d_pos hr hd
  have hA0 : 0 ≤ r ^ 2 - c := by linarith
  have h0 := core_main_zero hr hd hc hA
  have h1 := mul_le_mul_of_nonneg_left (core_main_one hr hd hc hA) hA0
  have h := endpoint_le (G := (r ^ 2 - c) * coreG r c)
    (a := 0.15 * ((r ^ 2 - c) * (r ^ 2 + c) * c) + 0.2 * (d * c ^ 3 * (c - 1)))
    (s := 0.6 * ((r ^ 2 - c) * (r ^ 2 + c) * (d * c)) - 0.2 * (d * c ^ 3)) h0
    (h1.trans (le_of_eq (by ring))) hm0 hm
  have h2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ d * c ^ 2)
  nlinarith

lemma core_t (hr : 36 ≤ r) (hd : d * r = 1) (hc : 1 ≤ c) (hA : c + 1 ≤ r ^ 2) (hm0 : 0 ≤ m)
    (hm : m ≤ c - 1) (k1 : c * (c - m - 1) ≤ κ) (ht0 : 0 ≤ t) (ht : t ≤ 2 * r ^ 2 * (r ^ 2 - c)) :
    4 * t * c * d ^ 2 * (1 / 4 + d * c) ≤
      0.2 * ((r ^ 2 - c) * (r ^ 2 + c) * (c / 4 + d * m * c)) + 0.7 * ((1 / 4 + d * c) * t * κ) := by
  have hd0 := d_pos hr hd
  have hd1 := d_le hr hd
  have hA0 : 0 ≤ r ^ 2 - c := by linarith
  have hc0 : 0 < c := by linarith
  set f := 1 / 4 + d * c with hf
  have hf0 : 0 < f := by positivity
  have hn : (1296 : ℝ) ≤ r ^ 2 := by nlinarith
  have e2 : r ^ 2 * d ^ 2 = 1 := by linear_combination (d * r + 1) * hd
  have e1 : r ^ 2 * d = r := by linear_combination r * hd
  have b1 : 4 * t * c * d ^ 2 * f ≤ 8 * ((r ^ 2 - c) * c * f) := by
    have := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 4 * c * d ^ 2 * f)
    have e : 2 * r ^ 2 * (r ^ 2 - c) * (4 * c * d ^ 2 * f) = 8 * ((r ^ 2 - c) * c * f) := by
      linear_combination (8 * (r ^ 2 - c) * c * f) * e2
    linarith
  have hAc : 0 ≤ (r ^ 2 - c) * c := by positivity
  have h0 : 4 * t * c * d ^ 2 * f ≤ 0.05 * ((r ^ 2 - c) * (r ^ 2 + c) * c) + 0.7 * (f * t * (c * (c - 1))) := by
    by_cases h2 : c ≤ 2
    · have : 8 * f ≤ 0.05 * (r ^ 2 + c) := by rw [hf]; nlinarith
      have k := mul_le_mul_of_nonneg_left this hAc
      have : 0 ≤ f * t * (c * (c - 1)) := by
        have : 0 ≤ c - 1 := by linarith
        positivity
      nlinarith
    · have h3 : d ^ 2 ≤ 1 / 1296 := by nlinarith
      have h4 : 4 * d ^ 2 ≤ 0.7 * (c - 1) := by linarith [not_le.1 h2]
      have k := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ f * t * c)
      have : 0 ≤ (r ^ 2 - c) * (r ^ 2 + c) * c := by positivity
      nlinarith
  have h1 : 4 * t * c * d ^ 2 * f ≤ 0.05 * ((r ^ 2 - c) * (r ^ 2 + c) * c) +
      0.2 * ((r ^ 2 - c) * (r ^ 2 + c) * (d * (c - 1) * c)) := by
    have k0 : 8 * f ≤ 0.05 * (r ^ 2 + c) + 0.2 * ((r ^ 2 + c) * (d * (c - 1))) := by
      have : r * (c - 1) ≤ (r ^ 2 + c) * (d * (c - 1)) := by
        have h5 : 0 ≤ c * (d * (c - 1)) := by
          have : 0 ≤ c - 1 := by linarith
          positivity
        have : (r ^ 2 + c) * (d * (c - 1)) = r * (c - 1) + c * (d * (c - 1)) := by
          linear_combination (c - 1) * e1
        linarith
      have h6 : 36 * (c - 1) ≤ r * (c - 1) := mul_le_mul_of_nonneg_right hr (by linarith)
      have h7 : d * c ≤ 1 / 36 * c := mul_le_mul_of_nonneg_right hd1 hc0.le
      rw [hf]; nlinarith
    have k := mul_le_mul_of_nonneg_left k0 hAc
    nlinarith
  have h := endpoint_le (s := 0.2 * ((r ^ 2 - c) * (r ^ 2 + c) * (d * c)) - 0.7 * (f * t * c)) h0
    (h1.trans (le_of_eq (by ring))) hm0 hm
  have h2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ f * t)
  nlinarith

lemma core_c (hr : 36 ≤ r) (hd : d * r = 1) (hc : 1 ≤ c) (hA : c + 1 ≤ r ^ 2) (hm0 : 0 ≤ m)
    (hm : m ≤ c - 1) (k1 : c * (c - m - 1) ≤ κ) :
    10 * c ^ 2 * d ^ 2 * (1 / 4 + d * c) ≤
      0.1 * ((r ^ 2 - c) * (r ^ 2 + c) * (c / 4 + d * m * c)) + 0.2 * (d * c ^ 2 * κ) := by
  have hd0 := d_pos hr hd
  have hd1 := d_le hr hd
  have hA1 : 1 ≤ r ^ 2 - c := by linarith
  have hc0 : 0 < c := by linarith
  have hn : (1296 : ℝ) ≤ r ^ 2 := by nlinarith
  have e2 : r ^ 2 * d ^ 2 = 1 := by linear_combination (d * r + 1) * hd
  have e1 : r ^ 2 * d = r := by linear_combination r * hd
  have hd2 : d ^ 2 ≤ 1 / 1296 := by nlinarith
  -- `c d² ≤ 1`
  have hcd : c * d ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (by linarith : c ≤ r ^ 2) (sq_nonneg d)
    linarith
  have a1 : 1296 * c ≤ (r ^ 2 - c) * (r ^ 2 + c) * c := by
    have : 1296 ≤ (r ^ 2 - c) * (r ^ 2 + c) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hc0.le
  have q1 : 10 * c ^ 2 * d ^ 2 * (1 / 4) ≤ 2.5 * c := by
    have := mul_le_mul_of_nonneg_left hcd hc0.le
    nlinarith
  have h0 : 10 * c ^ 2 * d ^ 2 * (1 / 4 + d * c) ≤
      0.025 * ((r ^ 2 - c) * (r ^ 2 + c) * c) + 0.2 * (d * c ^ 3 * (c - 1)) := by
    have hp : 0 ≤ d * c ^ 3 := by positivity
    have q2 : 10 * d ^ 2 * (d * c ^ 3) ≤ 10 / 1296 * (d * c ^ 3) := by nlinarith
    by_cases h2 : c ≤ 2
    · have : d * c ^ 3 ≤ c := by
        have h3 : c ^ 2 ≤ 4 := by nlinarith
        have h4 : d * c ^ 2 ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_right h4 hc0.le
        nlinarith
      have : 0 ≤ d * c ^ 3 * (c - 1) := mul_nonneg hp (by linarith)
      nlinarith
    · have := mul_le_mul_of_nonneg_left (by linarith [not_le.1 h2] : 1 ≤ c - 1) hp
      nlinarith
  have h1 : 10 * c ^ 2 * d ^ 2 * (1 / 4 + d * c) ≤
      0.025 * ((r ^ 2 - c) * (r ^ 2 + c) * c) + 0.1 * ((r ^ 2 - c) * (r ^ 2 + c) * (d * (c - 1) * c)) := by
    have q2 : 10 * c ^ 2 * d ^ 2 * (d * c) ≤ 10 / 36 * c ^ 2 := by
      have := mul_le_mul_of_nonneg_left hcd (by positivity : 0 ≤ d * c ^ 2)
      nlinarith [mul_le_mul_of_nonneg_right hd1 (sq_nonneg c)]
    have h3 : 0 ≤ (c - 1) * c := mul_nonneg (by linarith) hc0.le
    have q3 : 36 * ((c - 1) * c) ≤ (r ^ 2 - c) * (r ^ 2 + c) * (d * (c - 1) * c) := by
      have h4 : 36 ≤ (r ^ 2 - c) * ((r ^ 2 + c) * d) := by
        have : r ≤ (r ^ 2 + c) * d := by nlinarith [mul_pos hc0 hd0]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h4 h3]
    nlinarith
  have h := endpoint_le (s := 0.1 * ((r ^ 2 - c) * (r ^ 2 + c) * (d * c)) - 0.2 * (d * c ^ 3)) h0
    (h1.trans (le_of_eq (by ring))) hm0 hm
  have h2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ d * c ^ 2)
  nlinarith

lemma core_inv (hr : 36 ≤ r) (hd : d * r = 1) (hc : 1 ≤ c) (hm0 : 0 ≤ m) (hκ : 0 ≤ κ)
    (k2 : κ ≤ 5 / 4 * c ^ 2) (hA : c + 1 ≤ r ^ 2) :
    max (9 / c - d) 0 * ((r ^ 2 + c) * κ + r ^ 2 * (1 / 4 + d * c)) ≤
      0.1 * ((r ^ 2 - c) * (r ^ 2 + c) * (c / 4 + d * m * c)) := by
  have hd0 := d_pos hr hd
  have hd1 := d_le hr hd
  have hc0 : 0 < c := by linarith
  have hA0 : 0 ≤ r ^ 2 - c := by linarith
  by_cases h : 9 / c - d ≤ 0
  · rw [max_eq_right h, zero_mul]; positivity
  push Not at h
  rw [max_eq_left h.le]
  have hcr : c ≤ 9 * r := by
    have : d * c < 9 := by
      have := mul_pos h hc0
      rw [sub_mul, div_mul_cancel₀ _ hc0.ne'] at this
      linarith
    nlinarith
  have hA1 : 972 ≤ r ^ 2 - c := by nlinarith
  have hY : 0 ≤ (r ^ 2 + c) * κ + r ^ 2 * (1 / 4 + d * c) := by positivity
  have h1 : (9 / c - d) * ((r ^ 2 + c) * κ + r ^ 2 * (1 / 4 + d * c)) ≤
      9 / c * ((r ^ 2 + c) * κ + r ^ 2 * (1 / 4 + d * c)) :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have h2 : 9 / c * ((r ^ 2 + c) * κ + r ^ 2 * (1 / 4 + d * c)) ≤ 11.25 * (c * (r ^ 2 + c)) + 2.5 * r ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
    have h3 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ r ^ 2 + c)
    have h4 : r ^ 2 ≤ r ^ 2 * c := le_mul_of_one_le_right (by positivity) hc
    have h5 : r ^ 2 * (d * c) ≤ r ^ 2 * (1 / 36 * c) := by gcongr
    nlinarith
  have h6 : 972 * ((r ^ 2 + c) * (c / 4)) ≤ (r ^ 2 - c) * (r ^ 2 + c) * (c / 4 + d * m * c) := by
    have hq : 0 ≤ d * m * c := by positivity
    have : (r ^ 2 + c) * (c / 4) ≤ (r ^ 2 + c) * (c / 4 + d * m * c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h7 := mul_le_mul hA1 this (by positivity) hA0
    linarith
  have h4 : r ^ 2 ≤ r ^ 2 * c := le_mul_of_one_le_right (by positivity) hc
  nlinarith

/-- The reduced inequality of the first chain. -/
theorem core_ineq (hr : 36 ≤ r) (hd : d * r = 1) (hc : 1 ≤ c) (hA : c + 1 ≤ r ^ 2) (hm0 : 0 ≤ m)
    (hm : m ≤ c - 1) (hκ : 0 ≤ κ) (k1 : c * (c - m - 1) ≤ κ) (k2 : κ ≤ 5 / 4 * c ^ 2) (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * r ^ 2 * (r ^ 2 - c)) :
    (r ^ 2 - c) * coreG r c + (4 * t * c * d ^ 4 + 10 * c ^ 2 * d ^ 4 + max (9 / c - d) 0) *
        ((r ^ 2 + c) * κ + r ^ 2 * (1 / 4 + d * c)) ≤
      (r ^ 2 - c) * (r ^ 2 + c) * (c / 4 + d * m * c) + (1 / 4 + d * c) * (t + c) * κ := by
  have hd0 := d_pos hr hd
  have hd1 := d_le hr hd
  have hc0 : 0 < c := by linarith
  have e2 : r ^ 2 * d ^ 2 = 1 := by linear_combination (d * r + 1) * hd
  have i1 := core_main hr hd hc hA hm0 hm k1
  have i2 := core_t hr hd hc hA hm0 hm k1 ht0 ht
  have i3 := core_c hr hd hc hA hm0 hm k1
  have i4 := core_inv hr hd hc hm0 hκ k2 hA
  -- the parts with `κ`
  have a1 : d ^ 4 * (r ^ 2 + c) ≤ 2 * d ^ 2 := by
    have : d ^ 4 * (r ^ 2 + c) ≤ d ^ 4 * (2 * r ^ 2) := by gcongr; linarith
    have e : d ^ 4 * (2 * r ^ 2) = 2 * d ^ 2 := by linear_combination (2 * d ^ 2) * e2
    linarith
  have a2 : d ^ 4 * (r ^ 2 + c) ≤ 1 / 18 * d := by nlinarith
  have e4 : d ^ 4 * r ^ 2 = d ^ 2 := by linear_combination d ^ 2 * e2
  have a3 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ (4 * t * c + 10 * c ^ 2) * κ)
  have a4 : (4 * t * c * d ^ 4 + 10 * c ^ 2 * d ^ 4) * ((r ^ 2 + c) * κ + r ^ 2 * (1 / 4 + d * c)) =
      d ^ 4 * (r ^ 2 + c) * ((4 * t * c + 10 * c ^ 2) * κ) + 4 * t * c * d ^ 2 * (1 / 4 + d * c) +
        10 * c ^ 2 * d ^ 2 * (1 / 4 + d * c) := by
    linear_combination ((4 * t * c + 10 * c ^ 2) * (1 / 4 + d * c)) * e4
  have p1 : 0 ≤ t * κ := by positivity
  have p2 : 0 ≤ d * c * (t * κ) := by positivity
  have p3 : 0 ≤ d * c ^ 2 * κ := by positivity
  have p4 : 0 ≤ c * κ := by positivity
  rw [add_mul (4 * t * c * d ^ 4 + 10 * c ^ 2 * d ^ 4), a4]
  nlinarith

end Core

end VolumeGap
