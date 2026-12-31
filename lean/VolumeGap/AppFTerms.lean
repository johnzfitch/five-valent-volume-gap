/-
"The Volume Gap at Five-Valent Vertices", Appendix F (`appE_jtwo.tex`): the ratio conditions and the count-form sums
of the chains `W₋`, `M₊` (Lemma F.5), in the integers `n`, `m` of the two pairs.
-/
import VolumeGap.AppFSums

namespace VolumeGap

open Finset

/-! ### Signs of the squared links -/

lemma chainP_pos {n m L : ℝ} (hm : 0 ≤ m) (h1 : m < L) (h2 : L < n) : 0 < chainP n m L :=
  mul_pos (by nlinarith) (by nlinarith)

lemma wallP_pos {n m k : ℝ} (hm : 0 ≤ m) (h1 : m < k + 1) (h2 : k + 1 < n) (_hk : 0 ≤ k) : 0 < wallP n m k := by
  have h3 : 0 < k + 3 := by linarith
  exact div_pos (mul_pos (chainP_pos hm h1 h2) h3) (by linarith)

lemma wallQ_pos {n m k : ℝ} (hm : 0 ≤ m) (h1 : m < k + 2) (h2 : k + 2 < n) (hk : 0 < k) : 0 < wallQ n m k :=
  div_pos (mul_pos (chainP_pos hm h1 h2) hk) (by linarith)

lemma midB_pos {n m k : ℝ} (hm : 0 ≤ m) (h1 : m < k + 1) (h2 : k + 1 < n) (hk : 1 ≤ k) : 0 < midB n m k :=
  div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (chainP_pos hm h1 h2)) (by linarith)) (by linarith))
    (mul_pos (by linarith) (by linarith))

lemma midA_pos {n m k : ℝ} (hm : 0 ≤ m) (h1 : m < k) (h2 : k < n) (hk : 1 < k) : 0 < midA n m k :=
  div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (chainP_pos hm h1 h2)) (by linarith)) (by linarith))
    (mul_pos (by linarith) (by linarith))

/-! ### Ratio conditions -/

lemma prod_cancel {a b c d s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a * s ≤ b * t)
    (h2 : c * t ≤ d * s) : a * c ≤ b * d := by
  have h3 := mul_le_mul h1 h2 (mul_nonneg hc ht.le) (mul_nonneg hb ht.le)
  exact le_of_mul_le_mul_right (by nlinarith [h3] : a * c * (s * t) ≤ b * d * (s * t)) (mul_pos hs ht)

/-- Type RC and case C3: the same-row ratio `q² / p²` of `W₋` is at most `1`. -/
lemma ratio_RC {n₁ m₁ n₂ m₂ k : ℝ} (hm : 0 ≤ m₁) (hm2 : 0 ≤ m₂) (hn : n₂ ≤ n₁ + 1) (h0 : m₁ = 0 ∨ m₁ + 2 ≤ m₂)
    (h1 : m₁ + 1 ≤ k) (h2 : m₂ ≤ k + 1) (h3 : k + 3 ≤ n₂) : wallQ n₂ m₂ k ≤ wallP n₁ m₁ k := by
  have hk : 1 ≤ k := by linarith
  have a1 : (n₂ ^ 2 - (k + 2) ^ 2) * (2 * k + 3) ≤ (n₁ ^ 2 - (k + 1) ^ 2) * (2 * k + 5) := by
    have : n₂ ^ 2 ≤ (n₁ + 1) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ n₁ - k - 2 by linarith) (show 0 ≤ n₁ - k - 1 by linarith)]
  have a2 : (((k + 2) ^ 2 - m₂ ^ 2) * k) * (2 * k + 5) ≤ (((k + 1) ^ 2 - m₁ ^ 2) * (k + 3)) * (2 * k + 3) := by
    rcases h0 with h0 | h0
    · have h := poly_s1z (u := k) (by linarith)
      rw [h0]
      have : 0 ≤ m₂ ^ 2 * (k * (2 * k + 5)) := by positivity
      nlinarith
    · have h := poly_s1 hm (show 0 ≤ k - m₁ - 1 by linarith)
      rw [show m₁ + 1 + (k - m₁ - 1) = k by ring] at h
      have h5 : (m₁ + 2) ^ 2 ≤ m₂ ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h5 (show 0 ≤ k * (2 * k + 5) by positivity)
      nlinarith
  have a3 := prod_cancel (by linarith) (by linarith) (show 0 ≤ n₁ ^ 2 - (k + 1) ^ 2 by nlinarith)
    (mul_nonneg (show 0 ≤ (k + 2) ^ 2 - m₂ ^ 2 by nlinarith) (by linarith)) a1 a2
  unfold wallQ wallP chainP
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith

/-- Type CR: the same-column ratio `p_k² / q_{k+1}²` of `W₋` is at most `1`. -/
lemma ratio_CR {n₁ m₁ n₂ m₂ k : ℝ} (hm : 1 ≤ m₁) (hm2 : 0 ≤ m₂) (hn : n₁ + 2 ≤ n₂) (h0 : m₂ ≤ m₁ + 1)
    (h1 : m₁ ≤ k) (h3 : k + 2 ≤ n₁) : wallP n₁ m₁ k ≤ wallQ n₂ m₂ (k + 1) := by
  have hk : 1 ≤ k := by linarith
  have a1 : (n₁ ^ 2 - (k + 1) ^ 2) * 1 ≤ (n₂ ^ 2 - (k + 1 + 2) ^ 2) * 1 := by nlinarith
  have a2 : ((k + 1) ^ 2 - m₁ ^ 2) * ((k + 3) * (2 * k + 5)) * 1 ≤
      ((k + 1 + 2) ^ 2 - m₂ ^ 2) * ((k + 1) * (2 * k + 3)) * 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, m₁ = m + 1 := ⟨m₁ - 1, by ring⟩
    have h := poly_s2 (show 0 ≤ m by linarith) (show 0 ≤ k - m - 1 by linarith)
    rw [show m + 1 + (k - m - 1) = k by ring] at h
    have h5 : m₂ ^ 2 ≤ (m + 1 + 1) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h5 (show 0 ≤ (k + 1) * (2 * k + 3) by positivity)
    nlinarith
  have a3 := prod_cancel one_pos one_pos (show 0 ≤ n₂ ^ 2 - (k + 1 + 2) ^ 2 by nlinarith)
    (mul_nonneg (show 0 ≤ (k + 1) ^ 2 - m₁ ^ 2 by nlinarith) (by positivity)) a1 a2
  unfold wallQ wallP chainP
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Type RR: the same-row ratio `p² / q²` of `W₋` does not increase. -/
lemma ratio_RR {n₁ m₁ n₂ m₂ k : ℝ} (hm : 0 ≤ m₁) (hn : n₁ + 2 ≤ n₂)
    (h0 : (m₁ = 0 ∧ (m₂ = 0 ∨ m₂ = 1)) ∨ m₁ + 2 ≤ m₂)
    (h1 : m₁ + 1 ≤ k) (h2 : m₂ ≤ k + 1) (h3 : k + 3 ≤ n₁) :
    wallP n₁ m₁ (k + 1) * wallQ n₂ m₂ k ≤ wallP n₁ m₁ k * wallQ n₂ m₂ (k + 1) := by
  have hk : 1 ≤ k := by linarith
  have a1 := poly_s3n (show 0 ≤ n₂ - n₁ - 2 by linarith) (show 0 ≤ n₁ - k - 3 by linarith)
    (show 0 ≤ k - 1 by linarith)
  rw [show 3 + (k - 1) + 1 + (n₁ - k - 3) = n₁ by ring, show n₁ + 2 + (n₂ - n₁ - 2) = n₂ by ring,
    show 3 + (k - 1) = k + 2 by ring] at a1
  have a2 : (((k + 2) ^ 2 - 4) * ((k + 2) ^ 2 - m₂ ^ 2) * ((k + 2) ^ 2 - m₁ ^ 2)) * (2 * (k + 2) ^ 2 + 1) ≤
      (((k + 2) ^ 2 - 1) * ((k + 2 - 1) ^ 2 - m₁ ^ 2) * ((k + 2 + 1) ^ 2 - m₂ ^ 2)) * (2 * (k + 2) ^ 2) := by
    rcases h0 with ⟨rfl, rfl | rfl⟩ | h0
    · have h := poly_s3m0 (show 0 ≤ k - 1 by linarith)
      rwa [show 3 + (k - 1) = k + 2 by ring] at h
    · have h := poly_s3m1 (show 0 ≤ k - 1 by linarith)
      rwa [show 3 + (k - 1) = k + 2 by ring] at h
    · have h := poly_s3m hm (show 0 ≤ k + 1 - m₂ by linarith) (show 0 ≤ m₂ - m₁ - 2 by linarith)
      rwa [show m₁ + 2 + (m₂ - m₁ - 2) = m₂ by ring,
        show m₁ + 3 + (m₂ - m₁ - 2) + (k + 1 - m₂) = k + 2 by ring] at h
  have hm2 : 0 ≤ m₂ := by rcases h0 with ⟨-, h | h⟩ | h <;> linarith
  have a3 := prod_cancel (show 0 < 2 * (k + 2) ^ 2 by positivity) (show 0 < 2 * (k + 2) ^ 2 + 1 by positivity)
    (mul_nonneg (show 0 ≤ n₁ ^ 2 - (k + 2 - 1) ^ 2 by nlinarith) (show 0 ≤ n₂ ^ 2 - (k + 2 + 1) ^ 2 by nlinarith))
    (mul_nonneg (mul_nonneg (show 0 ≤ (k + 2) ^ 2 - 4 by nlinarith) (show 0 ≤ (k + 2) ^ 2 - m₂ ^ 2 by nlinarith))
      (show 0 ≤ (k + 2) ^ 2 - m₁ ^ 2 by nlinarith)) a1 a2
  unfold wallQ wallP chainP
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have hD : 0 ≤ 2 * (2 * k + 3) * (2 * (2 * (k + 1) + 3)) := by positivity
  have := mul_le_mul_of_nonneg_right a3 hD
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

/-- `M₊` without a surplus row: `α² ≤ β²`. -/
lemma ratio_mid_RC {n₁ m₁ n₂ m₂ e : ℝ} (hm : 0 ≤ m₁) (hn : n₂ + 1 ≤ n₁) (h0 : m₁ + 1 ≤ m₂)
    (h1 : m₂ + 1 ≤ e) (h3 : e + 1 ≤ n₂) : midA n₂ m₂ e ≤ midB n₁ m₁ e := by
  have a1 : (n₂ ^ 2 - e ^ 2) * 1 ≤ (n₁ ^ 2 - (e + 1) ^ 2) * 1 := by nlinarith
  have a2 : ((e ^ 2 - m₂ ^ 2) * ((e - 1) * (2 * e + 3) ^ 2)) * 1 ≤
      (((e + 1) ^ 2 - m₁ ^ 2) * ((e + 2) * (2 * e - 1) ^ 2)) * 1 := by
    have h := poly_s4 hm (show 0 ≤ e - m₁ - 2 by linarith)
    rw [show m₁ + 2 + (e - m₁ - 2) = e by ring] at h
    have h5 : (m₁ + 1) ^ 2 ≤ m₂ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h5
      (mul_nonneg (show 0 ≤ e - 1 by linarith) (sq_nonneg (2 * e + 3)))
    nlinarith
  have a3 := prod_cancel one_pos one_pos (show 0 ≤ n₁ ^ 2 - (e + 1) ^ 2 by nlinarith)
    (mul_nonneg (show 0 ≤ e ^ 2 - m₂ ^ 2 by nlinarith) (mul_nonneg (by linarith) (sq_nonneg _))) a1 a2
  unfold midA midB chainP
  rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
  have := mul_le_mul_of_nonneg_right a3 (show 0 ≤ 3 / 4 * (2 * e + 1) by linarith)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

set_option maxHeartbeats 800000 in
/-- `M₊`: the same-row ratio `β² / α²` does not increase. -/
lemma ratio_mid_RR {n₁ m₁ n₂ m₂ e : ℝ} (hm : 0 ≤ m₁) (hn1 : 0 ≤ n₁) (hn : n₁ ≤ n₂) (h0 : m₁ ≤ m₂) (h00 : 1 ≤ m₂)
    (h1 : m₂ + 1 ≤ e) (h3 : e + 3 ≤ n₁) :
    midB n₁ m₁ (e + 1) * midA n₂ m₂ e ≤ midB n₁ m₁ e * midA n₂ m₂ (e + 1) := by
  have a1 : ((n₁ ^ 2 - (e + 1 + 1) ^ 2) * (n₂ ^ 2 - e ^ 2)) * 1 ≤
      ((n₁ ^ 2 - (e + 1) ^ 2) * (n₂ ^ 2 - (e + 1) ^ 2)) * 1 := by
    have h5 : n₁ ^ 2 ≤ n₂ ^ 2 := by nlinarith
    have h6 : 0 ≤ n₁ ^ 2 - (e + 1) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ 2 * (e + 1) - 1 by linarith) (sub_nonneg.2 h5)]
  have a2 : (((e + 1 + 1) ^ 2 - m₁ ^ 2) * (e ^ 2 - m₂ ^ 2)) * ((e + 1) ^ 2 + 1) ≤
      (((e + 1) ^ 2 - m₁ ^ 2) * ((e + 1) ^ 2 - m₂ ^ 2)) * (e + 1) ^ 2 := by
    obtain ⟨X, hX⟩ : ∃ X, X = e + 1 := ⟨_, rfl⟩
    obtain rfl : e = X - 1 := by linarith
    rw [show X - 1 + 1 + 1 = X + 1 by ring, show X - 1 + 1 = X by ring]
    have h5 : m₁ ^ 2 ≤ m₂ ^ 2 := by nlinarith
    have h7 : 1 ≤ m₂ ^ 2 := by nlinarith
    have h8 : m₂ ^ 2 ≤ X ^ 2 := by nlinarith
    -- the difference of the two products
    have d1 : ((X + 1) ^ 2 - m₁ ^ 2) * ((X - 1) ^ 2 - m₂ ^ 2) + (2 * X ^ 2 + 1) ≤
        (X ^ 2 - m₁ ^ 2) * (X ^ 2 - m₂ ^ 2) := by
      nlinarith [mul_nonneg (show 0 ≤ 2 * X - 1 by linarith) (sub_nonneg.2 h5)]
    have d2 : (X ^ 2 - m₁ ^ 2) * (X ^ 2 - m₂ ^ 2) ≤ X ^ 2 * X ^ 2 :=
      mul_le_mul (by nlinarith) (by nlinarith) (by linarith) (by positivity)
    nlinarith [sq_nonneg X, mul_le_mul_of_nonneg_right d1 (sq_nonneg X)]
  have b1 := prod_cancel (show 0 < (e + 1) ^ 2 + 1 by positivity) (show 0 < (e + 1) ^ 2 by nlinarith)
    (mul_nonneg (show 0 ≤ (e + 1) ^ 2 - m₁ ^ 2 by nlinarith) (show 0 ≤ (e + 1) ^ 2 - m₂ ^ 2 by nlinarith))
    (mul_nonneg (mul_nonneg (show 0 ≤ e + 1 + 2 by linarith) (sq_nonneg (2 * (e + 1) - 1)))
      (mul_nonneg (show 0 ≤ e - 1 by linarith) (sq_nonneg (2 * e + 3)))) a2
    (by have h := poly_s5 (show 0 ≤ e - 2 by linarith)
        rw [show 2 + (e - 2) = e by ring] at h
        exact h)
  have a3 := prod_cancel one_pos one_pos
    (mul_nonneg (show 0 ≤ n₁ ^ 2 - (e + 1) ^ 2 by nlinarith) (show 0 ≤ n₂ ^ 2 - (e + 1) ^ 2 by nlinarith))
    (mul_nonneg (mul_nonneg (show 0 ≤ (e + 1 + 1) ^ 2 - m₁ ^ 2 by nlinarith)
        (show 0 ≤ e ^ 2 - m₂ ^ 2 by nlinarith))
      (mul_nonneg (mul_nonneg (show 0 ≤ e + 1 + 2 by linarith) (sq_nonneg (2 * (e + 1) - 1)))
        (mul_nonneg (show 0 ≤ e - 1 by linarith) (sq_nonneg (2 * e + 3))))) a1
    ((mul_one _).le.trans (b1.trans (mul_one _).ge))
  unfold midA midB chainP
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀
    (mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith)))
    (mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith)))]
  have := mul_le_mul_of_nonneg_right a3 (show 0 ≤ 9 / 16 * ((2 * e + 1) * (2 * e + 3)) by nlinarith)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

lemma cross_of_dec {P Q P' Q' : ℝ} (hQ : 0 < Q) (hQ' : 0 ≤ Q') (h : P' * Q ≤ P * Q') (hPQ : P ≤ Q) : P' ≤ Q' := by
  have := mul_le_mul_of_nonneg_right hPQ hQ'
  exact le_of_mul_le_mul_right (by linarith : P' * Q ≤ Q' * Q) hQ

/-! ### Count-form sums -/

/-- Rows of `W₋` matched by `p`: `∑ (j - k) / p_k² ≤ 4 S(m₁) / (n₁ + m₁ + 1)`. -/
lemma sum_wall_low {n m lo j : ℕ} (h : m ≤ lo) (hj : j + 1 ≤ n) :
    ∑ k ∈ Ico lo j, ((j : ℝ) - k) / wallP n m k ≤ 4 * sumS m / (n + m + 1) := by
  rw [show 4 * sumS m / ((n : ℝ) + m + 1) = 4 / ((n : ℝ) + m + 1) * sumS m by ring]
  refine le_trans (sum_le_sum fun k hk => ?_)
    ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (piece_sumS (j := j) h) (by positivity)))
  rw [mem_Ico] at hk
  have h1 : (m : ℝ) ≤ k := by exact_mod_cast h.trans hk.1
  have h2 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk.2
  have h3 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [div_le_iff₀ (wallP_pos h4 (by linarith) (by linarith) (by linarith))]
  have a1 : (0 : ℝ) < (k : ℝ) + 1 - m := by linarith
  have a2 : (0 : ℝ) < (k : ℝ) + 1 + m := by linarith
  have e : 4 / ((n : ℝ) + m + 1) * (1 / (((k : ℝ) + 1 - m) * ((k : ℝ) + 1 + m))) * wallP n m k =
      ((n : ℝ) - k - 1) * (((n : ℝ) + k + 1) / (n + m + 1) * (2 * ((k : ℝ) + 3) / (2 * k + 3))) := by
    unfold wallP chainP; field_simp; ring
  rw [e]
  have b1 : 1 ≤ ((n : ℝ) + k + 1) / (n + m + 1) := (one_le_div (by positivity)).2 (by linarith)
  have b2 : 1 ≤ 2 * ((k : ℝ) + 3) / (2 * k + 3) := (one_le_div (by positivity)).2 (by linarith)
  nlinarith [one_le_mul_of_one_le_of_one_le b1 b2]

/-- Type CR, grouped by columns: `∑_c (n₁ - c) / q_c² ≤ 4 (π²/6) / n₂`. -/
lemma sum_wall_CR {n₁ m₁ n₂ m₂ : ℕ} (hm : 1 ≤ m₁) (h0 : m₂ ≤ m₁ + 1) (hn : n₁ + 2 ≤ n₂) :
    ∑ c ∈ Ico m₁ n₁, ((n₁ : ℝ) - c) / wallQ n₂ m₂ c ≤ 4 * (Real.pi ^ 2 / 6) / n₂ := by
  rw [← sumS_zero, show 4 * sumS 0 / (n₂ : ℝ) = 4 / (n₂ : ℝ) * sumS 0 by ring, sum_Ico_eq_sum_range]
  refine le_trans (sum_le_sum fun i hi => ?_) ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left
    ((summable_sumS 0).sum_le_tsum (range (n₁ - m₁)) fun i _ => by positivity) (by positivity)))
  rw [mem_range] at hi
  have h1 : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm
  have h2 : (m₂ : ℝ) ≤ m₁ + 1 := by exact_mod_cast h0
  have h3 : (m₁ : ℝ) + i + 1 ≤ n₁ := by exact_mod_cast (show m₁ + i + 1 ≤ n₁ by omega)
  have h4 : (n₁ : ℝ) + 2 ≤ n₂ := by exact_mod_cast hn
  have h5 : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  push_cast
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = m₁ + i := ⟨_, rfl⟩
  rw [← hc] at h3 ⊢
  rw [div_le_iff₀ (wallQ_pos h5 (by linarith) (by linarith) (by linarith))]
  have hn2 : (0 : ℝ) < n₂ := by linarith
  have hc0 : 0 < 2 * c + 3 := by linarith
  have e : 4 / (n₂ : ℝ) * (1 / (((i : ℝ) + 1) * ((i : ℝ) + 1 + 2 * 0))) * wallQ n₂ m₂ c =
      ((n₂ : ℝ) - c - 2) * ((((n₂ : ℝ) + c + 2) / n₂ * ((c + 2 - m₂) / (i + 1))) *
        (c / (i + 1) * (2 * (c + 2 + m₂) / (2 * c + 3)))) := by
    unfold wallQ chainP; field_simp; ring
  rw [e]
  have b1 : 1 ≤ ((n₂ : ℝ) + c + 2) / n₂ := (one_le_div hn2).2 (by linarith)
  have b2 : 1 ≤ (c + 2 - m₂) / ((i : ℝ) + 1) := (one_le_div (by positivity)).2 (by linarith)
  have b3 : 1 ≤ c / ((i : ℝ) + 1) := (one_le_div (by positivity)).2 (by linarith)
  have b4 : 1 ≤ 2 * (c + 2 + m₂) / (2 * c + 3) := (one_le_div hc0).2 (by linarith)
  have b5 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b1 b2)
    (one_le_mul_of_one_le_of_one_le b3 b4)
  nlinarith

/-- Rows of `W₋` matched by `q` in type RR: `∑ (k - j) / q_k² ≤ (5/4) H_{n₂-3} / n₂`. -/
lemma sum_wall_up {n₁ n₂ m₂ j : ℕ} (h0 : m₂ ≤ j + 2) (hn : n₁ + 2 ≤ n₂) (h5 : 5 ≤ n₂) :
    ∑ k ∈ Ico (j + 1) n₁, ((k : ℝ) - j) / wallQ n₂ m₂ k ≤ 5 / 4 * (harmonic (n₂ - 3) : ℝ) / n₂ := by
  have g5 : (5 : ℝ) ≤ n₂ := by exact_mod_cast h5
  have key : ∀ k ∈ Ico (j + 1) n₁, ((k : ℝ) - j) / wallQ n₂ m₂ k ≤
      5 * ((n₂ : ℝ) - 2) / (8 * n₂) * (1 / ((k : ℝ) * ((n₂ : ℝ) - 2 - k))) := by
    intro k hk
    rw [mem_Ico] at hk
    have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hk.1
    have h2 : (k : ℝ) + 3 ≤ n₂ := by exact_mod_cast (show k + 3 ≤ n₂ by omega)
    have h3 : (m₂ : ℝ) ≤ j + 2 := by exact_mod_cast h0
    have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
    rw [div_le_iff₀ (wallQ_pos h6 (by linarith) (by linarith) (by linarith))]
    have hT : ((k : ℝ) - j) * (k + 4) ≤ ((k : ℝ) + 2) ^ 2 - (m₂ : ℝ) ^ 2 := by
      rcases Nat.lt_or_ge m₂ 2 with h7 | h7
      · have h8 : (m₂ : ℝ) ≤ 1 := by exact_mod_cast (show m₂ ≤ 1 by omega)
        nlinarith
      · have h8 : (2 : ℝ) ≤ m₂ := by exact_mod_cast h7
        nlinarith [mul_le_mul (show (k : ℝ) - j ≤ k + 2 - m₂ by linarith) (show (k : ℝ) + 4 ≤ k + 2 + m₂ by linarith)
          (by linarith) (by linarith)]
    have hC : 16 * (n₂ : ℝ) * (2 * k + 3) ≤ 5 * ((n₂ : ℝ) - 2) * (((k : ℝ) + 4) * ((n₂ : ℝ) + k + 2)) := by
      rcases Nat.lt_or_ge k 2 with h7 | h7
      · obtain rfl : k = 1 := by omega
        have h := poly_c1b (show (0 : ℝ) ≤ n₂ - 5 by linarith)
        rw [show 5 + ((n₂ : ℝ) - 5) = n₂ by ring] at h
        exact_mod_cast h
      · have h8 : (2 : ℝ) ≤ k := by exact_mod_cast h7
        have h := poly_c1 (show (0 : ℝ) ≤ n₂ - k - 3 by linarith) (show (0 : ℝ) ≤ k - 2 by linarith)
        rwa [show 2 + ((k : ℝ) - 2) + 3 + ((n₂ : ℝ) - k - 3) = n₂ by ring,
          show 2 + ((k : ℝ) - 2) = k by ring] at h
    have hk0 : (0 : ℝ) < k := by linarith
    have hN : (0 : ℝ) < (n₂ : ℝ) - 2 - k := by linarith
    have hn0 : (0 : ℝ) < n₂ := by linarith
    have e : 5 * ((n₂ : ℝ) - 2) / (8 * n₂) * (1 / ((k : ℝ) * ((n₂ : ℝ) - 2 - k))) * wallQ n₂ m₂ k =
        (((k : ℝ) + 2) ^ 2 - (m₂ : ℝ) ^ 2) * (5 * ((n₂ : ℝ) - 2) * ((n₂ : ℝ) + k + 2)) / (16 * n₂ * (2 * k + 3)) := by
      unfold wallQ chainP; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    calc ((k : ℝ) - j) * (16 * n₂ * (2 * k + 3))
        ≤ ((k : ℝ) - j) * (5 * ((n₂ : ℝ) - 2) * (((k : ℝ) + 4) * ((n₂ : ℝ) + k + 2))) :=
          mul_le_mul_of_nonneg_left hC (by linarith)
      _ = (((k : ℝ) - j) * (k + 4)) * (5 * ((n₂ : ℝ) - 2) * ((n₂ : ℝ) + k + 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT (mul_nonneg (by linarith) (by linarith))
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum]
  have h7 : ∑ k ∈ Ico (j + 1) n₁, 1 / ((k : ℝ) * ((n₂ : ℝ) - 2 - k)) ≤
      2 * (harmonic (n₂ - 3) : ℝ) / ((n₂ - 3 : ℕ) + 1) := by
    rw [← sum_partial_fractions]
    have h8 : ∑ k ∈ Ico (j + 1) n₁, 1 / ((k : ℝ) * ((n₂ : ℝ) - 2 - k)) ≤
        ∑ k ∈ Ico 1 (n₂ - 2), 1 / ((k : ℝ) * ((n₂ : ℝ) - 2 - k)) := by
      refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) (by omega)) fun k hk _ => ?_
      rw [mem_Ico] at hk
      have h2 : (k : ℝ) + 3 ≤ n₂ := by exact_mod_cast (show k + 3 ≤ n₂ by omega)
      exact one_div_nonneg.2 (mul_nonneg (Nat.cast_nonneg k) (by linarith))
    refine h8.trans (le_of_eq ?_)
    rw [sum_Ico_eq_sum_range, show n₂ - 2 - 1 = n₂ - 3 by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sub (show 3 ≤ n₂ by omega)]
    push_cast
    congr 2 <;> ring
  have h9 : ((n₂ - 3 : ℕ) : ℝ) + 1 = n₂ - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h9] at h7
  refine (mul_le_mul_of_nonneg_left h7 (div_nonneg (by linarith) (by linarith))).trans (le_of_eq ?_)
  have : (n₂ : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Rows of `M₊` matched by `β`: `∑ (j - k) / β_k² ≤ (4/3) Θ₀ / (n₁ + m₂ + 1)`. -/
lemma sum_mid_low {n₁ m₁ m₂ j : ℕ} (h : m₁ + 1 ≤ m₂) (hj : j + 1 ≤ n₁) :
    ∑ k ∈ Ico m₂ j, ((j : ℝ) - k) / midB n₁ m₁ k ≤ 4 / 3 * theta0 / (n₁ + m₂ + 1) := by
  rw [show 4 / 3 * theta0 / ((n₁ : ℝ) + m₂ + 1) = 4 / 3 / ((n₁ : ℝ) + m₂ + 1) * theta0 by ring]
  refine le_trans (sum_le_sum fun k hk => ?_)
    ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (piece_theta (j := j) h) (by positivity)))
  rw [mem_Ico] at hk
  have h1 : (m₂ : ℝ) ≤ k := by exact_mod_cast hk.1
  have h2 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk.2
  have h3 : (j : ℝ) + 1 ≤ n₁ := by exact_mod_cast hj
  have h4 : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg _
  have h5 : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast h
  rw [div_le_iff₀ (midB_pos h4 (by linarith) (by linarith) (by linarith))]
  have a1 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 - (m₁ : ℝ) ^ 2 := by nlinarith
  have a2 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have e : 4 / 3 / ((n₁ : ℝ) + m₂ + 1) * (phiT k / (((k : ℝ) + 1) ^ 2 - (m₁ : ℝ) ^ 2)) * midB n₁ m₁ k =
      ((n₁ : ℝ) - k - 1) * (((n₁ : ℝ) + k + 1) / (n₁ + m₂ + 1)) := by
    unfold midB chainP phiT; field_simp; ring
  rw [e]
  have b1 : 1 ≤ ((n₁ : ℝ) + k + 1) / (n₁ + m₂ + 1) := (one_le_div (by positivity)).2 (by linarith)
  nlinarith

/-- Rows of `M₊` matched by `α`: `∑ (k - j) / α_k² ≤ (40/7) H_{n₂} / (n₂ (n₂ + 1))`. -/
lemma sum_mid_up {n₁ n₂ m₂ j : ℕ} (h1 : 1 ≤ m₂) (h0 : m₂ ≤ j) (hn : n₁ ≤ n₂) :
    ∑ k ∈ Ico (j + 1) n₁, ((k : ℝ) - j) / midA n₂ m₂ k ≤ 40 / 7 * (harmonic n₂ : ℝ) / (n₂ * (n₂ + 1)) := by
  rcases Nat.eq_zero_or_pos n₂ with hz | hz
  · subst hz; obtain rfl : n₁ = 0 := by omega
    simp
  have hn0 : (0 : ℝ) < n₂ := by exact_mod_cast hz
  have key : ∀ k ∈ Ico (j + 1) n₁, ((k : ℝ) - j) / midA n₂ m₂ k ≤
      20 / 7 / (n₂ : ℝ) * (1 / (((k : ℝ) + 1) * ((n₂ : ℝ) - k))) := by
    intro k hk
    rw [mem_Ico] at hk
    have g1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hk.1
    have g2 : (k : ℝ) + 1 ≤ n₂ := by exact_mod_cast (show k + 1 ≤ n₂ by omega)
    have g3 : (m₂ : ℝ) ≤ j := by exact_mod_cast h0
    have g4 : (1 : ℝ) ≤ m₂ := by exact_mod_cast h1
    rw [div_le_iff₀ (midA_pos (by linarith) (by linarith) (by linarith) (by linarith))]
    have c1 : (0 : ℝ) < (n₂ : ℝ) - k := by linarith
    have c2 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    have e : 20 / 7 / (n₂ : ℝ) * (1 / (((k : ℝ) + 1) * ((n₂ : ℝ) - k))) * midA n₂ m₂ k =
        ((k : ℝ) - m₂) * ((((n₂ : ℝ) + k) / n₂ * (((k : ℝ) + m₂) / (k + 1))) *
          (15 * (((k : ℝ) - 1) * (2 * k + 3)) / (7 * ((2 * k - 1) * (2 * k + 1))))) := by
      unfold midA chainP; field_simp; ring
    rw [e]
    have b1 : 1 ≤ ((n₂ : ℝ) + k) / n₂ := (one_le_div hn0).2 (by linarith)
    have b2 : 1 ≤ ((k : ℝ) + m₂) / (k + 1) := (one_le_div (by positivity)).2 (by linarith)
    have b3 : 1 ≤ 15 * (((k : ℝ) - 1) * (2 * k + 3)) / (7 * ((2 * k - 1) * (2 * k + 1))) :=
      (one_le_div (by positivity)).2 (by nlinarith)
    have b4 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b1 b2) b3
    nlinarith
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum]
  have h7 : ∑ k ∈ Ico (j + 1) n₁, 1 / (((k : ℝ) + 1) * ((n₂ : ℝ) - k)) ≤ 2 * (harmonic n₂ : ℝ) / (n₂ + 1) := by
    rw [← sum_partial_fractions, range_eq_Ico]
    refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) hn) fun k hk _ => ?_
    have g2 : (k : ℝ) + 1 ≤ n₂ := by exact_mod_cast (mem_Ico.1 hk).2
    exact one_div_nonneg.2 (mul_nonneg (by positivity) (by linarith))
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

end VolumeGap
