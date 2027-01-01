/-
The weight of the waves is almost `W / (1 + i)`, and the overlaps of the waves follow.
-/
import PairingMeasurements.SpecGram

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

set_option maxHeartbeats 800000 in
lemma flat_point (al be Δ : ℝ) (hbe : |be| ≤ al) : ∃ (c C K : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 ≤ K ∧ ∀ D, Par al be Δ D → D.Weight (wgt D) → n₀ ≤ D.n →
    ∃ W, c ≤ W ∧ W ≤ C ∧ ∀ i : ℕ, i < D.n → |w0 D i ^ 2 * (1 + i) - W| ≤ K * (1 / (1 + (i : ℝ)) + 1 / √(D.n : ℝ) + (1 + (i : ℝ)) ^ 2 / (D.n : ℝ) ^ 2) := by
  obtain ⟨c, C, hc, hC, h1⟩ := w0_bounds al be Δ hbe
  obtain ⟨K, hK, h2⟩ := w0_ratio al be Δ hbe
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (2 * al + 16)
  obtain ⟨a, da⟩ : ∃ a, a = al + 1 := ⟨_, rfl⟩
  obtain ⟨K₁, dK⟩ : ∃ K₁, K₁ = C * K * (1 + 4 * a ^ 2) + 4 * a ^ 2 * C := ⟨_, rfl⟩
  have ha : 1 ≤ a := by rw [da]; linarith
  have hK₁ : 0 ≤ K₁ := by rw [dK]; positivity
  refine ⟨c, C, K₁, n₁, hc, hC, hK₁, fun D hp hw hn => ?_⟩
  have hn1 : (n₁ : ℝ) ≤ D.n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < D.n := by linarith
  have hA : D.A = al + D.n := by unfold Dat.A; rw [hp.al]
  have hell : ∀ i : ℕ, D.ell i = al + i := fun i => by unfold Dat.ell; rw [hp.al]
  set m := Nat.sqrt D.n with hm
  set R := √(D.n : ℝ) with hR
  have hRp : 0 < R := Real.sqrt_pos.2 hnp
  have hR2 : R ^ 2 = D.n := Real.sq_sqrt hnp.le
  have hR1 : 2 ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  have hR4 : 4 ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  have m1 : (m : ℝ) ≤ R := Real.le_sqrt_of_sq_le (by have := Nat.sqrt_le' D.n; exact_mod_cast this)
  have m2 : R < m + 1 := (Real.sqrt_lt' (by positivity)).2 (by have := Nat.lt_succ_sqrt' D.n; exact_mod_cast this)
  have hmA : D.ell m ≤ D.A / 2 := by rw [hell, hA]; nlinarith
  have hmn : m < D.n := by have : (m : ℝ) < D.n := by nlinarith
                           exact_mod_cast this
  let g : ℕ → ℝ := fun i => w0 D i ^ 2 * (1 + i)
  have g1 : ∀ i < D.n, 0 < g i ∧ g i ≤ C := fun i hi => by
    have hi0 : (0 : ℝ) < 1 + i := by positivity
    refine ⟨mul_pos (pow_pos (w0_pos D hw hi) 2) hi0, ?_⟩
    have := (h1 D hp i hi).1
    rwa [le_div_iff₀ hi0] at this
  have g2 : c ≤ g m := by
    have := (h1 D hp m hmn).2 hmA
    rwa [div_le_iff₀ (by positivity)] at this
  refine ⟨g m, g2, (g1 m hmn).2, fun i hi => ?_⟩
  change |g i - g m| ≤ K₁ * (1 / (1 + (i : ℝ)) + 1 / R + (1 + (i : ℝ)) ^ 2 / (D.n : ℝ) ^ 2)
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have t1 : (0 : ℝ) < 1 / (1 + i) := by positivity
  have t2 : 0 < 1 / R := by positivity
  have t3 : (0 : ℝ) ≤ (1 + i) ^ 2 / (D.n : ℝ) ^ 2 := by positivity
  have el : D.ell i ≤ a * (1 + i) := by rw [hell]; rw [da]; nlinarith
  have el0 : 0 ≤ D.ell i := by rw [hell]; positivity
  by_cases h3 : D.ell i ≤ D.A / 2
  · have frac : ∀ j : ℕ, D.ell j ≤ a * (1 + j) → (D.ell j / D.A) ^ 2 ≤ a ^ 2 * ((1 + j) ^ 2 / (D.n : ℝ) ^ 2) := fun j hj => by
      rw [← div_pow, ← mul_pow]
      have e0 : 0 ≤ D.ell j := by rw [hell]; positivity
      refine pow_le_pow_left₀ (div_nonneg e0 (by rw [hA]; positivity)) ?_ 2
      rw [← mul_div_assoc]
      exact div_le_div₀ (by positivity) hj hnp (by rw [hA]; linarith)
    have fi := frac i el
    have fm := frac m (by rw [hell]; rw [da]; nlinarith [m.cast_nonneg (α := ℝ)])
    have fm2 : (1 + (m : ℝ)) ^ 2 / (D.n : ℝ) ^ 2 ≤ 4 * (1 / R) := by
      rw [← hR2, div_le_iff₀ (by positivity)]
      have : (1 + (m : ℝ)) ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have e4 : 4 * (1 / R) * (R ^ 2) ^ 2 = 4 * R ^ 3 := by field_simp
      rw [e4]; nlinarith [pow_pos hRp 2]
    have fm3 : 1 / ((m : ℝ) + 1) ≤ 1 / R := one_div_le_one_div_of_le hRp m2.le
    have hl : |Real.log (g i) - Real.log (g m)| ≤ K * ((1 / (1 + i) + 1 / R) + (a ^ 2 * ((1 + i) ^ 2 / (D.n : ℝ) ^ 2) + a ^ 2 * (4 * (1 / R)))) := by
      have q1 : a ^ 2 * ((1 + (m : ℝ)) ^ 2 / (D.n : ℝ) ^ 2) ≤ a ^ 2 * (4 * (1 / R)) := mul_le_mul_of_nonneg_left fm2 (sq_nonneg _)
      rcases le_total m i with h | h
      · refine (h2 D hp m i h hi h3).trans (mul_le_mul_of_nonneg_left ?_ hK)
        nlinarith [sq_nonneg a]
      · rw [abs_sub_comm]
        refine (h2 D hp i m h hmn hmA).trans (mul_le_mul_of_nonneg_left ?_ hK)
        rw [add_comm (i : ℝ) 1]
        have : 0 ≤ a ^ 2 * ((1 + (i : ℝ)) ^ 2 / (D.n : ℝ) ^ 2) := by positivity
        linarith
    have hx := exp_lip (Real.log_le_log (g1 i hi).1 (g1 i hi).2) (Real.log_le_log (g1 m hmn).1 (g1 m hmn).2)
    rw [Real.exp_log (g1 i hi).1, Real.exp_log (g1 m hmn).1, Real.exp_log hC] at hx
    refine hx.trans ((mul_le_mul_of_nonneg_left hl hC.le).trans ?_)
    rw [← mul_assoc]
    have q2 : (1 / (1 + (i : ℝ)) + 1 / R) + (a ^ 2 * ((1 + i) ^ 2 / (D.n : ℝ) ^ 2) + a ^ 2 * (4 * (1 / R))) ≤ (1 + 4 * a ^ 2) * (1 / (1 + i) + 1 / R + (1 + i) ^ 2 / (D.n : ℝ) ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg a) t1.le, mul_nonneg (sq_nonneg a) t3]
    refine (mul_le_mul_of_nonneg_left q2 (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [dK]; linarith [show 0 ≤ 4 * a ^ 2 * C by positivity]
  · push Not at h3
    have h4 : (1 : ℝ) ≤ 4 * a ^ 2 * ((1 + i) ^ 2 / (D.n : ℝ) ^ 2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      have : (D.n : ℝ) ≤ 2 * (a * (1 + i)) := by rw [hA] at h3; linarith
      have := pow_le_pow_left₀ hnp.le this 2
      nlinarith
    have h5 : |g i - g m| ≤ C := abs_le.2 ⟨by linarith [(g1 i hi).1, (g1 m hmn).2], by linarith [(g1 i hi).2, (g1 m hmn).1]⟩
    have h6 : C ≤ (4 * a ^ 2 * C) * ((1 + i) ^ 2 / (D.n : ℝ) ^ 2) := by nlinarith
    refine h5.trans (h6.trans ?_)
    have h7 : 0 ≤ C * K * (1 + 4 * a ^ 2) := by positivity
    refine mul_le_mul (by rw [dK]; linarith) (by linarith) t3 hK₁

/-- **The weight is flat in the logarithm.** -/
theorem flat (al be Δ : ℝ) (hbe : |be| ≤ al) : ∃ (c C K : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 ≤ K ∧ ∀ D, Par al be Δ D → D.Weight (wgt D) → n₀ ≤ D.n →
    ∃ W, c ≤ W ∧ W ≤ C ∧ ∑ i ∈ range D.n, |w0 D i ^ 2 - W / (1 + i)| ≤ K := by
  obtain ⟨c, C, K₁, n₀, hc, hC, hK₁, h⟩ := flat_point al be Δ hbe
  refine ⟨c, C, K₁ * 6, n₀, hc, hC, by positivity, fun D hp hw hn => ?_⟩
  obtain ⟨W, hW1, hW2, key⟩ := h D hp hw hn
  refine ⟨W, hW1, hW2, ?_⟩
  have hnp : (0 : ℝ) < D.n := by exact_mod_cast D.hn
  set R := √(D.n : ℝ) with hR
  have hRp : 0 < R := Real.sqrt_pos.2 hnp
  have hR2 : R ^ 2 = D.n := Real.sq_sqrt hnp.le
  have hR1 : 1 ≤ R := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast D.hn)
  have step : ∀ i ∈ range D.n, |w0 D i ^ 2 - W / (1 + i)| ≤ K₁ * (1 / ((i : ℝ) + 1) ^ 2 + 1 / R * (1 / (1 + i)) + (1 + i) / (D.n : ℝ) ^ 2) := fun i hi => by
    have hi0 : (0 : ℝ) < 1 + i := by positivity
    have e1 : w0 D i ^ 2 - W / (1 + i) = (w0 D i ^ 2 * (1 + i) - W) / (1 + i) := by field_simp
    rw [e1, abs_div, abs_of_pos hi0, div_le_iff₀ hi0]
    refine (key i (mem_range.1 hi)).trans (le_of_eq ?_)
    field_simp; ring
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK₁
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have s1 := Box.sum_sq D.n
  have s2 := (harmonic_bounds D.n).2
  have s3 : 1 + Real.log (1 + (D.n : ℝ)) ≤ 3 * R := by
    have a1 : (1 + (D.n : ℝ)) ≤ (1 + R / 2 + (R / 2) ^ 2 / 2) ^ 2 := by nlinarith [pow_pos hRp 3, pow_pos hRp 4]
    have a2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ R / 2 by positivity)
    have a3 : Real.log (1 + (D.n : ℝ)) ≤ R := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      refine a1.trans ((pow_le_pow_left₀ (by positivity) a2 2).trans (le_of_eq ?_))
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    linarith
  have s4 : ∑ i ∈ range D.n, (1 + (i : ℝ)) / (D.n : ℝ) ^ 2 ≤ 1 := by
    have : ∀ i ∈ range D.n, (1 + (i : ℝ)) / (D.n : ℝ) ^ 2 ≤ 1 / D.n := fun i hi => by
      have : (i : ℝ) + 1 ≤ D.n := by exact_mod_cast mem_range.1 hi
      rw [div_le_div_iff₀ (by positivity) hnp]; nlinarith
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  have s5 : 1 / R * ∑ i ∈ range D.n, 1 / (1 + (i : ℝ)) ≤ 3 := by
    rw [one_div, inv_mul_le_iff₀ hRp]; linarith
  linarith

end PairingMeasurements.Spec
