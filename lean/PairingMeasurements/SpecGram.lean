/-
The overlaps of the standing waves: different waves have bounded overlaps, and the norms grow like `L`.
-/
import PairingMeasurements.SpecWave

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

/-- One step of the sine. -/
lemma sin_step {k : ℝ} (hk : k ≠ 0) (i : ℕ) : |(Real.sin (k * Real.log (1 + ((i + 1 : ℕ) : ℝ))) - Real.sin (k * Real.log (1 + (i : ℝ)))) / k - Real.cos (k * Real.log (1 + (i : ℝ))) / (1 + i)| ≤ (|k| + 1) * (1 / ((i : ℝ) + 1) ^ 2) := by
  set u := Real.log (1 + (i : ℝ)) with hu
  set u' := Real.log (1 + ((i + 1 : ℕ) : ℝ)) with hu'
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  have e1 : u' - u = Real.log (1 + 1 / ((i : ℝ) + 1)) := by
    rw [hu', hu, ← Real.log_div (by positivity) (by positivity)]; congr 1; push_cast; field_simp; ring
  set t : ℝ := 1 / ((i : ℝ) + 1) with ht
  have ht0 : 0 < t := by positivity
  have d1 : u' - u ≤ t := by rw [e1]; have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t); linarith
  have d2 : t - t ^ 2 ≤ u' - u := by
    rw [e1]
    have := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + t)
    have h : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
      rw [show 1 - (1 + t)⁻¹ = t / (1 + t) by field_simp; ring, le_div_iff₀ (by linarith)]; nlinarith [pow_pos ht0 3]
    linarith
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; linarith
  have d3 : 0 ≤ u' - u := by nlinarith
  set x := k * (u' - u) with hx
  have e2 : Real.sin (k * u') - Real.sin (k * u) - x * Real.cos (k * u) = Real.sin (k * u) * (Real.cos x - 1) + Real.cos (k * u) * (Real.sin x - x) := by
    rw [show k * u' = k * u + x by rw [hx]; ring, Real.sin_add]; ring
  have b1 : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one x])]; linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have b2 : |Real.sin x - x| ≤ x ^ 2 / 2 := by
    have key : ∀ y : ℝ, 0 ≤ y → |Real.sin y - y| ≤ y ^ 2 / 2 := fun y hy => by
      have h1 := Real.sin_le hy
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      by_cases h : y ≤ 3
      · rcases hy.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · have := Real.sin_gt_sub_cube h0
          have h2 : y ^ 3 = y ^ 2 * y := by ring
          nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 h)]
      · push Not at h
        nlinarith [Real.neg_one_le_sin y]
    rcases le_total 0 x with h | h
    · exact key x h
    · have := key (-x) (by linarith)
      rw [Real.sin_neg, show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg, neg_sq] at this; exact this
  have b3 : |Real.sin (k * u') - Real.sin (k * u) - x * Real.cos (k * u)| ≤ x ^ 2 := by
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul (Real.abs_sin_le_one (k * u)) b1 (abs_nonneg _) zero_le_one
    have := mul_le_mul (Real.abs_cos_le_one (k * u)) b2 (abs_nonneg _) zero_le_one
    linarith
  have e3 : (Real.sin (k * u') - Real.sin (k * u)) / k - Real.cos (k * u) / (1 + i) = (Real.sin (k * u') - Real.sin (k * u) - x * Real.cos (k * u)) / k + (u' - u - t) * Real.cos (k * u) := by
    rw [hx, ht]; field_simp; ring
  have b4 : |(Real.sin (k * u') - Real.sin (k * u) - x * Real.cos (k * u)) / k| ≤ |k| * t ^ 2 := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hk)]
    refine b3.trans ?_
    have : (u' - u) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ d3 d1 2
    rw [hx, mul_pow]
    nlinarith [sq_nonneg k, sq_abs k]
  have b5 : |(u' - u - t) * Real.cos (k * u)| ≤ t ^ 2 := by
    rw [abs_mul]
    have h1 : |u' - u - t| ≤ t ^ 2 := abs_le.2 ⟨by linarith, by nlinarith⟩
    have := mul_le_mul h1 (Real.abs_cos_le_one (k * u)) (abs_nonneg _) (sq_nonneg t)
    linarith
  rw [e3]
  have e4 : 1 / ((i : ℝ) + 1) ^ 2 = t ^ 2 := by rw [ht, div_pow, one_pow]
  rw [e4]
  exact (abs_add_le _ _).trans (by linarith)

/-- A sum of cosines with a quantized frequency. -/
lemma cos_sum {n : ℕ} {k L Q : ℝ} (hk : k ≠ 0) {z : ℤ} (hz : k * L = z * Real.pi) (hL : |L - Real.log (1 + (n : ℝ))| ≤ Q) : |∑ i ∈ range n, Real.cos (k * Real.log (1 + (i : ℝ))) / (1 + i)| ≤ 2 * (|k| + 1) + Q := by
  have h1 : |∑ i ∈ range n, ((Real.sin (k * Real.log (1 + ((i + 1 : ℕ) : ℝ))) - Real.sin (k * Real.log (1 + (i : ℝ)))) / k - Real.cos (k * Real.log (1 + (i : ℝ))) / (1 + i))| ≤ (|k| + 1) * 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => sin_step hk i).trans ?_)
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (Box.sum_sq n) (by positivity)
  rw [sum_sub_distrib, ← sum_div, sum_range_sub (f := fun i => Real.sin (k * Real.log (1 + (i : ℝ))))] at h1
  simp only [Nat.cast_zero, add_zero, Real.log_one, mul_zero, Real.sin_zero, sub_zero] at h1
  have h2 : |Real.sin (k * Real.log (1 + (n : ℝ))) / k| ≤ Q := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hk)]
    have : |Real.sin (k * Real.log (1 + (n : ℝ)))| = |Real.sin (k * Real.log (1 + (n : ℝ)) - z * Real.pi)| := by
      rw [Real.sin_sub_int_mul_pi, abs_mul]
      rcases Int.even_or_odd z with h | h
      · rw [h.neg_one_zpow]; simp
      · rw [h.neg_one_zpow]; simp
    rw [this, ← hz, ← mul_sub]
    refine (Real.abs_sin_le_abs).trans ?_
    rw [abs_mul, abs_sub_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right hL (abs_nonneg k)
  have h3 := abs_sub_abs_le_abs_sub (∑ i ∈ range n, Real.cos (k * Real.log (1 + (i : ℝ))) / (1 + i)) (Real.sin (k * Real.log (1 + (n : ℝ))) / k)
  rw [abs_sub_comm] at h3
  linarith

/-- A sum of products of sines. -/
lemma sine_sum {n s s' : ℕ} {L Q M : ℝ} (hs : 1 ≤ s) (hs' : 1 ≤ s') (hL0 : 0 < L) (hL : |L - Real.log (1 + (n : ℝ))| ≤ Q) (h1 : |ys L s| ≤ M) (h2 : |ys L s'| ≤ M) :
    |∑ i ∈ range n, Real.sin (2 * ys L s * Real.log (1 + (i : ℝ))) * Real.sin (2 * ys L s' * Real.log (1 + (i : ℝ))) / (1 + i) - if s = s' then L / 2 else 0| ≤ 2 * (4 * M + 1) + 2 * Q + 1 := by
  have hπ := Real.pi_pos
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs
  have hsp' : (0 : ℝ) < s' := by exact_mod_cast hs'
  have hM : 0 ≤ M := (abs_nonneg _).trans h1
  have hQ : 0 ≤ Q := (abs_nonneg _).trans hL
  set a := 2 * ys L s with ha
  set b := 2 * ys L s' with hb
  have ea : a = Real.pi * s / L := by rw [ha]; unfold ys; ring
  have eb : b = Real.pi * s' / L := by rw [hb]; unfold ys; ring
  have e : ∑ i ∈ range n, Real.sin (a * Real.log (1 + (i : ℝ))) * Real.sin (b * Real.log (1 + (i : ℝ))) / (1 + i) =
      (∑ i ∈ range n, Real.cos ((a - b) * Real.log (1 + (i : ℝ))) / (1 + i) - ∑ i ∈ range n, Real.cos ((a + b) * Real.log (1 + (i : ℝ))) / (1 + i)) / 2 := by
    rw [← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  have ha2 : |a| ≤ 2 * M := by rw [ha, abs_mul, abs_two]; linarith
  have hb2 : |b| ≤ 2 * M := by rw [hb, abs_mul, abs_two]; linarith
  have p1 := cos_sum (n := n) (k := a + b) (z := s + s') (by rw [ea, eb]; positivity) (by rw [ea, eb]; push_cast; field_simp) hL
  have q1 : |a + b| ≤ 4 * M := (abs_add_le _ _).trans (by linarith)
  rw [e]
  by_cases hss : s = s'
  · have hab : a - b = 0 := by rw [ea, eb, hss]; ring
    rw [ite_eq_left hss, hab]
    simp only [zero_mul, Real.cos_zero]
    obtain ⟨h3, h4⟩ := harmonic_bounds n
    have h5 := abs_le.1 p1
    have h6 := abs_le.1 hL
    rw [abs_le]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  · have p2 := cos_sum (n := n) (k := a - b) (z := s - s') (by
        rw [ea, eb, ← sub_div, ← mul_sub]
        exact div_ne_zero (mul_ne_zero hπ.ne' (sub_ne_zero.2 (by exact_mod_cast hss))) hL0.ne') (by rw [ea, eb]; push_cast; field_simp) hL
    have q2 : |a - b| ≤ 4 * M := (abs_sub _ _).trans (by linarith)
    rw [ite_eq_right hss, sub_zero, abs_div, abs_two, div_le_iff₀ (by norm_num)]
    have := abs_sub (∑ i ∈ range n, Real.cos ((a - b) * Real.log (1 + (i : ℝ))) / (1 + i)) (∑ i ∈ range n, Real.cos ((a + b) * Real.log (1 + (i : ℝ))) / (1 + i))
    linarith

end PairingMeasurements.Spec
