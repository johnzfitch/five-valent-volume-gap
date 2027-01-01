/-
"Two Reflections at Fixed Common Spin", the quasi-mode: one link of the grid, with its factors, and the correction `om` to the leading term in the row.
-/
import TwoReflections.ModeRows
import VolumeGap.Grid

namespace TwoReflections.Mode

open Set Real VolumeGap

/-- The correction factor of a link at the pair spin `L`, `u` is the row of the upper end. -/
noncomputable def om (m L J u : ℝ) : ℝ := √(4 * ((L ^ 2 - m ^ 2) / (4 * L ^ 2 - 1)) * ((u + J + 1) * (u - J) / (u * (u + 1))))

/-- One link. -/
lemma link_eq {x y S : ℕ} {L u z : ℝ} (hL : L ^ 2 ≤ (((x : ℝ) + y) / 2 + 1) ^ 2) (hu : 0 < u) (hJ : (S : ℝ) / 2 ≤ u) (hz : 0 ≤ gridF (S / 2) z) :
    2 * (√(pairLinkSq x y L) * √(gridF (S / 2) z * gridG (S / 2) u)) =
      √(gridF (S / 2) z) * (2 * √((u + 1) / 2 * (u / 2)) * √((((x : ℝ) + y) / 2 + 1) ^ 2 - L ^ 2) * om (((x : ℝ) - y) / 2) L (S / 2) u) := by
  have hG : 0 ≤ gridG (S / 2) u := by
    unfold gridG
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    exact mul_nonneg (by linarith) (by linarith)
  have e1 : pairLinkSq x y L = ((((x : ℝ) + y) / 2 + 1) ^ 2 - L ^ 2) * ((L ^ 2 - (((x : ℝ) - y) / 2) ^ 2) / (4 * L ^ 2 - 1)) := by
    unfold pairLinkSq; ring
  have e2 : √((u + 1) / 2 * (u / 2)) * om (((x : ℝ) - y) / 2) L (S / 2) u =
      √((L ^ 2 - (((x : ℝ) - y) / 2) ^ 2) / (4 * L ^ 2 - 1)) * √(gridG (S / 2) u) := by
    rw [om, ← sqrt_mul (by positivity), ← sqrt_mul' _ hG]
    congr 1
    unfold gridG
    generalize (L ^ 2 - (((x : ℝ) - y) / 2) ^ 2) / (4 * L ^ 2 - 1) = X
    field_simp
    ring
  rw [e1, sqrt_mul (by linarith), sqrt_mul hz]
  linear_combination (-2 * √(gridF (S / 2) z) * √((((x : ℝ) + y) / 2 + 1) ^ 2 - L ^ 2)) * e2

/-- The correction factor is `1 + O(1 / N²)`. -/
lemma om_near {m L J u N D : ℝ} (hD : 1 ≤ D) (hm : |m| ≤ D) (hJ0 : 0 ≤ J) (hJ : J ≤ D) (hN : 4 * D ≤ N) (hL : N / 2 ≤ L) (hu : N ≤ u) :
    |om m L J u - 1| ≤ 12 * D ^ 2 / N ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hu0 : 0 < u := by linarith
  have hL1 : N ^ 2 / 8 ≤ L ^ 2 - 1 / 4 := by
    have : (N / 2) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
    nlinarith
  have hL0 : 0 < L ^ 2 - 1 / 4 := lt_of_lt_of_le (by positivity) hL1
  have hm2 : m ^ 2 ≤ D ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  set e₁ := (m ^ 2 - 1 / 4) / (L ^ 2 - 1 / 4) with he₁
  set e₂ := J * (J + 1) / (u * (u + 1)) with he₂
  have e : 4 * ((L ^ 2 - m ^ 2) / (4 * L ^ 2 - 1)) * ((u + J + 1) * (u - J) / (u * (u + 1))) = (1 - e₁) * (1 - e₂) := by
    have h1 : 4 * L ^ 2 - 1 ≠ 0 := by linarith
    have h2 : L ^ 2 - 1 / 4 ≠ 0 := hL0.ne'
    have h3 : 4 * ((L ^ 2 - m ^ 2) / (4 * L ^ 2 - 1)) = 1 - e₁ := by
      rw [he₁, one_sub_div h2, ← mul_div_assoc, div_eq_div_iff h1 h2]; ring
    have h4 : (u + J + 1) * (u - J) / (u * (u + 1)) = 1 - e₂ := by
      rw [he₂, one_sub_div (by positivity)]; congr 1; ring
    rw [h3, h4]
  have b1 : |e₁| ≤ 8 * D ^ 2 / N ^ 2 := by
    rw [he₁, abs_div, abs_of_pos hL0, div_le_div_iff₀ hL0 (by positivity)]
    have : |m ^ 2 - 1 / 4| ≤ D ^ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg m], by linarith⟩
    calc _ ≤ D ^ 2 * (8 * (L ^ 2 - 1 / 4)) := mul_le_mul this (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have b2 : |e₂| ≤ 2 * D ^ 2 / N ^ 2 := by
    rw [he₂, abs_of_nonneg (by positivity)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by nlinarith)
    nlinarith [mul_le_mul hJ hJ hJ0 (by linarith : 0 ≤ D)]
  have b3 : 8 * D ^ 2 / N ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 4 * D) hN 2]
  have b4 : |(1 - e₁) * (1 - e₂) - 1| ≤ 12 * D ^ 2 / N ^ 2 := by
    rw [show (1 - e₁) * (1 - e₂) - 1 = -e₁ + (-e₂ + e₁ * e₂) by ring]
    refine (abs_add_le _ _).trans ?_
    have c1 := abs_add_le (-e₂) (e₁ * e₂)
    rw [abs_neg, abs_mul] at c1
    rw [abs_neg]
    have c2 : |e₁| * |e₂| ≤ 1 * |e₂| := mul_le_mul_of_nonneg_right (b1.trans b3) (abs_nonneg _)
    have c3 : 12 * D ^ 2 / N ^ 2 = 8 * D ^ 2 / N ^ 2 + 2 * (2 * D ^ 2 / N ^ 2) := by ring
    linarith
  have b5 : 0 ≤ (1 - e₁) * (1 - e₂) := by
    refine mul_nonneg (by linarith [(abs_le.1 (b1.trans b3)).2]) ?_
    have : 2 * D ^ 2 / N ^ 2 ≤ 8 * D ^ 2 / N ^ 2 := by gcongr; norm_num
    linarith [(abs_le.1 b2).2]
  have := near_sqrt (U := om m L J u) (W := 1) (sqrt_nonneg _) one_pos (e := 12 * D ^ 2 / N ^ 2) (by rw [om, e, sq_sqrt b5, one_pow]; exact b4)
  rwa [div_one] at this

end TwoReflections.Mode
