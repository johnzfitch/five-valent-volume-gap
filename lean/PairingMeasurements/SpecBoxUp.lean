/-
The levels near the bottom of a sector, from above.
-/
import PairingMeasurements.SpecCoer
import PairingMeasurements.SpecTrial
import PairingMeasurements.SpecLower

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame Filter Topology

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

/-- For large `n`, all terms with `1 / n` are small in terms of `L`. -/
lemma small_n (al be Δ C₀ Ct : ℝ) (hC₀ : 0 ≤ C₀) : ∃ n₀ : ℕ, ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n → √(Real.log D.n) / D.n ≤ 1 / L ^ 3 ∧ 1 / (D.n : ℝ) ≤ 1 / L ^ 3 := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))
  obtain ⟨n₀, hn₀⟩ := large_L al be Δ C₀ Ct hC₀ (max X 1 + 1)
  refine ⟨n₀, fun D D' P P' L h hn => ?_⟩
  obtain ⟨a1, a2⟩ := hn₀ D D' P P' L h hn
  have a3 := abs_le.1 a2
  have m1 := le_max_left X 1
  have m2 := le_max_right X 1
  set t := Real.log D.n with ht
  have t1 : 1 ≤ t := by linarith
  have hn0 : (0 : ℝ) < D.n := by exact_mod_cast D.hn
  have k := hX t (by linarith)
  have en : Real.exp t = D.n := Real.exp_log hn0
  rw [Real.exp_neg, en, ← div_eq_mul_inv, div_lt_iff₀ hn0] at k
  have hL : L ≤ 2 * t := by linarith
  have hL0 : 0 < L := by linarith
  have h3 : L ^ 3 ≤ 8 * t ^ 3 := by have := pow_le_pow_left₀ hL0.le hL 3; nlinarith
  have hs : √t ≤ t := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  constructor
  · rw [div_le_div_iff₀ hn0 (by positivity), one_mul]
    have := mul_le_mul hs h3 (by positivity) (by linarith)
    nlinarith
  · rw [div_le_div_iff₀ hn0 (by positivity), one_mul, one_mul]
    nlinarith [pow_pos (by linarith : 0 < t) 3]

/-- The bookkeeping of the powers of `ρ = L^{-1/2}`. -/
lemma powers {K κ N C Y c₀ C₃ X : ℝ} (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hN : 0 ≤ N) (hC : 0 ≤ C) (hY : 0 ≤ Y) (hc₀ : 0 < c₀) (hC₃ : 0 ≤ C₃) (hX : 0 ≤ X) : ∃ K₅ : ℝ, 0 ≤ K₅ ∧ ∀ ρ V A z G : ℝ, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ V → 0 ≤ A → 0 ≤ z → A ≤ κ * ρ * V →
    G ≤ N * (A * ((C * (Y * ρ ^ 2) * z + C * ρ ^ 6 * V) + K * ρ ^ 4 * A)) → c₀ * z ^ 2 ≤ G + X * ρ ^ 4 * V ^ 2 + C₃ * ρ ^ 6 * V ^ 2 → G ≤ K₅ * ρ ^ 5 * V ^ 2 := by
  obtain ⟨a, da⟩ : ∃ a, a = N * κ * C * Y := ⟨_, rfl⟩
  obtain ⟨b, db⟩ : ∃ b, b = N * κ * C := ⟨_, rfl⟩
  obtain ⟨g, dg⟩ : ∃ g, g = N * κ ^ 2 * K := ⟨_, rfl⟩
  have ha : 0 ≤ a := by rw [da]; positivity
  have hb : 0 ≤ b := by rw [db]; positivity
  have hg : 0 ≤ g := by rw [dg]; positivity
  obtain ⟨q, dq⟩ : ∃ q, q = (a + b + g + X + C₃) / c₀ + 1 := ⟨_, rfl⟩
  have hq : 1 ≤ q := by rw [dq]; linarith [show 0 ≤ (a + b + g + X + C₃) / c₀ by positivity]
  have hq2 : a + b + g + X + C₃ ≤ c₀ * q := by rw [dq, mul_add, mul_div_cancel₀ _ hc₀.ne']; linarith
  refine ⟨a * q + b + g, by positivity, fun ρ V A z G hρ hρ1 hV hA hz h1 h2 h3 => ?_⟩
  have p1 : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ hρ1
  have p6 : ρ ^ 6 ≤ ρ ^ 5 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
  have p7 : ρ ^ 7 ≤ ρ ^ 5 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
  have p3 : ρ ^ 3 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
  have p64 : ρ ^ 6 ≤ ρ ^ 4 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
  have p74 : ρ ^ 7 ≤ ρ ^ 4 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
  -- first bound of `G`
  have g1 : G ≤ a * ρ ^ 3 * V * z + b * ρ ^ 7 * V ^ 2 + g * ρ ^ 6 * V ^ 2 := by
    have e1 : A * ((C * (Y * ρ ^ 2) * z + C * ρ ^ 6 * V) + K * ρ ^ 4 * A) ≤ (κ * ρ * V) * ((C * (Y * ρ ^ 2) * z + C * ρ ^ 6 * V) + K * ρ ^ 4 * (κ * ρ * V)) :=
      mul_le_mul h1 (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity))) (by positivity) (by positivity)
    refine h2.trans ((mul_le_mul_of_nonneg_left e1 hN).trans (le_of_eq ?_))
    rw [da, db, dg]; ring
  have hw : 0 ≤ ρ ^ 2 * V := by positivity
  have z1 : z ≤ q * (ρ ^ 2 * V) := by
    by_contra hc
    push Not at hc
    have z2 : ρ ^ 2 * V ≤ z := by nlinarith
    have z0 : 0 < z := lt_of_le_of_lt (by positivity) hc
    have r1 : a * ρ ^ 3 * V * z ≤ a * (ρ ^ 2 * V * z) := by
      have := mul_le_mul_of_nonneg_left p3 (show 0 ≤ a * (V * z) by positivity)
      linarith
    have r0 : ρ ^ 4 * V ^ 2 ≤ ρ ^ 2 * V * z := by
      have := mul_le_mul_of_nonneg_left z2 hw
      linarith [show ρ ^ 2 * V * (ρ ^ 2 * V) = ρ ^ 4 * V ^ 2 by ring]
    have r2 : b * ρ ^ 7 * V ^ 2 ≤ b * (ρ ^ 2 * V * z) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p74 (sq_nonneg V)) hb
      linarith [mul_le_mul_of_nonneg_left r0 hb]
    have r3 : g * ρ ^ 6 * V ^ 2 ≤ g * (ρ ^ 2 * V * z) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p64 (sq_nonneg V)) hg
      linarith [mul_le_mul_of_nonneg_left r0 hg]
    have r4 : X * ρ ^ 4 * V ^ 2 ≤ X * (ρ ^ 2 * V * z) := by linarith [mul_le_mul_of_nonneg_left r0 hX]
    have r5 : C₃ * ρ ^ 6 * V ^ 2 ≤ C₃ * (ρ ^ 2 * V * z) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p64 (sq_nonneg V)) hC₃
      linarith [mul_le_mul_of_nonneg_left r0 hC₃]
    have r6 : c₀ * z ^ 2 ≤ (a + b + g + X + C₃) * (ρ ^ 2 * V * z) := by linarith
    have r7 : (a + b + g + X + C₃) * (ρ ^ 2 * V * z) ≤ c₀ * q * (ρ ^ 2 * V * z) := mul_le_mul_of_nonneg_right hq2 (by positivity)
    have r8 : c₀ * z * (q * (ρ ^ 2 * V)) < c₀ * z * z := mul_lt_mul_of_pos_left hc (by positivity)
    linarith [show c₀ * q * (ρ ^ 2 * V * z) = c₀ * z * (q * (ρ ^ 2 * V)) by ring, show c₀ * z ^ 2 = c₀ * z * z by ring]
  have s1 := mul_le_mul_of_nonneg_left z1 (show 0 ≤ a * ρ ^ 3 * V by positivity)
  have s2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p7 (sq_nonneg V)) hb
  have s3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p6 (sq_nonneg V)) hg
  linarith [show a * ρ ^ 3 * V * (q * (ρ ^ 2 * V)) = a * q * ρ ^ 5 * V ^ 2 by ring]

end PairingMeasurements.Spec
