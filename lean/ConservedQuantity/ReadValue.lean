/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.3: the value `r² - p²` of `𝒬` from the wave in its cluster (`read_core`).
-/
import ConservedQuantity.ReadStep

namespace ConservedQuantity.Read

open Finset VolumeGap HalfStrip Middle Filter

variable {S m dn : ℕ} {lam : ℤ}

theorem act_smul {x y z w : ℕ} (a : ℂ) (F : ℤ × ℤ → ℂ) (p : gridSite S x y z w) : act S x y z w (fun q => a * F q) p = a * act S x y z w F p := by
  unfold act
  have e : ∑ q : gridSite S x y z w, (linksQ S x y z w p q : ℂ) * (a * F q) = a * ∑ q : gridSite S x y z w, (linksQ S x y z w p q : ℂ) * F q := by
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  rw [e]; ring

/-- The size conditions hold for all large `M`. -/
theorem large (c₁ c₂ c₃ c₄ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧ c₁ ≤ Real.log M ∧ c₂ ≤ M ^ (7 / 16 : ℝ) ∧ c₃ * M ^ (7 / 16 : ℝ) ≤ M ∧ c₄ ≤ M ∧
    c₁ * (Real.log M ^ 3 * M ^ (-(1 / 8) : ℝ)) ≤ ε := by
  have h1 := Real.tendsto_log_atTop.eventually_ge_atTop c₁
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 7 / 16 by norm_num)).eventually_ge_atTop c₂
  have h3 := (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 16 by norm_num)).eventually_ge_atTop c₃
  have h4 : Tendsto (fun M : ℝ => c₁ * (Real.log M ^ 3 * M ^ (-(1 / 8) : ℝ))) atTop (nhds 0) := by
    have h5 := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (show (0 : ℝ) < 1 / 8 by norm_num)).tendsto_div_nhds_zero
    have h6 : Tendsto (fun M : ℝ => c₁ * (Real.log M ^ (3 : ℝ) / M ^ (1 / 8 : ℝ))) atTop (nhds (c₁ * 0)) := h5.const_mul c₁
    rw [mul_zero] at h6
    refine h6.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    rw [Real.rpow_neg hM.le, ← div_eq_mul_inv, ← Real.rpow_natCast]; norm_num
  filter_upwards [h1, h2, h3, h4.eventually_le_const hε, eventually_ge_atTop 1, eventually_ge_atTop c₄] with M a1 a2 a3 a4 a5 a6
  refine ⟨a5, a1, a2, ?_, a6, a4⟩
  have h0 : 0 < M := by linarith
  calc c₃ * M ^ (7 / 16 : ℝ) ≤ M ^ (9 / 16 : ℝ) * M ^ (7 / 16 : ℝ) := by gcongr
    _ = M := by rw [← Real.rpow_add h0]; norm_num

/-- The bookkeeping of the constants, against a packet. -/
theorem book_inner {n B τ L Y ω q K₁ K₂ K₃ K₄ c s : ℝ} (hn : 0 ≤ n) (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hL : 1 ≤ L) (h1 : 0 ≤ K₁) (h2 : 0 ≤ K₂) (h3 : 0 ≤ K₃) (h4 : 0 ≤ K₄) (hc : 0 ≤ c)
    (hY : Y = K₃ * B) (hω : ω = K₂ * τ ^ 2) (hq : q = c * (τ ^ 2 * L ^ 3)) (hs : s ≤ Y * (c * τ) + (Y * ω + K₄ * B * τ)) :
    Y * ω + n * (K₁ * (L * τ) * s) + Y * q ≤ B * ((K₃ * K₂ + n * (K₁ * (K₃ * c + K₃ * K₂ + K₄)) + K₃ * c) * (τ ^ 2 * L ^ 3)) := by
  have l1 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have l2 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
  have t2 : τ ^ 2 ≤ τ := by nlinarith
  have hs' : s ≤ B * (K₃ * c + K₃ * K₂ + K₄) * τ := by
    refine hs.trans ?_
    rw [hY, hω]
    have : K₃ * B * (K₂ * τ ^ 2) ≤ K₃ * B * (K₂ * τ) := by gcongr
    linarith
  have a1 : Y * ω ≤ B * (K₃ * K₂ * (τ ^ 2 * L ^ 3)) := by
    rw [hY, hω]
    calc K₃ * B * (K₂ * τ ^ 2) = K₃ * B * K₂ * τ ^ 2 * 1 := by ring
      _ ≤ K₃ * B * K₂ * τ ^ 2 * L ^ 3 := by gcongr
      _ = _ := by ring
  have a2 : n * (K₁ * (L * τ) * s) ≤ B * (n * (K₁ * (K₃ * c + K₃ * K₂ + K₄)) * (τ ^ 2 * L ^ 3)) := by
    calc n * (K₁ * (L * τ) * s) ≤ n * (K₁ * (L ^ 3 * τ) * (B * (K₃ * c + K₃ * K₂ + K₄) * τ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hn
          refine (mul_le_mul_of_nonneg_left hs' (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          gcongr
      _ = _ := by ring
  have a3 : Y * q = B * (K₃ * c * (τ ^ 2 * L ^ 3)) := by rw [hY, hq]; ring
  linarith

/-- The bookkeeping of the constants, in the window. -/
theorem book_window {n τ L ω q K₁ K₂ c : ℝ} (hn : 0 ≤ n) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hL : 1 ≤ L) (h1 : 0 ≤ K₁) (h2 : 0 ≤ K₂) (hc : 0 ≤ c)
    (hω : ω = K₂ * τ ^ 2) (hq : q = c * (τ ^ 2 * L ^ 3)) : ω + n * (K₁ * (L * τ)) + q ≤ (K₂ + n * K₁ + c) * (L ^ 3 * τ) := by
  have l1 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have l2 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
  have t2 : τ ^ 2 ≤ τ := by nlinarith
  have a1 : ω ≤ K₂ * (L ^ 3 * τ) := by
    rw [hω]
    refine mul_le_mul_of_nonneg_left (t2.trans (le_mul_of_one_le_left hτ l1)) h2
  have a2 : n * (K₁ * (L * τ)) ≤ n * K₁ * (L ^ 3 * τ) := by
    rw [mul_assoc]; gcongr
  have a3 : q ≤ c * (L ^ 3 * τ) := by
    rw [hq, mul_comm (L ^ 3)]; gcongr
  linarith

end ConservedQuantity.Read
