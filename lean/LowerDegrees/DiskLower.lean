/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the lower certificate, `lower_certificate`.
-/
import LowerDegrees.DiskLow
import LowerDegrees.DiskKernelLow1
import LowerDegrees.DiskKernelLow2
import LowerDegrees.DiskKernelLow3

namespace LowerDegrees.Disk

open Finset

/-- the dual vector as a function -/
def yQ (j : ℕ) : ℚ := (yTab.getD j 0 : ℚ) / (2 ^ 32 : ℕ)

theorem yTab_sum : ∑ j ∈ range (192 + 1), yTab.getD j 0 = 10620651981 := by decide +kernel

theorem piece {n i c : ℕ} (hn : n ≤ i + 1) (h : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 n i c = true) :
    ∑ r ∈ Ico (i + 1 - n) (i + 1), rowQ 192 yQ r ≤ c / 2 ^ 152 := by
  have h1 := lowPiece_sound (T := 2 ^ 32) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by rw [yTab_sum]; norm_num) hn h
  rw [← sum_mul] at h1
  have h2 : (((2 ^ 44 : ℕ) : ℚ) * ((2 ^ 32 : ℕ) : ℚ)) ^ 2 = 2 ^ 152 := by norm_num
  rw [h2] at h1
  rw [le_div_iff₀ (by norm_num)]
  exact h1

theorem lower_certificate : 2471 / 1000 < certLower 192 8192 yQ := by
  have hp := lowPen_sound (T := 2 ^ 32) (by norm_num) (by decide +kernel) (by norm_num)
    (by rw [yTab_sum]; norm_num) lowLast
  have hp : ∑ l ∈ range (192 + 1), (∑ j ∈ range (192 - l + 1), certD j * |yQ (j + l)|) ^ 2 ≤
      119452920963266578460410892148070417283901531954 / 2 ^ 152 := by
    have h2 : (((2 ^ 44 : ℕ) : ℚ) * ((2 ^ 32 : ℕ) : ℚ)) ^ 2 = 2 ^ 152 := by norm_num
    rw [h2, ← le_div_iff₀ (by norm_num)] at hp
    exact_mod_cast hp
  have hy : ∑ j ∈ range (192 + 1), yQ j = 10620651981 / 2 ^ 32 := by
    unfold yQ
    rw [← sum_div, ← Nat.cast_sum, yTab_sum]; norm_num
  have hr : ∑ i ∈ range (8192 + 1), rowQ 192 yQ i ≤ 14117267946462246907156064172940555769653211358 / 2 ^ 152 := by
    rw [range_eq_Ico]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 8192) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 7680) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 7168) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 6656) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 6144) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 5632) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 5120) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 4608) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 4096) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 3584) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 3072) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 2560) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 2048) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 1536) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 1024) (by norm_num)]
    rw [← sum_Ico_consecutive _ (Nat.zero_le 512) (by norm_num)]
    have h1 := piece (by norm_num) low1
    have h2 := piece (by norm_num) low2
    have h3 := piece (by norm_num) low3
    have h4 := piece (by norm_num) low4
    have h5 := piece (by norm_num) low5
    have h6 := piece (by norm_num) low6
    have h7 := piece (by norm_num) low7
    have h8 := piece (by norm_num) low8
    have h9 := piece (by norm_num) low9
    have h10 := piece (by norm_num) low10
    have h11 := piece (by norm_num) low11
    have h12 := piece (by norm_num) low12
    have h13 := piece (by norm_num) low13
    have h14 := piece (by norm_num) low14
    have h15 := piece (by norm_num) low15
    have h16 := piece (by norm_num) low16
    have h17 := piece (by norm_num) low17
    norm_num only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 ⊢
    linarith
  unfold certLower
  rw [hy]
  change _ < _ - ∑ i ∈ range (8192 + 1), rowQ 192 yQ i - _
  have h2 := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℚ) ≤ 2 / (3 * (((8192 : ℕ) : ℚ) + 2)))
  refine lt_of_lt_of_le ?_ (sub_le_sub (sub_le_sub_left hr _) h2)
  norm_num

end LowerDegrees.Disk
