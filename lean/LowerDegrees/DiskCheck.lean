/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: **the two certificates**, checked by the kernel.
-/
import LowerDegrees.DiskLower
import LowerDegrees.DiskUpper
import LowerDegrees.DiskKernelUp

namespace LowerDegrees

open Finset

namespace Disk

/-- the trial vector as a function -/
def tQ (j : ℕ) : ℚ := (tTab.getD j 0 : ℚ) / (2 ^ 30 : ℕ)

theorem tTab_sum : ∑ j ∈ range (1280 + 1), tTab.getD j 0 = 2667061175 := by decide +kernel

theorem upper_parts : certV 1280 tQ ≤ 24806 / 10000 ∧ certE 1280 tQ ≤ 1 / 25000 ^ 2 := by
  obtain ⟨h1, h2⟩ := upAll_sound (Tt := 2 ^ 30) (by decide +kernel) (by norm_num) (by norm_num) tTab_sum (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) upperRun
  have e1 : ((2 ^ 36 : ℕ) : ℚ) * (((2 ^ 36 : ℕ) : ℚ) * ((2 ^ 30 : ℕ) : ℚ)) * ((2 ^ 30 : ℕ) : ℚ) = 2 ^ 132 := by norm_num
  have e2 : (((2 ^ 36 : ℕ) : ℚ) * (((2 ^ 36 : ℕ) : ℚ) * ((2 ^ 30 : ℕ) : ℚ))) ^ 2 = 2 ^ 204 := by norm_num
  rw [e1, ← le_div_iff₀ (by norm_num)] at h1
  rw [e2, ← le_div_iff₀ (by norm_num)] at h2
  constructor
  · exact h1.trans (by norm_num)
  · exact h2.trans (by norm_num)

theorem upper_certificate : certUpper 1280 tQ < 2485 / 1000 := by
  obtain ⟨h1, h2⟩ := upper_parts
  have h1 := (Rat.cast_le (K := ℝ)).2 h1
  have h2 := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h1 h2
  have a1 : √(certV 1280 tQ : ℝ) ≤ 1575 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, h1.trans (by norm_num)⟩
  have a2 : √(certE 1280 tQ : ℝ) ≤ 1 / 25000 := Real.sqrt_le_iff.2 ⟨by norm_num, h2.trans (by norm_num)⟩
  have a3 : (17 / 10 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have a4 : 4 * √(certE 1280 tQ : ℝ) / √3 ≤ 4 * (1 / 25000) / (17 / 10) := by gcongr
  have hV : (0 : ℝ) ≤ (certV 1280 tQ : ℝ) := by
    have : 0 ≤ certV 1280 tQ := sum_nonneg fun i _ => sum_nonneg fun l _ => by positivity
    exact_mod_cast this
  have a5 := Real.sq_sqrt hV
  have b1 := Real.sqrt_nonneg (certV 1280 tQ : ℝ)
  unfold certUpper
  set r := √(certV 1280 tQ : ℝ)
  have b2 : 0 ≤ 4 * √(certE 1280 tQ : ℝ) / √3 := by positivity
  set d := 4 * √(certE 1280 tQ : ℝ) / √3
  have c1 : r * d ≤ 1575 / 1000 * (4 * (1 / 25000) / (17 / 10)) := by gcongr
  have c2 : d * d ≤ 4 * (1 / 25000) / (17 / 10) * (4 * (1 / 25000) / (17 / 10)) := by gcongr
  have c3 : (5 : ℝ) / ((1280 : ℕ) : ℝ) = 1 / 256 := by norm_num
  rw [c3]
  nlinarith

end Disk

/-- **The two certificates of Section 8.** -/
theorem diskCertificates : DiskCertificates := ⟨⟨_, Disk.lower_certificate⟩, _, Disk.upper_certificate⟩

/-- **Proposition 8.1**, without hypotheses: `2.471 < ℰ_1 < 2.485`. -/
theorem disk_value_unconditional : 2471 / 1000 < diskMin 1 ∧ diskMin 1 < 2485 / 1000 := disk_value' diskCertificates

end LowerDegrees
