/-
The slices `j₁ = 3/2` and `j₁ = 2`, middle range: the runs of the box checker, collected.
-/
import VolumeGap.EqualWeightsBoxKernelT1
import VolumeGap.EqualWeightsBoxKernelT2
import VolumeGap.EqualWeightsBoxKernelT3
import VolumeGap.EqualWeightsBoxKernelT4
import VolumeGap.EqualWeightsBoxKernelT5
import VolumeGap.EqualWeightsBoxKernelD1
import VolumeGap.EqualWeightsBoxKernelD2
import VolumeGap.EqualWeightsBoxKernelD3
import VolumeGap.EqualWeightsBoxKernelD4
import VolumeGap.EqualWeightsBoxKernelD5

namespace VolumeGap

theorem midT_all {v : ℕ} (h : 72 ≤ v) (h' : v ≤ 3997) : MidT v := by
  by_cases h78 : v < 78
  · exact midT_72 (by omega) (by omega)
  by_cases h87 : v < 87
  · exact midT_78 (by omega) (by omega)
  by_cases h100 : v < 100
  · exact midT_87 (by omega) (by omega)
  by_cases h130 : v < 130
  · exact midT_100 (by omega) (by omega)
  by_cases h180 : v < 180
  · exact midT_130 (by omega) (by omega)
  by_cases h260 : v < 260
  · exact midT_180 (by omega) (by omega)
  by_cases h400 : v < 400
  · exact midT_260 (by omega) (by omega)
  by_cases h600 : v < 600
  · exact midT_400 (by omega) (by omega)
  by_cases h900 : v < 900
  · exact midT_600 (by omega) (by omega)
  by_cases h1300 : v < 1300
  · exact midT_900 (by omega) (by omega)
  by_cases h1900 : v < 1900
  · exact midT_1300 (by omega) (by omega)
  by_cases h2800 : v < 2800
  · exact midT_1900 (by omega) (by omega)
  exact midT_2800 (by omega) (by omega)

theorem midD_all {v : ℕ} (h : 72 ≤ v) (h' : v ≤ 3997) : MidD v := by
  by_cases h78 : v < 78
  · exact midD_72 (by omega) (by omega)
  by_cases h87 : v < 87
  · exact midD_78 (by omega) (by omega)
  by_cases h100 : v < 100
  · exact midD_87 (by omega) (by omega)
  by_cases h130 : v < 130
  · exact midD_100 (by omega) (by omega)
  by_cases h180 : v < 180
  · exact midD_130 (by omega) (by omega)
  by_cases h260 : v < 260
  · exact midD_180 (by omega) (by omega)
  by_cases h400 : v < 400
  · exact midD_260 (by omega) (by omega)
  by_cases h600 : v < 600
  · exact midD_400 (by omega) (by omega)
  by_cases h900 : v < 900
  · exact midD_600 (by omega) (by omega)
  by_cases h1300 : v < 1300
  · exact midD_900 (by omega) (by omega)
  by_cases h1900 : v < 1900
  · exact midD_1300 (by omega) (by omega)
  by_cases h2800 : v < 2800
  · exact midD_1900 (by omega) (by omega)
  exact midD_2800 (by omega) (by omega)

end VolumeGap
