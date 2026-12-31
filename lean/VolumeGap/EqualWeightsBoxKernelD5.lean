/-
The slice `j₁ = 2`, middle range: runs of the box checker, in the kernel.
-/
import VolumeGap.EqualWeightsBoxKernel

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem midD_130 {v : ℕ} (h : 130 ≤ v) (h' : v ≤ 179) : MidD v :=
  ⟨130, 179, 9, 3, 7, 5, 11, 6, 16, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midD_180 {v : ℕ} (h : 180 ≤ v) (h' : v ≤ 259) : MidD v :=
  ⟨180, 259, 9, 3, 7, 5, 12, 6, 19, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midD_260 {v : ℕ} (h : 260 ≤ v) (h' : v ≤ 399) : MidD v :=
  ⟨260, 399, 8, 3, 8, 5, 12, 6, 23, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end VolumeGap
