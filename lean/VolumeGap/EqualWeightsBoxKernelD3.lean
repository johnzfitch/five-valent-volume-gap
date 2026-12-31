/-
The slice `j₁ = 2`, middle range: runs of the box checker, in the kernel.
-/
import VolumeGap.EqualWeightsBoxKernel

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem midD_1300 {v : ℕ} (h : 1300 ≤ v) (h' : v ≤ 1899) : MidD v :=
  ⟨1300, 1899, 8, 5, 12, 4, 19, 6, 51, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midD_1900 {v : ℕ} (h : 1900 ≤ v) (h' : v ≤ 2799) : MidD v :=
  ⟨1900, 2799, 8, 5, 12, 5, 22, 6, 77, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end VolumeGap
