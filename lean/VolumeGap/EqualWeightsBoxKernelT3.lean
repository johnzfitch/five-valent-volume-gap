/-
The slice `j₁ = 3/2`, middle range: runs of the box checker, in the kernel.
-/
import VolumeGap.EqualWeightsBoxKernel

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem midT_900 {v : ℕ} (h : 900 ≤ v) (h' : v ≤ 1299) : MidT v :=
  ⟨900, 1299, 8, 4, 10, 5, 16, 4, 25, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midT_1300 {v : ℕ} (h : 1300 ≤ v) (h' : v ≤ 1899) : MidT v :=
  ⟨1300, 1899, 8, 5, 12, 5, 16, 4, 31, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end VolumeGap
