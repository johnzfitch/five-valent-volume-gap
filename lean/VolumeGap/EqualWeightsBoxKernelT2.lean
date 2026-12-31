/-
The slice `j₁ = 3/2`, middle range: runs of the box checker, in the kernel.
-/
import VolumeGap.EqualWeightsBoxKernel

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem midT_260 {v : ℕ} (h : 260 ≤ v) (h' : v ≤ 399) : MidT v :=
  ⟨260, 399, 10, 4, 8, 5, 12, 4, 16, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midT_400 {v : ℕ} (h : 400 ≤ v) (h' : v ≤ 599) : MidT v :=
  ⟨400, 599, 9, 4, 8, 5, 12, 4, 17, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midT_600 {v : ℕ} (h : 600 ≤ v) (h' : v ≤ 899) : MidT v :=
  ⟨600, 899, 9, 4, 10, 5, 14, 4, 21, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end VolumeGap
