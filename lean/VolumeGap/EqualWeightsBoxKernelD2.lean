/-
The slice `j₁ = 2`, middle range: runs of the box checker, in the kernel.
-/
import VolumeGap.EqualWeightsBoxKernel

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem midD_400 {v : ℕ} (h : 400 ≤ v) (h' : v ≤ 599) : MidD v :=
  ⟨400, 599, 8, 4, 9, 5, 14, 6, 23, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midD_600 {v : ℕ} (h : 600 ≤ v) (h' : v ≤ 899) : MidD v :=
  ⟨600, 899, 8, 4, 10, 5, 16, 6, 35, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midD_900 {v : ℕ} (h : 900 ≤ v) (h' : v ≤ 1299) : MidD v :=
  ⟨900, 1299, 8, 4, 10, 5, 16, 6, 42, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end VolumeGap
