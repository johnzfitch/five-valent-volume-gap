/-
The slice `j₁ = 2`, middle range: runs of the box checker, in the kernel.
-/
import VolumeGap.EqualWeightsBoxKernel

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem midD_72 {v : ℕ} (h : 72 ≤ v) (h' : v ≤ 77) : MidD v :=
  ⟨72, 77, 10, 3, 6, 5, 10, 6, 12, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midD_78 {v : ℕ} (h : 78 ≤ v) (h' : v ≤ 86) : MidD v :=
  ⟨78, 86, 10, 3, 6, 5, 10, 6, 12, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midD_87 {v : ℕ} (h : 87 ≤ v) (h' : v ≤ 99) : MidD v :=
  ⟨87, 99, 10, 3, 6, 5, 10, 6, 13, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midD_100 {v : ℕ} (h : 100 ≤ v) (h' : v ≤ 129) : MidD v :=
  ⟨100, 129, 10, 3, 6, 5, 11, 6, 14, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end VolumeGap
