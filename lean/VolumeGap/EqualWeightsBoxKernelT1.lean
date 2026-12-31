/-
The slice `j₁ = 3/2`, middle range: runs of the box checker, in the kernel.
-/
import VolumeGap.EqualWeightsBoxKernel

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem midT_72 {v : ℕ} (h : 72 ≤ v) (h' : v ≤ 77) : MidT v :=
  ⟨72, 77, 11, 3, 6, 5, 9, 4, 10, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midT_78 {v : ℕ} (h : 78 ≤ v) (h' : v ≤ 86) : MidT v :=
  ⟨78, 86, 11, 3, 6, 5, 9, 4, 9, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midT_87 {v : ℕ} (h : 87 ≤ v) (h' : v ≤ 99) : MidT v :=
  ⟨87, 99, 11, 3, 6, 5, 9, 4, 9, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midT_100 {v : ℕ} (h : 100 ≤ v) (h' : v ≤ 129) : MidT v :=
  ⟨100, 129, 11, 3, 6, 5, 9, 4, 10, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midT_130 {v : ℕ} (h : 130 ≤ v) (h' : v ≤ 179) : MidT v :=
  ⟨130, 179, 10, 3, 6, 5, 9, 4, 11, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem midT_180 {v : ℕ} (h : 180 ≤ v) (h' : v ≤ 259) : MidT v :=
  ⟨180, 259, 10, 3, 7, 5, 10, 4, 13, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end VolumeGap
