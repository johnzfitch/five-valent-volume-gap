/-
The slice `j₁ = 2`, middle range: runs of the box checker, in the kernel.
-/
import VolumeGap.EqualWeightsBoxKernel

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem midD_2800 {v : ℕ} (h : 2800 ≤ v) (h' : v ≤ 3997) : MidD v :=
  ⟨2800, 3997, 8, 5, 14, 5, 25, 6, 94, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end VolumeGap
