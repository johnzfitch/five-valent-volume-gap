/-
The slice `j₁ = 3/2`, middle range: runs of the box checker, in the kernel.
-/
import VolumeGap.EqualWeightsBoxKernel

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem midT_2800 {v : ℕ} (h : 2800 ≤ v) (h' : v ≤ 3997) : MidT v :=
  ⟨2800, 3997, 8, 5, 14, 5, 22, 4, 45, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end VolumeGap
