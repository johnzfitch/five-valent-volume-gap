/-
The slice `j₁ = 3/2`, middle range: runs of the box checker, in the kernel.
-/
import VolumeGap.EqualWeightsBoxKernel

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem midT_1900 {v : ℕ} (h : 1900 ≤ v) (h' : v ≤ 2799) : MidT v :=
  ⟨1900, 2799, 8, 5, 12, 5, 19, 4, 37, by norm_num, h, h', by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end VolumeGap
