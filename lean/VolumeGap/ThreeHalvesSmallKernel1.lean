/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.14, second claim: the kernel evaluation of the checker for the smallest
doubled spin `1 ≤ a ≤ 12`.
-/
import VolumeGap.ThreeHalvesSmallCode

namespace VolumeGap

theorem thBlock_1 : thBlock 1 1 40 = true := by decide +kernel
theorem thBlock_2 : thBlock 2 2 39 = true := by decide +kernel
theorem thBlock_3 : thBlock 3 3 38 = true := by decide +kernel
theorem thBlock_4 : thBlock 4 4 37 = true := by decide +kernel
theorem thBlock_5 : thBlock 5 5 36 = true := by decide +kernel
theorem thBlock_6 : thBlock 6 6 35 = true := by decide +kernel
theorem thBlock_7 : thBlock 7 7 34 = true := by decide +kernel
theorem thBlock_8 : thBlock 8 8 33 = true := by decide +kernel
theorem thBlock_9 : thBlock 9 9 32 = true := by decide +kernel
theorem thBlock_10 : thBlock 10 10 31 = true := by decide +kernel
theorem thBlock_11 : thBlock 11 11 30 = true := by decide +kernel
theorem thBlock_12 : thBlock 12 12 29 = true := by decide +kernel

end VolumeGap
