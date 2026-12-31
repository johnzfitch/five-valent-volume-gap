/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 2.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k2_1 : block 7 4 0 13 4 13 9 = true := by decide +kernel
theorem k2_2 : block 7 4 0 13 4 22 6 = true := by decide +kernel
theorem k2_3 : block 7 4 0 13 4 28 11 = true := by decide +kernel
theorem k2_4 : block 7 4 0 17 3 17 10 = true := by decide +kernel
theorem k2_5 : block 7 4 0 17 3 27 12 = true := by decide +kernel
theorem k2_6 : block 7 4 0 20 4 20 9 = true := by decide +kernel
theorem k2_7 : block 7 4 0 20 4 29 10 = true := by decide +kernel
theorem k2_8 : block 7 4 0 24 4 24 15 = true := by decide +kernel
theorem k2_9 : block 7 4 0 28 11 28 11 = true := by decide +kernel
theorem k2_10 : block 7 4 1 2 9 2 16 = true := by decide +kernel
theorem k2_11 : block 7 4 1 2 9 18 21 = true := by decide +kernel
theorem k2_12 : block 7 4 1 11 7 11 10 = true := by decide +kernel
theorem k2_13 : block 7 4 1 11 7 21 18 = true := by decide +kernel
theorem k2_14 : block 7 4 1 18 5 18 21 = true := by decide +kernel
theorem k2_15 : block 7 4 1 23 16 23 16 = true := by decide +kernel

/-- The blocks of `S = 7` in this part. -/
def l2_7 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 13, 4, 13, 9), (0, 13, 4, 22, 6), (0, 13, 4, 28, 11), (0, 17, 3, 17, 10), (0, 17, 3, 27, 12),
   (0, 20, 4, 20, 9), (0, 20, 4, 29, 10), (0, 24, 4, 24, 15), (0, 28, 11, 28, 11), (1, 2, 9, 2, 16),
   (1, 2, 9, 18, 21), (1, 11, 7, 11, 10), (1, 11, 7, 21, 18), (1, 18, 5, 18, 21), (1, 23, 16, 23, 16)]

theorem o2_7 : Ok 7 4 l2_7 :=
  .cons k2_1 <| .cons k2_2 <| .cons k2_3 <| .cons k2_4 <| .cons k2_5 <| .cons k2_6 <| .cons k2_7 <| .cons k2_8 <|
  .cons k2_9 <| .cons k2_10 <| .cons k2_11 <| .cons k2_12 <| .cons k2_13 <| .cons k2_14 <| .cons k2_15 <| .nil

end VolumeGap.SmallRange
