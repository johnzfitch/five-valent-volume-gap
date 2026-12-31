/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 61.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k61_1 : block 32 8 0 2 4 19 5 = true := by decide +kernel
theorem k61_2 : block 32 8 0 2 4 24 4 = true := by decide +kernel
theorem k61_3 : block 32 8 0 2 4 28 5 = true := by decide +kernel
theorem k61_4 : block 32 8 0 2 4 33 6 = true := by decide +kernel
theorem k61_5 : block 32 8 0 6 3 6 12 = true := by decide +kernel
theorem k61_6 : block 32 8 0 6 3 18 4 = true := by decide +kernel
theorem k61_7 : block 32 8 0 6 3 22 3 = true := by decide +kernel
theorem k61_8 : block 32 8 0 6 3 25 3 = true := by decide +kernel
theorem k61_9 : block 32 8 0 6 3 28 3 = true := by decide +kernel
theorem k61_10 : block 32 8 0 6 3 31 5 = true := by decide +kernel
theorem k61_11 : block 32 8 0 6 3 36 3 = true := by decide +kernel
theorem k61_12 : block 32 8 0 9 2 9 11 = true := by decide +kernel
theorem k61_13 : block 32 8 0 9 2 20 5 = true := by decide +kernel
theorem k61_14 : block 32 8 0 9 2 25 4 = true := by decide +kernel
theorem k61_15 : block 32 8 0 9 2 29 5 = true := by decide +kernel
theorem k61_16 : block 32 8 0 9 2 34 5 = true := by decide +kernel
theorem k61_17 : block 32 8 0 11 2 11 10 = true := by decide +kernel
theorem k61_18 : block 32 8 0 11 2 21 4 = true := by decide +kernel
theorem k61_19 : block 32 8 0 11 2 25 4 = true := by decide +kernel
theorem k61_20 : block 32 8 0 11 2 29 4 = true := by decide +kernel
theorem k61_21 : block 32 8 0 11 2 33 6 = true := by decide +kernel

/-- The blocks of `S = 32` in this part. -/
def l61_32 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 19, 5), (0, 2, 4, 24, 4), (0, 2, 4, 28, 5), (0, 2, 4, 33, 6), (0, 6, 3, 6, 12), (0, 6, 3, 18, 4),
   (0, 6, 3, 22, 3), (0, 6, 3, 25, 3), (0, 6, 3, 28, 3), (0, 6, 3, 31, 5), (0, 6, 3, 36, 3), (0, 9, 2, 9, 11),
   (0, 9, 2, 20, 5), (0, 9, 2, 25, 4), (0, 9, 2, 29, 5), (0, 9, 2, 34, 5), (0, 11, 2, 11, 10), (0, 11, 2, 21, 4),
   (0, 11, 2, 25, 4), (0, 11, 2, 29, 4), (0, 11, 2, 33, 6)]

theorem o61_32 : Ok 32 8 l61_32 :=
  .cons k61_1 <| .cons k61_2 <| .cons k61_3 <| .cons k61_4 <| .cons k61_5 <| .cons k61_6 <| .cons k61_7 <|
  .cons k61_8 <| .cons k61_9 <| .cons k61_10 <| .cons k61_11 <| .cons k61_12 <| .cons k61_13 <| .cons k61_14 <|
  .cons k61_15 <| .cons k61_16 <| .cons k61_17 <| .cons k61_18 <| .cons k61_19 <| .cons k61_20 <| .cons k61_21 <| .nil

end VolumeGap.SmallRange
