/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 16.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k16_1 : block 16 6 0 2 5 28 11 = true := by decide +kernel
theorem k16_2 : block 16 6 0 7 4 7 14 = true := by decide +kernel
theorem k16_3 : block 16 6 0 7 4 21 6 = true := by decide +kernel
theorem k16_4 : block 16 6 0 7 4 27 6 = true := by decide +kernel
theorem k16_5 : block 16 6 0 7 4 33 6 = true := by decide +kernel
theorem k16_6 : block 16 6 0 11 4 11 11 = true := by decide +kernel
theorem k16_7 : block 16 6 0 11 4 22 5 = true := by decide +kernel
theorem k16_8 : block 16 6 0 11 4 27 5 = true := by decide +kernel
theorem k16_9 : block 16 6 0 11 4 32 7 = true := by decide +kernel
theorem k16_10 : block 16 6 0 15 3 15 11 = true := by decide +kernel
theorem k16_11 : block 16 6 0 15 3 26 7 = true := by decide +kernel
theorem k16_12 : block 16 6 0 15 3 33 6 = true := by decide +kernel
theorem k16_13 : block 16 6 0 18 4 18 9 = true := by decide +kernel
theorem k16_14 : block 16 6 0 18 4 27 5 = true := by decide +kernel
theorem k16_15 : block 16 6 0 18 4 32 7 = true := by decide +kernel
theorem k16_16 : block 16 6 0 22 4 22 10 = true := by decide +kernel
theorem k16_17 : block 16 6 0 22 4 32 7 = true := by decide +kernel
theorem k16_18 : block 16 6 0 26 4 26 13 = true := by decide +kernel
theorem k16_19 : block 16 6 0 30 9 30 9 = true := by decide +kernel

/-- The blocks of `S = 16` in this part. -/
def l16_16 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 5, 28, 11), (0, 7, 4, 7, 14), (0, 7, 4, 21, 6), (0, 7, 4, 27, 6), (0, 7, 4, 33, 6), (0, 11, 4, 11, 11),
   (0, 11, 4, 22, 5), (0, 11, 4, 27, 5), (0, 11, 4, 32, 7), (0, 15, 3, 15, 11), (0, 15, 3, 26, 7),
   (0, 15, 3, 33, 6), (0, 18, 4, 18, 9), (0, 18, 4, 27, 5), (0, 18, 4, 32, 7), (0, 22, 4, 22, 10),
   (0, 22, 4, 32, 7), (0, 26, 4, 26, 13), (0, 30, 9, 30, 9)]

theorem o16_16 : Ok 16 6 l16_16 :=
  .cons k16_1 <| .cons k16_2 <| .cons k16_3 <| .cons k16_4 <| .cons k16_5 <| .cons k16_6 <| .cons k16_7 <|
  .cons k16_8 <| .cons k16_9 <| .cons k16_10 <| .cons k16_11 <| .cons k16_12 <| .cons k16_13 <| .cons k16_14 <|
  .cons k16_15 <| .cons k16_16 <| .cons k16_17 <| .cons k16_18 <| .cons k16_19 <| .nil

end VolumeGap.SmallRange
