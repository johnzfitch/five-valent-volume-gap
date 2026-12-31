/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 4.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k4_1 : block 9 5 0 9 4 17 5 = true := by decide +kernel
theorem k4_2 : block 9 5 0 9 4 22 4 = true := by decide +kernel
theorem k4_3 : block 9 5 0 9 4 26 5 = true := by decide +kernel
theorem k4_4 : block 9 5 0 9 4 31 8 = true := by decide +kernel
theorem k4_5 : block 9 5 0 13 3 13 8 = true := by decide +kernel
theorem k4_6 : block 9 5 0 13 3 21 5 = true := by decide +kernel
theorem k4_7 : block 9 5 0 13 3 26 6 = true := by decide +kernel
theorem k4_8 : block 9 5 0 13 3 32 7 = true := by decide +kernel
theorem k4_9 : block 9 5 0 16 3 16 7 = true := by decide +kernel
theorem k4_10 : block 9 5 0 16 3 23 6 = true := by decide +kernel
theorem k4_11 : block 9 5 0 16 3 29 10 = true := by decide +kernel
theorem k4_12 : block 9 5 0 19 4 19 7 = true := by decide +kernel
theorem k4_13 : block 9 5 0 19 4 26 5 = true := by decide +kernel
theorem k4_14 : block 9 5 0 19 4 31 8 = true := by decide +kernel
theorem k4_15 : block 9 5 0 23 4 23 8 = true := by decide +kernel
theorem k4_16 : block 9 5 0 23 4 31 8 = true := by decide +kernel
theorem k4_17 : block 9 5 0 27 8 27 12 = true := by decide +kernel
theorem k4_18 : block 9 5 0 35 4 35 4 = true := by decide +kernel
theorem k4_19 : block 9 5 1 2 5 2 37 = true := by decide +kernel

/-- The blocks of `S = 9` in this part. -/
def l4_9 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 9, 4, 17, 5), (0, 9, 4, 22, 4), (0, 9, 4, 26, 5), (0, 9, 4, 31, 8), (0, 13, 3, 13, 8), (0, 13, 3, 21, 5),
   (0, 13, 3, 26, 6), (0, 13, 3, 32, 7), (0, 16, 3, 16, 7), (0, 16, 3, 23, 6), (0, 16, 3, 29, 10),
   (0, 19, 4, 19, 7), (0, 19, 4, 26, 5), (0, 19, 4, 31, 8), (0, 23, 4, 23, 8), (0, 23, 4, 31, 8),
   (0, 27, 8, 27, 12), (0, 35, 4, 35, 4), (1, 2, 5, 2, 37)]

theorem o4_9 : Ok 9 5 l4_9 :=
  .cons k4_1 <| .cons k4_2 <| .cons k4_3 <| .cons k4_4 <| .cons k4_5 <| .cons k4_6 <| .cons k4_7 <| .cons k4_8 <|
  .cons k4_9 <| .cons k4_10 <| .cons k4_11 <| .cons k4_12 <| .cons k4_13 <| .cons k4_14 <| .cons k4_15 <|
  .cons k4_16 <| .cons k4_17 <| .cons k4_18 <| .cons k4_19 <| .nil

end VolumeGap.SmallRange
