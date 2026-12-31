/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 7.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k7_1 : block 11 5 0 12 3 27 5 = true := by decide +kernel
theorem k7_2 : block 11 5 0 12 3 32 7 = true := by decide +kernel
theorem k7_3 : block 11 5 0 15 2 15 8 = true := by decide +kernel
theorem k7_4 : block 11 5 0 15 2 23 6 = true := by decide +kernel
theorem k7_5 : block 11 5 0 15 2 29 10 = true := by decide +kernel
theorem k7_6 : block 11 5 0 17 3 17 6 = true := by decide +kernel
theorem k7_7 : block 11 5 0 17 3 23 4 = true := by decide +kernel
theorem k7_8 : block 11 5 0 17 3 27 5 = true := by decide +kernel
theorem k7_9 : block 11 5 0 17 3 32 7 = true := by decide +kernel
theorem k7_10 : block 11 5 0 20 3 20 6 = true := by decide +kernel
theorem k7_11 : block 11 5 0 20 3 26 5 = true := by decide +kernel
theorem k7_12 : block 11 5 0 20 3 31 8 = true := by decide +kernel
theorem k7_13 : block 11 5 0 23 3 23 7 = true := by decide +kernel
theorem k7_14 : block 11 5 0 23 3 30 9 = true := by decide +kernel
theorem k7_15 : block 11 5 0 26 2 26 13 = true := by decide +kernel
theorem k7_16 : block 11 5 0 28 7 28 11 = true := by decide +kernel
theorem k7_17 : block 11 5 0 35 4 35 4 = true := by decide +kernel
theorem k7_18 : block 11 5 1 2 7 2 17 = true := by decide +kernel
theorem k7_19 : block 11 5 1 2 7 19 20 = true := by decide +kernel
theorem k7_20 : block 11 5 1 9 5 9 8 = true := by decide +kernel

/-- The blocks of `S = 11` in this part. -/
def l7_11 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 12, 3, 27, 5), (0, 12, 3, 32, 7), (0, 15, 2, 15, 8), (0, 15, 2, 23, 6), (0, 15, 2, 29, 10),
   (0, 17, 3, 17, 6), (0, 17, 3, 23, 4), (0, 17, 3, 27, 5), (0, 17, 3, 32, 7), (0, 20, 3, 20, 6), (0, 20, 3, 26, 5),
   (0, 20, 3, 31, 8), (0, 23, 3, 23, 7), (0, 23, 3, 30, 9), (0, 26, 2, 26, 13), (0, 28, 7, 28, 11),
   (0, 35, 4, 35, 4), (1, 2, 7, 2, 17), (1, 2, 7, 19, 20), (1, 9, 5, 9, 8)]

theorem o7_11 : Ok 11 5 l7_11 :=
  .cons k7_1 <| .cons k7_2 <| .cons k7_3 <| .cons k7_4 <| .cons k7_5 <| .cons k7_6 <| .cons k7_7 <| .cons k7_8 <|
  .cons k7_9 <| .cons k7_10 <| .cons k7_11 <| .cons k7_12 <| .cons k7_13 <| .cons k7_14 <| .cons k7_15 <|
  .cons k7_16 <| .cons k7_17 <| .cons k7_18 <| .cons k7_19 <| .cons k7_20 <| .nil

end VolumeGap.SmallRange
