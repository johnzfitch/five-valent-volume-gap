/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 14.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k14_1 : block 15 6 0 13 2 31 8 = true := by decide +kernel
theorem k14_2 : block 15 6 0 15 2 15 6 = true := by decide +kernel
theorem k14_3 : block 15 6 0 15 2 21 4 = true := by decide +kernel
theorem k14_4 : block 15 6 0 15 2 25 4 = true := by decide +kernel
theorem k14_5 : block 15 6 0 15 2 29 5 = true := by decide +kernel
theorem k14_6 : block 15 6 0 15 2 34 5 = true := by decide +kernel
theorem k14_7 : block 15 6 0 17 2 17 5 = true := by decide +kernel
theorem k14_8 : block 15 6 0 17 2 22 4 = true := by decide +kernel
theorem k14_9 : block 15 6 0 17 2 26 4 = true := by decide +kernel
theorem k14_10 : block 15 6 0 17 2 30 6 = true := by decide +kernel
theorem k14_11 : block 15 6 0 17 2 36 3 = true := by decide +kernel
theorem k14_12 : block 15 6 0 19 2 19 6 = true := by decide +kernel
theorem k14_13 : block 15 6 0 19 2 25 4 = true := by decide +kernel
theorem k14_14 : block 15 6 0 19 2 29 5 = true := by decide +kernel
theorem k14_15 : block 15 6 0 19 2 34 5 = true := by decide +kernel
theorem k14_16 : block 15 6 0 21 2 21 6 = true := by decide +kernel
theorem k14_17 : block 15 6 0 21 2 27 5 = true := by decide +kernel
theorem k14_18 : block 15 6 0 21 2 32 7 = true := by decide +kernel
theorem k14_19 : block 15 6 0 23 3 23 5 = true := by decide +kernel
theorem k14_20 : block 15 6 0 23 3 28 4 = true := by decide +kernel
theorem k14_21 : block 15 6 0 23 3 32 7 = true := by decide +kernel
theorem k14_22 : block 15 6 0 26 3 26 6 = true := by decide +kernel
theorem k14_23 : block 15 6 0 26 3 32 7 = true := by decide +kernel
theorem k14_24 : block 15 6 0 29 4 29 10 = true := by decide +kernel
theorem k14_25 : block 15 6 0 33 6 33 6 = true := by decide +kernel

/-- The blocks of `S = 15` in this part. -/
def l14_15 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 13, 2, 31, 8), (0, 15, 2, 15, 6), (0, 15, 2, 21, 4), (0, 15, 2, 25, 4), (0, 15, 2, 29, 5), (0, 15, 2, 34, 5),
   (0, 17, 2, 17, 5), (0, 17, 2, 22, 4), (0, 17, 2, 26, 4), (0, 17, 2, 30, 6), (0, 17, 2, 36, 3), (0, 19, 2, 19, 6),
   (0, 19, 2, 25, 4), (0, 19, 2, 29, 5), (0, 19, 2, 34, 5), (0, 21, 2, 21, 6), (0, 21, 2, 27, 5), (0, 21, 2, 32, 7),
   (0, 23, 3, 23, 5), (0, 23, 3, 28, 4), (0, 23, 3, 32, 7), (0, 26, 3, 26, 6), (0, 26, 3, 32, 7),
   (0, 29, 4, 29, 10), (0, 33, 6, 33, 6)]

theorem o14_15 : Ok 15 6 l14_15 :=
  .cons k14_1 <| .cons k14_2 <| .cons k14_3 <| .cons k14_4 <| .cons k14_5 <| .cons k14_6 <| .cons k14_7 <|
  .cons k14_8 <| .cons k14_9 <| .cons k14_10 <| .cons k14_11 <| .cons k14_12 <| .cons k14_13 <| .cons k14_14 <|
  .cons k14_15 <| .cons k14_16 <| .cons k14_17 <| .cons k14_18 <| .cons k14_19 <| .cons k14_20 <| .cons k14_21 <|
  .cons k14_22 <| .cons k14_23 <| .cons k14_24 <| .cons k14_25 <| .nil

end VolumeGap.SmallRange
