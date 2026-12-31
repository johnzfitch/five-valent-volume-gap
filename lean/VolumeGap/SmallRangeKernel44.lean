/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 44.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k44_1 : block 27 7 0 5 3 24 3 = true := by decide +kernel
theorem k44_2 : block 27 7 0 5 3 27 1 = true := by decide +kernel
theorem k44_3 : block 27 7 0 5 3 28 2 = true := by decide +kernel
theorem k44_4 : block 27 7 0 5 3 30 2 = true := by decide +kernel
theorem k44_5 : block 27 7 0 5 3 32 2 = true := by decide +kernel
theorem k44_6 : block 27 7 0 5 3 34 5 = true := by decide +kernel
theorem k44_7 : block 27 7 0 8 2 8 9 = true := by decide +kernel
theorem k44_8 : block 27 7 0 8 2 17 4 = true := by decide +kernel
theorem k44_9 : block 27 7 0 8 2 21 4 = true := by decide +kernel
theorem k44_10 : block 27 7 0 8 2 25 3 = true := by decide +kernel
theorem k44_11 : block 27 7 0 8 2 28 3 = true := by decide +kernel
theorem k44_12 : block 27 7 0 8 2 31 2 = true := by decide +kernel
theorem k44_13 : block 27 7 0 8 2 33 3 = true := by decide +kernel
theorem k44_14 : block 27 7 0 8 2 36 3 = true := by decide +kernel
theorem k44_15 : block 27 7 0 10 2 10 10 = true := by decide +kernel
theorem k44_16 : block 27 7 0 10 2 20 2 = true := by decide +kernel
theorem k44_17 : block 27 7 0 10 2 22 2 = true := by decide +kernel
theorem k44_18 : block 27 7 0 10 2 24 3 = true := by decide +kernel
theorem k44_19 : block 27 7 0 10 2 27 1 = true := by decide +kernel
theorem k44_20 : block 27 7 0 10 2 28 2 = true := by decide +kernel
theorem k44_21 : block 27 7 0 10 2 30 3 = true := by decide +kernel
theorem k44_22 : block 27 7 0 10 2 33 6 = true := by decide +kernel
theorem k44_23 : block 27 7 0 12 2 12 8 = true := by decide +kernel
theorem k44_24 : block 27 7 0 12 2 20 3 = true := by decide +kernel
theorem k44_25 : block 27 7 0 12 2 23 2 = true := by decide +kernel
theorem k44_26 : block 27 7 0 12 2 25 2 = true := by decide +kernel
theorem k44_27 : block 27 7 0 12 2 27 2 = true := by decide +kernel
theorem k44_28 : block 27 7 0 12 2 29 2 = true := by decide +kernel
theorem k44_29 : block 27 7 0 12 2 31 3 = true := by decide +kernel
theorem k44_30 : block 27 7 0 12 2 34 5 = true := by decide +kernel

/-- The blocks of `S = 27` in this part. -/
def l44_27 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 5, 3, 24, 3), (0, 5, 3, 27, 1), (0, 5, 3, 28, 2), (0, 5, 3, 30, 2), (0, 5, 3, 32, 2), (0, 5, 3, 34, 5),
   (0, 8, 2, 8, 9), (0, 8, 2, 17, 4), (0, 8, 2, 21, 4), (0, 8, 2, 25, 3), (0, 8, 2, 28, 3), (0, 8, 2, 31, 2),
   (0, 8, 2, 33, 3), (0, 8, 2, 36, 3), (0, 10, 2, 10, 10), (0, 10, 2, 20, 2), (0, 10, 2, 22, 2), (0, 10, 2, 24, 3),
   (0, 10, 2, 27, 1), (0, 10, 2, 28, 2), (0, 10, 2, 30, 3), (0, 10, 2, 33, 6), (0, 12, 2, 12, 8), (0, 12, 2, 20, 3),
   (0, 12, 2, 23, 2), (0, 12, 2, 25, 2), (0, 12, 2, 27, 2), (0, 12, 2, 29, 2), (0, 12, 2, 31, 3), (0, 12, 2, 34, 5)]

theorem o44_27 : Ok 27 7 l44_27 :=
  .cons k44_1 <| .cons k44_2 <| .cons k44_3 <| .cons k44_4 <| .cons k44_5 <| .cons k44_6 <| .cons k44_7 <|
  .cons k44_8 <| .cons k44_9 <| .cons k44_10 <| .cons k44_11 <| .cons k44_12 <| .cons k44_13 <| .cons k44_14 <|
  .cons k44_15 <| .cons k44_16 <| .cons k44_17 <| .cons k44_18 <| .cons k44_19 <| .cons k44_20 <| .cons k44_21 <|
  .cons k44_22 <| .cons k44_23 <| .cons k44_24 <| .cons k44_25 <| .cons k44_26 <| .cons k44_27 <| .cons k44_28 <|
  .cons k44_29 <| .cons k44_30 <| .nil

end VolumeGap.SmallRange
