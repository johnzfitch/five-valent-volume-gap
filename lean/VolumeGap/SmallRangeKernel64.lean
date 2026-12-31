/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 64.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k64_1 : block 33 8 0 8 3 32 2 = true := by decide +kernel
theorem k64_2 : block 33 8 0 8 3 34 5 = true := by decide +kernel
theorem k64_3 : block 33 8 0 11 2 11 10 = true := by decide +kernel
theorem k64_4 : block 33 8 0 11 2 21 4 = true := by decide +kernel
theorem k64_5 : block 33 8 0 11 2 25 2 = true := by decide +kernel
theorem k64_6 : block 33 8 0 11 2 27 1 = true := by decide +kernel
theorem k64_7 : block 33 8 0 11 2 28 2 = true := by decide +kernel
theorem k64_8 : block 33 8 0 11 2 30 3 = true := by decide +kernel
theorem k64_9 : block 33 8 0 11 2 33 4 = true := by decide +kernel
theorem k64_10 : block 33 8 0 11 2 37 2 = true := by decide +kernel
theorem k64_11 : block 33 8 0 13 2 13 9 = true := by decide +kernel
theorem k64_12 : block 33 8 0 13 2 22 3 = true := by decide +kernel
theorem k64_13 : block 33 8 0 13 2 25 2 = true := by decide +kernel
theorem k64_14 : block 33 8 0 13 2 27 2 = true := by decide +kernel
theorem k64_15 : block 33 8 0 13 2 29 2 = true := by decide +kernel
theorem k64_16 : block 33 8 0 13 2 31 2 = true := by decide +kernel
theorem k64_17 : block 33 8 0 13 2 33 3 = true := by decide +kernel
theorem k64_18 : block 33 8 0 13 2 36 3 = true := by decide +kernel
theorem k64_19 : block 33 8 0 15 2 15 7 = true := by decide +kernel
theorem k64_20 : block 33 8 0 15 2 22 2 = true := by decide +kernel
theorem k64_21 : block 33 8 0 15 2 24 2 = true := by decide +kernel
theorem k64_22 : block 33 8 0 15 2 26 2 = true := by decide +kernel
theorem k64_23 : block 33 8 0 15 2 28 2 = true := by decide +kernel
theorem k64_24 : block 33 8 0 15 2 30 2 = true := by decide +kernel
theorem k64_25 : block 33 8 0 15 2 32 2 = true := by decide +kernel
theorem k64_26 : block 33 8 0 15 2 34 5 = true := by decide +kernel
theorem k64_27 : block 33 8 0 17 1 17 7 = true := by decide +kernel
theorem k64_28 : block 33 8 0 17 1 24 4 = true := by decide +kernel

/-- The blocks of `S = 33` in this part. -/
def l64_33 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 8, 3, 32, 2), (0, 8, 3, 34, 5), (0, 11, 2, 11, 10), (0, 11, 2, 21, 4), (0, 11, 2, 25, 2), (0, 11, 2, 27, 1),
   (0, 11, 2, 28, 2), (0, 11, 2, 30, 3), (0, 11, 2, 33, 4), (0, 11, 2, 37, 2), (0, 13, 2, 13, 9), (0, 13, 2, 22, 3),
   (0, 13, 2, 25, 2), (0, 13, 2, 27, 2), (0, 13, 2, 29, 2), (0, 13, 2, 31, 2), (0, 13, 2, 33, 3), (0, 13, 2, 36, 3),
   (0, 15, 2, 15, 7), (0, 15, 2, 22, 2), (0, 15, 2, 24, 2), (0, 15, 2, 26, 2), (0, 15, 2, 28, 2), (0, 15, 2, 30, 2),
   (0, 15, 2, 32, 2), (0, 15, 2, 34, 5), (0, 17, 1, 17, 7), (0, 17, 1, 24, 4)]

theorem o64_33 : Ok 33 8 l64_33 :=
  .cons k64_1 <| .cons k64_2 <| .cons k64_3 <| .cons k64_4 <| .cons k64_5 <| .cons k64_6 <| .cons k64_7 <|
  .cons k64_8 <| .cons k64_9 <| .cons k64_10 <| .cons k64_11 <| .cons k64_12 <| .cons k64_13 <| .cons k64_14 <|
  .cons k64_15 <| .cons k64_16 <| .cons k64_17 <| .cons k64_18 <| .cons k64_19 <| .cons k64_20 <| .cons k64_21 <|
  .cons k64_22 <| .cons k64_23 <| .cons k64_24 <| .cons k64_25 <| .cons k64_26 <| .cons k64_27 <| .cons k64_28 <|
  .nil

end VolumeGap.SmallRange
