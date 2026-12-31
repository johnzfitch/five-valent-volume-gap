/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 18.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k18_1 : block 17 6 0 11 2 33 6 = true := by decide +kernel
theorem k18_2 : block 17 6 0 13 2 13 6 = true := by decide +kernel
theorem k18_3 : block 17 6 0 13 2 19 3 = true := by decide +kernel
theorem k18_4 : block 17 6 0 13 2 22 3 = true := by decide +kernel
theorem k18_5 : block 17 6 0 13 2 25 3 = true := by decide +kernel
theorem k18_6 : block 17 6 0 13 2 28 4 = true := by decide +kernel
theorem k18_7 : block 17 6 0 13 2 32 7 = true := by decide +kernel
theorem k18_8 : block 17 6 0 15 2 15 5 = true := by decide +kernel
theorem k18_9 : block 17 6 0 15 2 20 3 = true := by decide +kernel
theorem k18_10 : block 17 6 0 15 2 23 3 = true := by decide +kernel
theorem k18_11 : block 17 6 0 15 2 26 3 = true := by decide +kernel
theorem k18_12 : block 17 6 0 15 2 29 4 = true := by decide +kernel
theorem k18_13 : block 17 6 0 15 2 33 6 = true := by decide +kernel
theorem k18_14 : block 17 6 0 17 2 17 5 = true := by decide +kernel
theorem k18_15 : block 17 6 0 17 2 22 3 = true := by decide +kernel
theorem k18_16 : block 17 6 0 17 2 25 3 = true := by decide +kernel
theorem k18_17 : block 17 6 0 17 2 28 4 = true := by decide +kernel
theorem k18_18 : block 17 6 0 17 2 32 7 = true := by decide +kernel
theorem k18_19 : block 17 6 0 19 2 19 5 = true := by decide +kernel
theorem k18_20 : block 17 6 0 19 2 24 3 = true := by decide +kernel
theorem k18_21 : block 17 6 0 19 2 27 4 = true := by decide +kernel
theorem k18_22 : block 17 6 0 19 2 31 6 = true := by decide +kernel
theorem k18_23 : block 17 6 0 19 2 37 2 = true := by decide +kernel
theorem k18_24 : block 17 6 0 21 2 21 5 = true := by decide +kernel
theorem k18_25 : block 17 6 0 21 2 26 4 = true := by decide +kernel

/-- The blocks of `S = 17` in this part. -/
def l18_17 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 11, 2, 33, 6), (0, 13, 2, 13, 6), (0, 13, 2, 19, 3), (0, 13, 2, 22, 3), (0, 13, 2, 25, 3), (0, 13, 2, 28, 4),
   (0, 13, 2, 32, 7), (0, 15, 2, 15, 5), (0, 15, 2, 20, 3), (0, 15, 2, 23, 3), (0, 15, 2, 26, 3), (0, 15, 2, 29, 4),
   (0, 15, 2, 33, 6), (0, 17, 2, 17, 5), (0, 17, 2, 22, 3), (0, 17, 2, 25, 3), (0, 17, 2, 28, 4), (0, 17, 2, 32, 7),
   (0, 19, 2, 19, 5), (0, 19, 2, 24, 3), (0, 19, 2, 27, 4), (0, 19, 2, 31, 6), (0, 19, 2, 37, 2), (0, 21, 2, 21, 5),
   (0, 21, 2, 26, 4)]

theorem o18_17 : Ok 17 6 l18_17 :=
  .cons k18_1 <| .cons k18_2 <| .cons k18_3 <| .cons k18_4 <| .cons k18_5 <| .cons k18_6 <| .cons k18_7 <|
  .cons k18_8 <| .cons k18_9 <| .cons k18_10 <| .cons k18_11 <| .cons k18_12 <| .cons k18_13 <| .cons k18_14 <|
  .cons k18_15 <| .cons k18_16 <| .cons k18_17 <| .cons k18_18 <| .cons k18_19 <| .cons k18_20 <| .cons k18_21 <|
  .cons k18_22 <| .cons k18_23 <| .cons k18_24 <| .cons k18_25 <| .nil

end VolumeGap.SmallRange
