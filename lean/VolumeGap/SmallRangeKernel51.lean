/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 51.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k51_1 : block 29 8 0 11 2 21 3 = true := by decide +kernel
theorem k51_2 : block 29 8 0 11 2 24 3 = true := by decide +kernel
theorem k51_3 : block 29 8 0 11 2 27 2 = true := by decide +kernel
theorem k51_4 : block 29 8 0 11 2 29 2 = true := by decide +kernel
theorem k51_5 : block 29 8 0 11 2 31 3 = true := by decide +kernel
theorem k51_6 : block 29 8 0 11 2 34 5 = true := by decide +kernel
theorem k51_7 : block 29 8 0 13 2 13 8 = true := by decide +kernel
theorem k51_8 : block 29 8 0 13 2 21 2 = true := by decide +kernel
theorem k51_9 : block 29 8 0 13 2 23 2 = true := by decide +kernel
theorem k51_10 : block 29 8 0 13 2 25 2 = true := by decide +kernel
theorem k51_11 : block 29 8 0 13 2 27 2 = true := by decide +kernel
theorem k51_12 : block 29 8 0 13 2 29 2 = true := by decide +kernel
theorem k51_13 : block 29 8 0 13 2 31 2 = true := by decide +kernel
theorem k51_14 : block 29 8 0 13 2 33 3 = true := by decide +kernel
theorem k51_15 : block 29 8 0 13 2 36 3 = true := by decide +kernel
theorem k51_16 : block 29 8 0 15 2 15 5 = true := by decide +kernel
theorem k51_17 : block 29 8 0 15 2 20 3 = true := by decide +kernel
theorem k51_18 : block 29 8 0 15 2 23 2 = true := by decide +kernel
theorem k51_19 : block 29 8 0 15 2 25 2 = true := by decide +kernel
theorem k51_20 : block 29 8 0 15 2 27 2 = true := by decide +kernel
theorem k51_21 : block 29 8 0 15 2 29 2 = true := by decide +kernel
theorem k51_22 : block 29 8 0 15 2 31 2 = true := by decide +kernel
theorem k51_23 : block 29 8 0 15 2 33 3 = true := by decide +kernel
theorem k51_24 : block 29 8 0 15 2 36 3 = true := by decide +kernel
theorem k51_25 : block 29 8 0 17 1 17 6 = true := by decide +kernel
theorem k51_26 : block 29 8 0 17 1 23 4 = true := by decide +kernel
theorem k51_27 : block 29 8 0 17 1 27 4 = true := by decide +kernel
theorem k51_28 : block 29 8 0 17 1 31 5 = true := by decide +kernel
theorem k51_29 : block 29 8 0 17 1 36 3 = true := by decide +kernel

/-- The blocks of `S = 29` in this part. -/
def l51_29 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 11, 2, 21, 3), (0, 11, 2, 24, 3), (0, 11, 2, 27, 2), (0, 11, 2, 29, 2), (0, 11, 2, 31, 3), (0, 11, 2, 34, 5),
   (0, 13, 2, 13, 8), (0, 13, 2, 21, 2), (0, 13, 2, 23, 2), (0, 13, 2, 25, 2), (0, 13, 2, 27, 2), (0, 13, 2, 29, 2),
   (0, 13, 2, 31, 2), (0, 13, 2, 33, 3), (0, 13, 2, 36, 3), (0, 15, 2, 15, 5), (0, 15, 2, 20, 3), (0, 15, 2, 23, 2),
   (0, 15, 2, 25, 2), (0, 15, 2, 27, 2), (0, 15, 2, 29, 2), (0, 15, 2, 31, 2), (0, 15, 2, 33, 3), (0, 15, 2, 36, 3),
   (0, 17, 1, 17, 6), (0, 17, 1, 23, 4), (0, 17, 1, 27, 4), (0, 17, 1, 31, 5), (0, 17, 1, 36, 3)]

theorem o51_29 : Ok 29 8 l51_29 :=
  .cons k51_1 <| .cons k51_2 <| .cons k51_3 <| .cons k51_4 <| .cons k51_5 <| .cons k51_6 <| .cons k51_7 <|
  .cons k51_8 <| .cons k51_9 <| .cons k51_10 <| .cons k51_11 <| .cons k51_12 <| .cons k51_13 <| .cons k51_14 <|
  .cons k51_15 <| .cons k51_16 <| .cons k51_17 <| .cons k51_18 <| .cons k51_19 <| .cons k51_20 <| .cons k51_21 <|
  .cons k51_22 <| .cons k51_23 <| .cons k51_24 <| .cons k51_25 <| .cons k51_26 <| .cons k51_27 <| .cons k51_28 <|
  .cons k51_29 <| .nil

end VolumeGap.SmallRange
