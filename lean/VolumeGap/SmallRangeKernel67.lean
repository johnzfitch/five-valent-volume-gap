/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 67.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k67_1 : block 33 8 1 19 2 24 4 = true := by decide +kernel
theorem k67_2 : block 33 8 1 19 2 28 11 = true := by decide +kernel
theorem k67_3 : block 33 8 1 21 2 21 4 = true := by decide +kernel
theorem k67_4 : block 33 8 1 21 2 25 4 = true := by decide +kernel
theorem k67_5 : block 33 8 1 21 2 29 10 = true := by decide +kernel
theorem k67_6 : block 33 8 1 23 2 23 4 = true := by decide +kernel
theorem k67_7 : block 33 8 1 23 2 27 5 = true := by decide +kernel
theorem k67_8 : block 33 8 1 23 2 32 7 = true := by decide +kernel
theorem k67_9 : block 33 8 1 25 2 25 5 = true := by decide +kernel
theorem k67_10 : block 33 8 1 25 2 30 9 = true := by decide +kernel
theorem k67_11 : block 33 8 1 27 3 27 5 = true := by decide +kernel
theorem k67_12 : block 33 8 1 27 3 32 7 = true := by decide +kernel
theorem k67_13 : block 33 8 1 30 5 30 9 = true := by decide +kernel
theorem k67_14 : block 33 8 1 35 4 35 4 = true := by decide +kernel
theorem k67_15 : block 34 8 0 2 4 2 14 = true := by decide +kernel
theorem k67_16 : block 34 8 0 2 4 16 3 = true := by decide +kernel
theorem k67_17 : block 34 8 0 2 4 19 3 = true := by decide +kernel
theorem k67_18 : block 34 8 0 2 4 22 2 = true := by decide +kernel
theorem k67_19 : block 34 8 0 2 4 24 2 = true := by decide +kernel
theorem k67_20 : block 34 8 0 2 4 26 2 = true := by decide +kernel
theorem k67_21 : block 34 8 0 2 4 28 2 = true := by decide +kernel
theorem k67_22 : block 34 8 0 2 4 30 2 = true := by decide +kernel
theorem k67_23 : block 34 8 0 2 4 32 3 = true := by decide +kernel
theorem k67_24 : block 34 8 0 2 4 35 4 = true := by decide +kernel
theorem k67_25 : block 34 8 0 6 2 6 11 = true := by decide +kernel
theorem k67_26 : block 34 8 0 6 2 17 4 = true := by decide +kernel
theorem k67_27 : block 34 8 0 6 2 21 5 = true := by decide +kernel
theorem k67_28 : block 34 8 0 6 2 26 2 = true := by decide +kernel
theorem k67_29 : block 34 8 0 6 2 28 3 = true := by decide +kernel

/-- The blocks of `S = 33` in this part. -/
def l67_33 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 19, 2, 24, 4), (1, 19, 2, 28, 11), (1, 21, 2, 21, 4), (1, 21, 2, 25, 4), (1, 21, 2, 29, 10),
   (1, 23, 2, 23, 4), (1, 23, 2, 27, 5), (1, 23, 2, 32, 7), (1, 25, 2, 25, 5), (1, 25, 2, 30, 9), (1, 27, 3, 27, 5),
   (1, 27, 3, 32, 7), (1, 30, 5, 30, 9), (1, 35, 4, 35, 4)]

theorem o67_33 : Ok 33 8 l67_33 :=
  .cons k67_1 <| .cons k67_2 <| .cons k67_3 <| .cons k67_4 <| .cons k67_5 <| .cons k67_6 <| .cons k67_7 <|
  .cons k67_8 <| .cons k67_9 <| .cons k67_10 <| .cons k67_11 <| .cons k67_12 <| .cons k67_13 <| .cons k67_14 <| .nil

/-- The blocks of `S = 34` in this part. -/
def l67_34 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 14), (0, 2, 4, 16, 3), (0, 2, 4, 19, 3), (0, 2, 4, 22, 2), (0, 2, 4, 24, 2), (0, 2, 4, 26, 2),
   (0, 2, 4, 28, 2), (0, 2, 4, 30, 2), (0, 2, 4, 32, 3), (0, 2, 4, 35, 4), (0, 6, 2, 6, 11), (0, 6, 2, 17, 4),
   (0, 6, 2, 21, 5), (0, 6, 2, 26, 2), (0, 6, 2, 28, 3)]

theorem o67_34 : Ok 34 8 l67_34 :=
  .cons k67_15 <| .cons k67_16 <| .cons k67_17 <| .cons k67_18 <| .cons k67_19 <| .cons k67_20 <| .cons k67_21 <|
  .cons k67_22 <| .cons k67_23 <| .cons k67_24 <| .cons k67_25 <| .cons k67_26 <| .cons k67_27 <| .cons k67_28 <|
  .cons k67_29 <| .nil

end VolumeGap.SmallRange
