/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 26.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k26_1 : block 20 7 0 14 3 32 7 = true := by decide +kernel
theorem k26_2 : block 20 7 0 17 4 17 8 = true := by decide +kernel
theorem k26_3 : block 20 7 0 17 4 25 3 = true := by decide +kernel
theorem k26_4 : block 20 7 0 17 4 28 3 = true := by decide +kernel
theorem k26_5 : block 20 7 0 17 4 31 4 = true := by decide +kernel
theorem k26_6 : block 20 7 0 17 4 35 4 = true := by decide +kernel
theorem k26_7 : block 20 7 0 21 4 21 8 = true := by decide +kernel
theorem k26_8 : block 20 7 0 21 4 29 4 = true := by decide +kernel
theorem k26_9 : block 20 7 0 21 4 33 6 = true := by decide +kernel
theorem k26_10 : block 20 7 0 25 4 25 8 = true := by decide +kernel
theorem k26_11 : block 20 7 0 25 4 33 6 = true := by decide +kernel
theorem k26_12 : block 20 7 0 29 10 29 10 = true := by decide +kernel
theorem k26_13 : block 21 7 0 2 3 2 16 = true := by decide +kernel
theorem k26_14 : block 21 7 0 2 3 18 5 = true := by decide +kernel
theorem k26_15 : block 21 7 0 2 3 23 4 = true := by decide +kernel
theorem k26_16 : block 21 7 0 2 3 27 3 = true := by decide +kernel
theorem k26_17 : block 21 7 0 2 3 30 9 = true := by decide +kernel
theorem k26_18 : block 21 7 0 5 2 5 14 = true := by decide +kernel
theorem k26_19 : block 21 7 0 5 2 19 4 = true := by decide +kernel
theorem k26_20 : block 21 7 0 5 2 23 3 = true := by decide +kernel
theorem k26_21 : block 21 7 0 5 2 26 3 = true := by decide +kernel
theorem k26_22 : block 21 7 0 5 2 29 3 = true := by decide +kernel
theorem k26_23 : block 21 7 0 5 2 32 7 = true := by decide +kernel
theorem k26_24 : block 21 7 0 7 3 7 11 = true := by decide +kernel
theorem k26_25 : block 21 7 0 7 3 18 3 = true := by decide +kernel

/-- The blocks of `S = 20` in this part. -/
def l26_20 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 14, 3, 32, 7), (0, 17, 4, 17, 8), (0, 17, 4, 25, 3), (0, 17, 4, 28, 3), (0, 17, 4, 31, 4), (0, 17, 4, 35, 4),
   (0, 21, 4, 21, 8), (0, 21, 4, 29, 4), (0, 21, 4, 33, 6), (0, 25, 4, 25, 8), (0, 25, 4, 33, 6),
   (0, 29, 10, 29, 10)]

theorem o26_20 : Ok 20 7 l26_20 :=
  .cons k26_1 <| .cons k26_2 <| .cons k26_3 <| .cons k26_4 <| .cons k26_5 <| .cons k26_6 <| .cons k26_7 <|
  .cons k26_8 <| .cons k26_9 <| .cons k26_10 <| .cons k26_11 <| .cons k26_12 <| .nil

/-- The blocks of `S = 21` in this part. -/
def l26_21 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 3, 2, 16), (0, 2, 3, 18, 5), (0, 2, 3, 23, 4), (0, 2, 3, 27, 3), (0, 2, 3, 30, 9), (0, 5, 2, 5, 14),
   (0, 5, 2, 19, 4), (0, 5, 2, 23, 3), (0, 5, 2, 26, 3), (0, 5, 2, 29, 3), (0, 5, 2, 32, 7), (0, 7, 3, 7, 11),
   (0, 7, 3, 18, 3)]

theorem o26_21 : Ok 21 7 l26_21 :=
  .cons k26_13 <| .cons k26_14 <| .cons k26_15 <| .cons k26_16 <| .cons k26_17 <| .cons k26_18 <| .cons k26_19 <|
  .cons k26_20 <| .cons k26_21 <| .cons k26_22 <| .cons k26_23 <| .cons k26_24 <| .cons k26_25 <| .nil

end VolumeGap.SmallRange
