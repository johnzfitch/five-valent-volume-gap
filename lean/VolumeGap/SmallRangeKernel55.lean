/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 55.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k55_1 : block 30 8 0 9 3 9 7 = true := by decide +kernel
theorem k55_2 : block 30 8 0 9 3 16 3 = true := by decide +kernel
theorem k55_3 : block 30 8 0 9 3 19 2 = true := by decide +kernel
theorem k55_4 : block 30 8 0 9 3 21 2 = true := by decide +kernel
theorem k55_5 : block 30 8 0 9 3 23 2 = true := by decide +kernel
theorem k55_6 : block 30 8 0 9 3 25 1 = true := by decide +kernel
theorem k55_7 : block 30 8 0 9 3 26 3 = true := by decide +kernel
theorem k55_8 : block 30 8 0 9 3 29 1 = true := by decide +kernel
theorem k55_9 : block 30 8 0 9 3 30 2 = true := by decide +kernel
theorem k55_10 : block 30 8 0 9 3 32 4 = true := by decide +kernel
theorem k55_11 : block 30 8 0 9 3 36 3 = true := by decide +kernel
theorem k55_12 : block 30 8 0 12 2 12 10 = true := by decide +kernel
theorem k55_13 : block 30 8 0 12 2 22 4 = true := by decide +kernel
theorem k55_14 : block 30 8 0 12 2 26 4 = true := by decide +kernel
theorem k55_15 : block 30 8 0 12 2 30 4 = true := by decide +kernel
theorem k55_16 : block 30 8 0 12 2 34 5 = true := by decide +kernel
theorem k55_17 : block 30 8 0 14 2 14 9 = true := by decide +kernel
theorem k55_18 : block 30 8 0 14 2 23 4 = true := by decide +kernel
theorem k55_19 : block 30 8 0 14 2 27 4 = true := by decide +kernel
theorem k55_20 : block 30 8 0 14 2 31 5 = true := by decide +kernel
theorem k55_21 : block 30 8 0 14 2 36 3 = true := by decide +kernel
theorem k55_22 : block 30 8 0 16 2 16 8 = true := by decide +kernel
theorem k55_23 : block 30 8 0 16 2 24 4 = true := by decide +kernel
theorem k55_24 : block 30 8 0 16 2 28 4 = true := by decide +kernel
theorem k55_25 : block 30 8 0 16 2 32 5 = true := by decide +kernel
theorem k55_26 : block 30 8 0 16 2 37 2 = true := by decide +kernel
theorem k55_27 : block 30 8 0 18 2 18 8 = true := by decide +kernel
theorem k55_28 : block 30 8 0 18 2 26 4 = true := by decide +kernel
theorem k55_29 : block 30 8 0 18 2 30 4 = true := by decide +kernel

/-- The blocks of `S = 30` in this part. -/
def l55_30 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 9, 3, 9, 7), (0, 9, 3, 16, 3), (0, 9, 3, 19, 2), (0, 9, 3, 21, 2), (0, 9, 3, 23, 2), (0, 9, 3, 25, 1),
   (0, 9, 3, 26, 3), (0, 9, 3, 29, 1), (0, 9, 3, 30, 2), (0, 9, 3, 32, 4), (0, 9, 3, 36, 3), (0, 12, 2, 12, 10),
   (0, 12, 2, 22, 4), (0, 12, 2, 26, 4), (0, 12, 2, 30, 4), (0, 12, 2, 34, 5), (0, 14, 2, 14, 9), (0, 14, 2, 23, 4),
   (0, 14, 2, 27, 4), (0, 14, 2, 31, 5), (0, 14, 2, 36, 3), (0, 16, 2, 16, 8), (0, 16, 2, 24, 4), (0, 16, 2, 28, 4),
   (0, 16, 2, 32, 5), (0, 16, 2, 37, 2), (0, 18, 2, 18, 8), (0, 18, 2, 26, 4), (0, 18, 2, 30, 4)]

theorem o55_30 : Ok 30 8 l55_30 :=
  .cons k55_1 <| .cons k55_2 <| .cons k55_3 <| .cons k55_4 <| .cons k55_5 <| .cons k55_6 <| .cons k55_7 <|
  .cons k55_8 <| .cons k55_9 <| .cons k55_10 <| .cons k55_11 <| .cons k55_12 <| .cons k55_13 <| .cons k55_14 <|
  .cons k55_15 <| .cons k55_16 <| .cons k55_17 <| .cons k55_18 <| .cons k55_19 <| .cons k55_20 <| .cons k55_21 <|
  .cons k55_22 <| .cons k55_23 <| .cons k55_24 <| .cons k55_25 <| .cons k55_26 <| .cons k55_27 <| .cons k55_28 <|
  .cons k55_29 <| .nil

end VolumeGap.SmallRange
