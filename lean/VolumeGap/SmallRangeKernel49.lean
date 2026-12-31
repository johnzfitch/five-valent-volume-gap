/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 49.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k49_1 : block 28 7 0 11 3 29 3 = true := by decide +kernel
theorem k49_2 : block 28 7 0 11 3 32 4 = true := by decide +kernel
theorem k49_3 : block 28 7 0 11 3 36 3 = true := by decide +kernel
theorem k49_4 : block 28 7 0 14 3 14 8 = true := by decide +kernel
theorem k49_5 : block 28 7 0 14 3 22 3 = true := by decide +kernel
theorem k49_6 : block 28 7 0 14 3 25 3 = true := by decide +kernel
theorem k49_7 : block 28 7 0 14 3 28 2 = true := by decide +kernel
theorem k49_8 : block 28 7 0 14 3 30 2 = true := by decide +kernel
theorem k49_9 : block 28 7 0 14 3 32 3 = true := by decide +kernel
theorem k49_10 : block 28 7 0 14 3 35 4 = true := by decide +kernel
theorem k49_11 : block 28 7 0 17 2 17 8 = true := by decide +kernel
theorem k49_12 : block 28 7 0 17 2 25 4 = true := by decide +kernel
theorem k49_13 : block 28 7 0 17 2 29 4 = true := by decide +kernel
theorem k49_14 : block 28 7 0 17 2 33 6 = true := by decide +kernel
theorem k49_15 : block 28 7 0 19 3 19 6 = true := by decide +kernel
theorem k49_16 : block 28 7 0 19 3 25 3 = true := by decide +kernel
theorem k49_17 : block 28 7 0 19 3 28 3 = true := by decide +kernel
theorem k49_18 : block 28 7 0 19 3 31 3 = true := by decide +kernel
theorem k49_19 : block 28 7 0 19 3 34 5 = true := by decide +kernel
theorem k49_20 : block 28 7 0 22 2 22 8 = true := by decide +kernel
theorem k49_21 : block 28 7 0 22 2 30 5 = true := by decide +kernel
theorem k49_22 : block 28 7 0 22 2 35 4 = true := by decide +kernel
theorem k49_23 : block 28 7 0 24 2 24 8 = true := by decide +kernel
theorem k49_24 : block 28 7 0 24 2 32 7 = true := by decide +kernel
theorem k49_25 : block 28 7 0 26 3 26 7 = true := by decide +kernel
theorem k49_26 : block 28 7 0 26 3 33 6 = true := by decide +kernel
theorem k49_27 : block 28 7 0 29 3 29 10 = true := by decide +kernel

/-- The blocks of `S = 28` in this part. -/
def l49_28 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 11, 3, 29, 3), (0, 11, 3, 32, 4), (0, 11, 3, 36, 3), (0, 14, 3, 14, 8), (0, 14, 3, 22, 3), (0, 14, 3, 25, 3),
   (0, 14, 3, 28, 2), (0, 14, 3, 30, 2), (0, 14, 3, 32, 3), (0, 14, 3, 35, 4), (0, 17, 2, 17, 8), (0, 17, 2, 25, 4),
   (0, 17, 2, 29, 4), (0, 17, 2, 33, 6), (0, 19, 3, 19, 6), (0, 19, 3, 25, 3), (0, 19, 3, 28, 3), (0, 19, 3, 31, 3),
   (0, 19, 3, 34, 5), (0, 22, 2, 22, 8), (0, 22, 2, 30, 5), (0, 22, 2, 35, 4), (0, 24, 2, 24, 8), (0, 24, 2, 32, 7),
   (0, 26, 3, 26, 7), (0, 26, 3, 33, 6), (0, 29, 3, 29, 10)]

theorem o49_28 : Ok 28 7 l49_28 :=
  .cons k49_1 <| .cons k49_2 <| .cons k49_3 <| .cons k49_4 <| .cons k49_5 <| .cons k49_6 <| .cons k49_7 <|
  .cons k49_8 <| .cons k49_9 <| .cons k49_10 <| .cons k49_11 <| .cons k49_12 <| .cons k49_13 <| .cons k49_14 <|
  .cons k49_15 <| .cons k49_16 <| .cons k49_17 <| .cons k49_18 <| .cons k49_19 <| .cons k49_20 <| .cons k49_21 <|
  .cons k49_22 <| .cons k49_23 <| .cons k49_24 <| .cons k49_25 <| .cons k49_26 <| .cons k49_27 <| .nil

end VolumeGap.SmallRange
