/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 68.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k68_1 : block 34 8 0 6 2 31 3 = true := by decide +kernel
theorem k68_2 : block 34 8 0 6 2 34 5 = true := by decide +kernel
theorem k68_3 : block 34 8 0 8 2 8 12 = true := by decide +kernel
theorem k68_4 : block 34 8 0 8 2 20 3 = true := by decide +kernel
theorem k68_5 : block 34 8 0 8 2 23 2 = true := by decide +kernel
theorem k68_6 : block 34 8 0 8 2 25 4 = true := by decide +kernel
theorem k68_7 : block 34 8 0 8 2 29 2 = true := by decide +kernel
theorem k68_8 : block 34 8 0 8 2 31 3 = true := by decide +kernel
theorem k68_9 : block 34 8 0 8 2 34 5 = true := by decide +kernel
theorem k68_10 : block 34 8 0 10 2 10 8 = true := by decide +kernel
theorem k68_11 : block 34 8 0 10 2 18 3 = true := by decide +kernel
theorem k68_12 : block 34 8 0 10 2 21 4 = true := by decide +kernel
theorem k68_13 : block 34 8 0 10 2 25 2 = true := by decide +kernel
theorem k68_14 : block 34 8 0 10 2 27 2 = true := by decide +kernel
theorem k68_15 : block 34 8 0 10 2 29 4 = true := by decide +kernel
theorem k68_16 : block 34 8 0 10 2 33 6 = true := by decide +kernel
theorem k68_17 : block 34 8 0 12 2 12 9 = true := by decide +kernel
theorem k68_18 : block 34 8 0 12 2 21 4 = true := by decide +kernel
theorem k68_19 : block 34 8 0 12 2 25 3 = true := by decide +kernel
theorem k68_20 : block 34 8 0 12 2 28 3 = true := by decide +kernel
theorem k68_21 : block 34 8 0 12 2 31 4 = true := by decide +kernel
theorem k68_22 : block 34 8 0 12 2 35 4 = true := by decide +kernel
theorem k68_23 : block 34 8 0 14 2 14 8 = true := by decide +kernel
theorem k68_24 : block 34 8 0 14 2 22 4 = true := by decide +kernel
theorem k68_25 : block 34 8 0 14 2 26 3 = true := by decide +kernel
theorem k68_26 : block 34 8 0 14 2 29 3 = true := by decide +kernel
theorem k68_27 : block 34 8 0 14 2 32 4 = true := by decide +kernel
theorem k68_28 : block 34 8 0 14 2 36 3 = true := by decide +kernel
theorem k68_29 : block 34 8 0 16 2 16 8 = true := by decide +kernel

/-- The blocks of `S = 34` in this part. -/
def l68_34 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 6, 2, 31, 3), (0, 6, 2, 34, 5), (0, 8, 2, 8, 12), (0, 8, 2, 20, 3), (0, 8, 2, 23, 2), (0, 8, 2, 25, 4),
   (0, 8, 2, 29, 2), (0, 8, 2, 31, 3), (0, 8, 2, 34, 5), (0, 10, 2, 10, 8), (0, 10, 2, 18, 3), (0, 10, 2, 21, 4),
   (0, 10, 2, 25, 2), (0, 10, 2, 27, 2), (0, 10, 2, 29, 4), (0, 10, 2, 33, 6), (0, 12, 2, 12, 9), (0, 12, 2, 21, 4),
   (0, 12, 2, 25, 3), (0, 12, 2, 28, 3), (0, 12, 2, 31, 4), (0, 12, 2, 35, 4), (0, 14, 2, 14, 8), (0, 14, 2, 22, 4),
   (0, 14, 2, 26, 3), (0, 14, 2, 29, 3), (0, 14, 2, 32, 4), (0, 14, 2, 36, 3), (0, 16, 2, 16, 8)]

theorem o68_34 : Ok 34 8 l68_34 :=
  .cons k68_1 <| .cons k68_2 <| .cons k68_3 <| .cons k68_4 <| .cons k68_5 <| .cons k68_6 <| .cons k68_7 <|
  .cons k68_8 <| .cons k68_9 <| .cons k68_10 <| .cons k68_11 <| .cons k68_12 <| .cons k68_13 <| .cons k68_14 <|
  .cons k68_15 <| .cons k68_16 <| .cons k68_17 <| .cons k68_18 <| .cons k68_19 <| .cons k68_20 <| .cons k68_21 <|
  .cons k68_22 <| .cons k68_23 <| .cons k68_24 <| .cons k68_25 <| .cons k68_26 <| .cons k68_27 <| .cons k68_28 <|
  .cons k68_29 <| .nil

end VolumeGap.SmallRange
