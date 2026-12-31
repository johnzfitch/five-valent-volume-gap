/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 9.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k9_1 : block 12 5 0 17 4 17 12 = true := by decide +kernel
theorem k9_2 : block 12 5 0 17 4 29 10 = true := by decide +kernel
theorem k9_3 : block 12 5 0 21 6 21 11 = true := by decide +kernel
theorem k9_4 : block 12 5 0 21 6 32 7 = true := by decide +kernel
theorem k9_5 : block 12 5 0 27 12 27 12 = true := by decide +kernel
theorem k9_6 : block 13 6 0 2 4 2 19 = true := by decide +kernel
theorem k9_7 : block 13 6 0 2 4 21 7 = true := by decide +kernel
theorem k9_8 : block 13 6 0 2 4 28 11 = true := by decide +kernel
theorem k9_9 : block 13 6 0 6 3 6 12 = true := by decide +kernel
theorem k9_10 : block 13 6 0 6 3 18 5 = true := by decide +kernel
theorem k9_11 : block 13 6 0 6 3 23 5 = true := by decide +kernel
theorem k9_12 : block 13 6 0 6 3 28 7 = true := by decide +kernel
theorem k9_13 : block 13 6 0 6 3 35 4 = true := by decide +kernel
theorem k9_14 : block 13 6 0 9 3 9 8 = true := by decide +kernel
theorem k9_15 : block 13 6 0 9 3 17 4 = true := by decide +kernel
theorem k9_16 : block 13 6 0 9 3 21 4 = true := by decide +kernel
theorem k9_17 : block 13 6 0 9 3 25 4 = true := by decide +kernel
theorem k9_18 : block 13 6 0 9 3 29 5 = true := by decide +kernel

/-- The blocks of `S = 12` in this part. -/
def l9_12 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 17, 4, 17, 12), (0, 17, 4, 29, 10), (0, 21, 6, 21, 11), (0, 21, 6, 32, 7), (0, 27, 12, 27, 12)]

theorem o9_12 : Ok 12 5 l9_12 :=
  .cons k9_1 <| .cons k9_2 <| .cons k9_3 <| .cons k9_4 <| .cons k9_5 <| .nil

/-- The blocks of `S = 13` in this part. -/
def l9_13 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 19), (0, 2, 4, 21, 7), (0, 2, 4, 28, 11), (0, 6, 3, 6, 12), (0, 6, 3, 18, 5), (0, 6, 3, 23, 5),
   (0, 6, 3, 28, 7), (0, 6, 3, 35, 4), (0, 9, 3, 9, 8), (0, 9, 3, 17, 4), (0, 9, 3, 21, 4), (0, 9, 3, 25, 4),
   (0, 9, 3, 29, 5)]

theorem o9_13 : Ok 13 6 l9_13 :=
  .cons k9_6 <| .cons k9_7 <| .cons k9_8 <| .cons k9_9 <| .cons k9_10 <| .cons k9_11 <| .cons k9_12 <|
  .cons k9_13 <| .cons k9_14 <| .cons k9_15 <| .cons k9_16 <| .cons k9_17 <| .cons k9_18 <| .nil

end VolumeGap.SmallRange
