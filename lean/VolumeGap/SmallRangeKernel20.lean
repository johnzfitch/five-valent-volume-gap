/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 20.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k20_1 : block 17 6 1 18 4 18 5 = true := by decide +kernel
theorem k20_2 : block 17 6 1 18 4 23 4 = true := by decide +kernel
theorem k20_3 : block 17 6 1 18 4 27 12 = true := by decide +kernel
theorem k20_4 : block 17 6 1 22 4 22 6 = true := by decide +kernel
theorem k20_5 : block 17 6 1 22 4 28 11 = true := by decide +kernel
theorem k20_6 : block 17 6 1 26 4 26 13 = true := by decide +kernel
theorem k20_7 : block 17 6 1 30 9 30 9 = true := by decide +kernel
theorem k20_8 : block 18 6 0 2 4 2 15 = true := by decide +kernel
theorem k20_9 : block 18 6 0 2 4 17 5 = true := by decide +kernel
theorem k20_10 : block 18 6 0 2 4 22 4 = true := by decide +kernel
theorem k20_11 : block 18 6 0 2 4 26 5 = true := by decide +kernel
theorem k20_12 : block 18 6 0 2 4 31 8 = true := by decide +kernel
theorem k20_13 : block 18 6 0 6 3 6 11 = true := by decide +kernel
theorem k20_14 : block 18 6 0 6 3 17 5 = true := by decide +kernel
theorem k20_15 : block 18 6 0 6 3 22 4 = true := by decide +kernel
theorem k20_16 : block 18 6 0 6 3 26 3 = true := by decide +kernel
theorem k20_17 : block 18 6 0 6 3 29 10 = true := by decide +kernel
theorem k20_18 : block 18 6 0 9 4 9 11 = true := by decide +kernel
theorem k20_19 : block 18 6 0 9 4 20 4 = true := by decide +kernel
theorem k20_20 : block 18 6 0 9 4 24 4 = true := by decide +kernel
theorem k20_21 : block 18 6 0 9 4 28 4 = true := by decide +kernel
theorem k20_22 : block 18 6 0 9 4 32 7 = true := by decide +kernel
theorem k20_23 : block 18 6 0 13 3 13 10 = true := by decide +kernel

/-- The blocks of `S = 17` in this part. -/
def l20_17 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 18, 4, 18, 5), (1, 18, 4, 23, 4), (1, 18, 4, 27, 12), (1, 22, 4, 22, 6), (1, 22, 4, 28, 11),
   (1, 26, 4, 26, 13), (1, 30, 9, 30, 9)]

theorem o20_17 : Ok 17 6 l20_17 :=
  .cons k20_1 <| .cons k20_2 <| .cons k20_3 <| .cons k20_4 <| .cons k20_5 <| .cons k20_6 <| .cons k20_7 <| .nil

/-- The blocks of `S = 18` in this part. -/
def l20_18 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 15), (0, 2, 4, 17, 5), (0, 2, 4, 22, 4), (0, 2, 4, 26, 5), (0, 2, 4, 31, 8), (0, 6, 3, 6, 11),
   (0, 6, 3, 17, 5), (0, 6, 3, 22, 4), (0, 6, 3, 26, 3), (0, 6, 3, 29, 10), (0, 9, 4, 9, 11), (0, 9, 4, 20, 4),
   (0, 9, 4, 24, 4), (0, 9, 4, 28, 4), (0, 9, 4, 32, 7), (0, 13, 3, 13, 10)]

theorem o20_18 : Ok 18 6 l20_18 :=
  .cons k20_8 <| .cons k20_9 <| .cons k20_10 <| .cons k20_11 <| .cons k20_12 <| .cons k20_13 <| .cons k20_14 <|
  .cons k20_15 <| .cons k20_16 <| .cons k20_17 <| .cons k20_18 <| .cons k20_19 <| .cons k20_20 <| .cons k20_21 <|
  .cons k20_22 <| .cons k20_23 <| .nil

end VolumeGap.SmallRange
