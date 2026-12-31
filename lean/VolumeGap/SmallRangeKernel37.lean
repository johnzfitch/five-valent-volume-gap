/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 37.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k37_1 : block 24 7 0 16 3 16 8 = true := by decide +kernel
theorem k37_2 : block 24 7 0 16 3 24 3 = true := by decide +kernel
theorem k37_3 : block 24 7 0 16 3 27 3 = true := by decide +kernel
theorem k37_4 : block 24 7 0 16 3 30 3 = true := by decide +kernel
theorem k37_5 : block 24 7 0 16 3 33 6 = true := by decide +kernel
theorem k37_6 : block 24 7 0 19 3 19 7 = true := by decide +kernel
theorem k37_7 : block 24 7 0 19 3 26 4 = true := by decide +kernel
theorem k37_8 : block 24 7 0 19 3 30 4 = true := by decide +kernel
theorem k37_9 : block 24 7 0 19 3 34 5 = true := by decide +kernel
theorem k37_10 : block 24 7 0 22 3 22 7 = true := by decide +kernel
theorem k37_11 : block 24 7 0 22 3 29 5 = true := by decide +kernel
theorem k37_12 : block 24 7 0 22 3 34 5 = true := by decide +kernel
theorem k37_13 : block 24 7 0 25 3 25 8 = true := by decide +kernel
theorem k37_14 : block 24 7 0 25 3 33 6 = true := by decide +kernel
theorem k37_15 : block 24 7 0 28 2 28 11 = true := by decide +kernel
theorem k37_16 : block 24 7 0 30 9 30 9 = true := by decide +kernel
theorem k37_17 : block 25 7 0 2 3 2 15 = true := by decide +kernel
theorem k37_18 : block 25 7 0 2 3 17 5 = true := by decide +kernel
theorem k37_19 : block 25 7 0 2 3 22 4 = true := by decide +kernel
theorem k37_20 : block 25 7 0 2 3 26 3 = true := by decide +kernel
theorem k37_21 : block 25 7 0 2 3 29 3 = true := by decide +kernel
theorem k37_22 : block 25 7 0 2 3 32 7 = true := by decide +kernel
theorem k37_23 : block 25 7 0 5 3 5 10 = true := by decide +kernel
theorem k37_24 : block 25 7 0 5 3 15 4 = true := by decide +kernel
theorem k37_25 : block 25 7 0 5 3 19 4 = true := by decide +kernel
theorem k37_26 : block 25 7 0 5 3 23 3 = true := by decide +kernel

/-- The blocks of `S = 24` in this part. -/
def l37_24 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 16, 3, 16, 8), (0, 16, 3, 24, 3), (0, 16, 3, 27, 3), (0, 16, 3, 30, 3), (0, 16, 3, 33, 6), (0, 19, 3, 19, 7),
   (0, 19, 3, 26, 4), (0, 19, 3, 30, 4), (0, 19, 3, 34, 5), (0, 22, 3, 22, 7), (0, 22, 3, 29, 5), (0, 22, 3, 34, 5),
   (0, 25, 3, 25, 8), (0, 25, 3, 33, 6), (0, 28, 2, 28, 11), (0, 30, 9, 30, 9)]

theorem o37_24 : Ok 24 7 l37_24 :=
  .cons k37_1 <| .cons k37_2 <| .cons k37_3 <| .cons k37_4 <| .cons k37_5 <| .cons k37_6 <| .cons k37_7 <|
  .cons k37_8 <| .cons k37_9 <| .cons k37_10 <| .cons k37_11 <| .cons k37_12 <| .cons k37_13 <| .cons k37_14 <|
  .cons k37_15 <| .cons k37_16 <| .nil

/-- The blocks of `S = 25` in this part. -/
def l37_25 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 3, 2, 15), (0, 2, 3, 17, 5), (0, 2, 3, 22, 4), (0, 2, 3, 26, 3), (0, 2, 3, 29, 3), (0, 2, 3, 32, 7),
   (0, 5, 3, 5, 10), (0, 5, 3, 15, 4), (0, 5, 3, 19, 4), (0, 5, 3, 23, 3)]

theorem o37_25 : Ok 25 7 l37_25 :=
  .cons k37_17 <| .cons k37_18 <| .cons k37_19 <| .cons k37_20 <| .cons k37_21 <| .cons k37_22 <| .cons k37_23 <|
  .cons k37_24 <| .cons k37_25 <| .cons k37_26 <| .nil

end VolumeGap.SmallRange
