/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 50.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k50_1 : block 28 7 0 32 7 32 7 = true := by decide +kernel
theorem k50_2 : block 29 8 0 2 4 2 13 = true := by decide +kernel
theorem k50_3 : block 29 8 0 2 4 15 4 = true := by decide +kernel
theorem k50_4 : block 29 8 0 2 4 19 3 = true := by decide +kernel
theorem k50_5 : block 29 8 0 2 4 22 2 = true := by decide +kernel
theorem k50_6 : block 29 8 0 2 4 24 3 = true := by decide +kernel
theorem k50_7 : block 29 8 0 2 4 27 2 = true := by decide +kernel
theorem k50_8 : block 29 8 0 2 4 29 2 = true := by decide +kernel
theorem k50_9 : block 29 8 0 2 4 31 2 = true := by decide +kernel
theorem k50_10 : block 29 8 0 2 4 33 6 = true := by decide +kernel
theorem k50_11 : block 29 8 0 6 3 6 12 = true := by decide +kernel
theorem k50_12 : block 29 8 0 6 3 18 4 = true := by decide +kernel
theorem k50_13 : block 29 8 0 6 3 22 3 = true := by decide +kernel
theorem k50_14 : block 29 8 0 6 3 25 3 = true := by decide +kernel
theorem k50_15 : block 29 8 0 6 3 28 1 = true := by decide +kernel
theorem k50_16 : block 29 8 0 6 3 29 2 = true := by decide +kernel
theorem k50_17 : block 29 8 0 6 3 31 3 = true := by decide +kernel
theorem k50_18 : block 29 8 0 6 3 34 5 = true := by decide +kernel
theorem k50_19 : block 29 8 0 9 2 9 8 = true := by decide +kernel
theorem k50_20 : block 29 8 0 9 2 17 4 = true := by decide +kernel
theorem k50_21 : block 29 8 0 9 2 21 4 = true := by decide +kernel
theorem k50_22 : block 29 8 0 9 2 25 3 = true := by decide +kernel
theorem k50_23 : block 29 8 0 9 2 28 3 = true := by decide +kernel
theorem k50_24 : block 29 8 0 9 2 31 2 = true := by decide +kernel
theorem k50_25 : block 29 8 0 9 2 33 2 = true := by decide +kernel
theorem k50_26 : block 29 8 0 9 2 35 4 = true := by decide +kernel
theorem k50_27 : block 29 8 0 11 2 11 10 = true := by decide +kernel

/-- The blocks of `S = 28` in this part. -/
def l50_28 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 32, 7, 32, 7)]

theorem o50_28 : Ok 28 7 l50_28 :=
  .cons k50_1 <| .nil

/-- The blocks of `S = 29` in this part. -/
def l50_29 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 13), (0, 2, 4, 15, 4), (0, 2, 4, 19, 3), (0, 2, 4, 22, 2), (0, 2, 4, 24, 3), (0, 2, 4, 27, 2),
   (0, 2, 4, 29, 2), (0, 2, 4, 31, 2), (0, 2, 4, 33, 6), (0, 6, 3, 6, 12), (0, 6, 3, 18, 4), (0, 6, 3, 22, 3),
   (0, 6, 3, 25, 3), (0, 6, 3, 28, 1), (0, 6, 3, 29, 2), (0, 6, 3, 31, 3), (0, 6, 3, 34, 5), (0, 9, 2, 9, 8),
   (0, 9, 2, 17, 4), (0, 9, 2, 21, 4), (0, 9, 2, 25, 3), (0, 9, 2, 28, 3), (0, 9, 2, 31, 2), (0, 9, 2, 33, 2),
   (0, 9, 2, 35, 4), (0, 11, 2, 11, 10)]

theorem o50_29 : Ok 29 8 l50_29 :=
  .cons k50_2 <| .cons k50_3 <| .cons k50_4 <| .cons k50_5 <| .cons k50_6 <| .cons k50_7 <| .cons k50_8 <|
  .cons k50_9 <| .cons k50_10 <| .cons k50_11 <| .cons k50_12 <| .cons k50_13 <| .cons k50_14 <| .cons k50_15 <|
  .cons k50_16 <| .cons k50_17 <| .cons k50_18 <| .cons k50_19 <| .cons k50_20 <| .cons k50_21 <| .cons k50_22 <|
  .cons k50_23 <| .cons k50_24 <| .cons k50_25 <| .cons k50_26 <| .cons k50_27 <| .nil

end VolumeGap.SmallRange
