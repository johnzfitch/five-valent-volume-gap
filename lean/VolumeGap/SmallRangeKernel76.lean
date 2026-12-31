/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 76.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k76_1 : block 36 8 0 18 2 31 3 = true := by decide +kernel
theorem k76_2 : block 36 8 0 18 2 34 5 = true := by decide +kernel
theorem k76_3 : block 36 8 0 20 2 20 7 = true := by decide +kernel
theorem k76_4 : block 36 8 0 20 2 27 3 = true := by decide +kernel
theorem k76_5 : block 36 8 0 20 2 30 3 = true := by decide +kernel
theorem k76_6 : block 36 8 0 20 2 33 5 = true := by decide +kernel
theorem k76_7 : block 36 8 0 20 2 38 1 = true := by decide +kernel
theorem k76_8 : block 36 8 0 22 2 22 6 = true := by decide +kernel
theorem k76_9 : block 36 8 0 22 2 28 4 = true := by decide +kernel
theorem k76_10 : block 36 8 0 22 2 32 4 = true := by decide +kernel
theorem k76_11 : block 36 8 0 22 2 36 3 = true := by decide +kernel
theorem k76_12 : block 36 8 0 24 2 24 6 = true := by decide +kernel
theorem k76_13 : block 36 8 0 24 2 30 4 = true := by decide +kernel
theorem k76_14 : block 36 8 0 24 2 34 5 = true := by decide +kernel
theorem k76_15 : block 36 8 0 26 2 26 7 = true := by decide +kernel
theorem k76_16 : block 36 8 0 26 2 33 6 = true := by decide +kernel
theorem k76_17 : block 36 8 0 28 3 28 6 = true := by decide +kernel
theorem k76_18 : block 36 8 0 28 3 34 5 = true := by decide +kernel
theorem k76_19 : block 36 8 0 31 4 31 8 = true := by decide +kernel
theorem k76_20 : block 36 8 0 35 4 35 4 = true := by decide +kernel
theorem k76_21 : block 37 8 0 2 3 2 16 = true := by decide +kernel
theorem k76_22 : block 37 8 0 2 3 18 4 = true := by decide +kernel
theorem k76_23 : block 37 8 0 2 3 22 3 = true := by decide +kernel
theorem k76_24 : block 37 8 0 2 3 25 3 = true := by decide +kernel
theorem k76_25 : block 37 8 0 2 3 28 3 = true := by decide +kernel
theorem k76_26 : block 37 8 0 2 3 31 5 = true := by decide +kernel
theorem k76_27 : block 37 8 0 2 3 36 3 = true := by decide +kernel
theorem k76_28 : block 37 8 0 5 3 5 11 = true := by decide +kernel
theorem k76_29 : block 37 8 0 5 3 16 3 = true := by decide +kernel

/-- The blocks of `S = 36` in this part. -/
def l76_36 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 18, 2, 31, 3), (0, 18, 2, 34, 5), (0, 20, 2, 20, 7), (0, 20, 2, 27, 3), (0, 20, 2, 30, 3), (0, 20, 2, 33, 5),
   (0, 20, 2, 38, 1), (0, 22, 2, 22, 6), (0, 22, 2, 28, 4), (0, 22, 2, 32, 4), (0, 22, 2, 36, 3), (0, 24, 2, 24, 6),
   (0, 24, 2, 30, 4), (0, 24, 2, 34, 5), (0, 26, 2, 26, 7), (0, 26, 2, 33, 6), (0, 28, 3, 28, 6), (0, 28, 3, 34, 5),
   (0, 31, 4, 31, 8), (0, 35, 4, 35, 4)]

theorem o76_36 : Ok 36 8 l76_36 :=
  .cons k76_1 <| .cons k76_2 <| .cons k76_3 <| .cons k76_4 <| .cons k76_5 <| .cons k76_6 <| .cons k76_7 <|
  .cons k76_8 <| .cons k76_9 <| .cons k76_10 <| .cons k76_11 <| .cons k76_12 <| .cons k76_13 <| .cons k76_14 <|
  .cons k76_15 <| .cons k76_16 <| .cons k76_17 <| .cons k76_18 <| .cons k76_19 <| .cons k76_20 <| .nil

/-- The blocks of `S = 37` in this part. -/
def l76_37 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 3, 2, 16), (0, 2, 3, 18, 4), (0, 2, 3, 22, 3), (0, 2, 3, 25, 3), (0, 2, 3, 28, 3), (0, 2, 3, 31, 5),
   (0, 2, 3, 36, 3), (0, 5, 3, 5, 11), (0, 5, 3, 16, 3)]

theorem o76_37 : Ok 37 8 l76_37 :=
  .cons k76_21 <| .cons k76_22 <| .cons k76_23 <| .cons k76_24 <| .cons k76_25 <| .cons k76_26 <| .cons k76_27 <|
  .cons k76_28 <| .cons k76_29 <| .nil

end VolumeGap.SmallRange
