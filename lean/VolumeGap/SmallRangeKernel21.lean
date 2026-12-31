/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 21.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k21_1 : block 18 6 0 13 3 23 5 = true := by decide +kernel
theorem k21_2 : block 18 6 0 13 3 28 6 = true := by decide +kernel
theorem k21_3 : block 18 6 0 13 3 34 5 = true := by decide +kernel
theorem k21_4 : block 18 6 0 16 3 16 10 = true := by decide +kernel
theorem k21_5 : block 18 6 0 16 3 26 5 = true := by decide +kernel
theorem k21_6 : block 18 6 0 16 3 31 8 = true := by decide +kernel
theorem k21_7 : block 18 6 0 19 2 19 12 = true := by decide +kernel
theorem k21_8 : block 18 6 0 19 2 31 8 = true := by decide +kernel
theorem k21_9 : block 18 6 0 21 5 21 8 = true := by decide +kernel
theorem k21_10 : block 18 6 0 21 5 29 4 = true := by decide +kernel
theorem k21_11 : block 18 6 0 21 5 33 6 = true := by decide +kernel
theorem k21_12 : block 18 6 0 26 3 26 13 = true := by decide +kernel
theorem k21_13 : block 18 6 0 29 10 29 10 = true := by decide +kernel
theorem k21_14 : block 19 6 0 2 4 2 14 = true := by decide +kernel
theorem k21_15 : block 19 6 0 2 4 16 4 = true := by decide +kernel
theorem k21_16 : block 19 6 0 2 4 20 3 = true := by decide +kernel
theorem k21_17 : block 19 6 0 2 4 23 2 = true := by decide +kernel
theorem k21_18 : block 19 6 0 2 4 25 2 = true := by decide +kernel
theorem k21_19 : block 19 6 0 2 4 27 3 = true := by decide +kernel
theorem k21_20 : block 19 6 0 2 4 30 3 = true := by decide +kernel
theorem k21_21 : block 19 6 0 2 4 33 6 = true := by decide +kernel
theorem k21_22 : block 19 6 0 6 3 6 10 = true := by decide +kernel
theorem k21_23 : block 19 6 0 6 3 16 3 = true := by decide +kernel
theorem k21_24 : block 19 6 0 6 3 19 2 = true := by decide +kernel
theorem k21_25 : block 19 6 0 6 3 21 2 = true := by decide +kernel
theorem k21_26 : block 19 6 0 6 3 23 3 = true := by decide +kernel

/-- The blocks of `S = 18` in this part. -/
def l21_18 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 13, 3, 23, 5), (0, 13, 3, 28, 6), (0, 13, 3, 34, 5), (0, 16, 3, 16, 10), (0, 16, 3, 26, 5),
   (0, 16, 3, 31, 8), (0, 19, 2, 19, 12), (0, 19, 2, 31, 8), (0, 21, 5, 21, 8), (0, 21, 5, 29, 4),
   (0, 21, 5, 33, 6), (0, 26, 3, 26, 13), (0, 29, 10, 29, 10)]

theorem o21_18 : Ok 18 6 l21_18 :=
  .cons k21_1 <| .cons k21_2 <| .cons k21_3 <| .cons k21_4 <| .cons k21_5 <| .cons k21_6 <| .cons k21_7 <|
  .cons k21_8 <| .cons k21_9 <| .cons k21_10 <| .cons k21_11 <| .cons k21_12 <| .cons k21_13 <| .nil

/-- The blocks of `S = 19` in this part. -/
def l21_19 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 14), (0, 2, 4, 16, 4), (0, 2, 4, 20, 3), (0, 2, 4, 23, 2), (0, 2, 4, 25, 2), (0, 2, 4, 27, 3),
   (0, 2, 4, 30, 3), (0, 2, 4, 33, 6), (0, 6, 3, 6, 10), (0, 6, 3, 16, 3), (0, 6, 3, 19, 2), (0, 6, 3, 21, 2),
   (0, 6, 3, 23, 3)]

theorem o21_19 : Ok 19 6 l21_19 :=
  .cons k21_14 <| .cons k21_15 <| .cons k21_16 <| .cons k21_17 <| .cons k21_18 <| .cons k21_19 <| .cons k21_20 <|
  .cons k21_21 <| .cons k21_22 <| .cons k21_23 <| .cons k21_24 <| .cons k21_25 <| .cons k21_26 <| .nil

end VolumeGap.SmallRange
