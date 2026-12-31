/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 35.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k35_1 : block 23 7 1 9 5 9 10 = true := by decide +kernel
theorem k35_2 : block 23 7 1 9 5 19 3 = true := by decide +kernel
theorem k35_3 : block 23 7 1 9 5 22 3 = true := by decide +kernel
theorem k35_4 : block 23 7 1 9 5 25 4 = true := by decide +kernel
theorem k35_5 : block 23 7 1 9 5 29 10 = true := by decide +kernel
theorem k35_6 : block 23 7 1 14 2 14 7 = true := by decide +kernel
theorem k35_7 : block 23 7 1 14 2 21 6 = true := by decide +kernel
theorem k35_8 : block 23 7 1 14 2 27 12 = true := by decide +kernel
theorem k35_9 : block 23 7 1 16 3 16 4 = true := by decide +kernel
theorem k35_10 : block 23 7 1 16 3 20 3 = true := by decide +kernel
theorem k35_11 : block 23 7 1 16 3 23 4 = true := by decide +kernel
theorem k35_12 : block 23 7 1 16 3 27 12 = true := by decide +kernel
theorem k35_13 : block 23 7 1 19 3 19 4 = true := by decide +kernel
theorem k35_14 : block 23 7 1 19 3 23 3 = true := by decide +kernel
theorem k35_15 : block 23 7 1 19 3 26 4 = true := by decide +kernel
theorem k35_16 : block 23 7 1 19 3 30 9 = true := by decide +kernel
theorem k35_17 : block 23 7 1 22 3 22 5 = true := by decide +kernel
theorem k35_18 : block 23 7 1 22 3 27 6 = true := by decide +kernel
theorem k35_19 : block 23 7 1 22 3 33 6 = true := by decide +kernel
theorem k35_20 : block 23 7 1 25 4 25 5 = true := by decide +kernel
theorem k35_21 : block 23 7 1 25 4 30 9 = true := by decide +kernel
theorem k35_22 : block 23 7 1 29 10 29 10 = true := by decide +kernel
theorem k35_23 : block 24 7 0 2 3 2 15 = true := by decide +kernel
theorem k35_24 : block 24 7 0 2 3 17 5 = true := by decide +kernel

/-- The blocks of `S = 23` in this part. -/
def l35_23 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 9, 5, 9, 10), (1, 9, 5, 19, 3), (1, 9, 5, 22, 3), (1, 9, 5, 25, 4), (1, 9, 5, 29, 10), (1, 14, 2, 14, 7),
   (1, 14, 2, 21, 6), (1, 14, 2, 27, 12), (1, 16, 3, 16, 4), (1, 16, 3, 20, 3), (1, 16, 3, 23, 4),
   (1, 16, 3, 27, 12), (1, 19, 3, 19, 4), (1, 19, 3, 23, 3), (1, 19, 3, 26, 4), (1, 19, 3, 30, 9),
   (1, 22, 3, 22, 5), (1, 22, 3, 27, 6), (1, 22, 3, 33, 6), (1, 25, 4, 25, 5), (1, 25, 4, 30, 9),
   (1, 29, 10, 29, 10)]

theorem o35_23 : Ok 23 7 l35_23 :=
  .cons k35_1 <| .cons k35_2 <| .cons k35_3 <| .cons k35_4 <| .cons k35_5 <| .cons k35_6 <| .cons k35_7 <|
  .cons k35_8 <| .cons k35_9 <| .cons k35_10 <| .cons k35_11 <| .cons k35_12 <| .cons k35_13 <| .cons k35_14 <|
  .cons k35_15 <| .cons k35_16 <| .cons k35_17 <| .cons k35_18 <| .cons k35_19 <| .cons k35_20 <| .cons k35_21 <|
  .cons k35_22 <| .nil

/-- The blocks of `S = 24` in this part. -/
def l35_24 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 3, 2, 15), (0, 2, 3, 17, 5)]

theorem o35_24 : Ok 24 7 l35_24 :=
  .cons k35_23 <| .cons k35_24 <| .nil

end VolumeGap.SmallRange
