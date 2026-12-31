/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 43.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k43_1 : block 26 7 0 16 2 25 5 = true := by decide +kernel
theorem k43_2 : block 26 7 0 16 2 30 5 = true := by decide +kernel
theorem k43_3 : block 26 7 0 16 2 35 4 = true := by decide +kernel
theorem k43_4 : block 26 7 0 18 3 18 7 = true := by decide +kernel
theorem k43_5 : block 26 7 0 18 3 25 3 = true := by decide +kernel
theorem k43_6 : block 26 7 0 18 3 28 3 = true := by decide +kernel
theorem k43_7 : block 26 7 0 18 3 31 3 = true := by decide +kernel
theorem k43_8 : block 26 7 0 18 3 34 5 = true := by decide +kernel
theorem k43_9 : block 26 7 0 21 2 21 8 = true := by decide +kernel
theorem k43_10 : block 26 7 0 21 2 29 5 = true := by decide +kernel
theorem k43_11 : block 26 7 0 21 2 34 5 = true := by decide +kernel
theorem k43_12 : block 26 7 0 23 2 23 8 = true := by decide +kernel
theorem k43_13 : block 26 7 0 23 2 31 8 = true := by decide +kernel
theorem k43_14 : block 26 7 0 25 3 25 7 = true := by decide +kernel
theorem k43_15 : block 26 7 0 25 3 32 7 = true := by decide +kernel
theorem k43_16 : block 26 7 0 28 2 28 11 = true := by decide +kernel
theorem k43_17 : block 26 7 0 30 5 30 9 = true := by decide +kernel
theorem k43_18 : block 26 7 0 35 4 35 4 = true := by decide +kernel
theorem k43_19 : block 27 7 0 2 3 2 15 = true := by decide +kernel
theorem k43_20 : block 27 7 0 2 3 17 5 = true := by decide +kernel
theorem k43_21 : block 27 7 0 2 3 22 4 = true := by decide +kernel
theorem k43_22 : block 27 7 0 2 3 26 3 = true := by decide +kernel
theorem k43_23 : block 27 7 0 2 3 29 4 = true := by decide +kernel
theorem k43_24 : block 27 7 0 2 3 33 6 = true := by decide +kernel
theorem k43_25 : block 27 7 0 5 3 5 10 = true := by decide +kernel
theorem k43_26 : block 27 7 0 5 3 15 4 = true := by decide +kernel
theorem k43_27 : block 27 7 0 5 3 19 3 = true := by decide +kernel
theorem k43_28 : block 27 7 0 5 3 22 2 = true := by decide +kernel

/-- The blocks of `S = 26` in this part. -/
def l43_26 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 16, 2, 25, 5), (0, 16, 2, 30, 5), (0, 16, 2, 35, 4), (0, 18, 3, 18, 7), (0, 18, 3, 25, 3), (0, 18, 3, 28, 3),
   (0, 18, 3, 31, 3), (0, 18, 3, 34, 5), (0, 21, 2, 21, 8), (0, 21, 2, 29, 5), (0, 21, 2, 34, 5), (0, 23, 2, 23, 8),
   (0, 23, 2, 31, 8), (0, 25, 3, 25, 7), (0, 25, 3, 32, 7), (0, 28, 2, 28, 11), (0, 30, 5, 30, 9),
   (0, 35, 4, 35, 4)]

theorem o43_26 : Ok 26 7 l43_26 :=
  .cons k43_1 <| .cons k43_2 <| .cons k43_3 <| .cons k43_4 <| .cons k43_5 <| .cons k43_6 <| .cons k43_7 <|
  .cons k43_8 <| .cons k43_9 <| .cons k43_10 <| .cons k43_11 <| .cons k43_12 <| .cons k43_13 <| .cons k43_14 <|
  .cons k43_15 <| .cons k43_16 <| .cons k43_17 <| .cons k43_18 <| .nil

/-- The blocks of `S = 27` in this part. -/
def l43_27 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 3, 2, 15), (0, 2, 3, 17, 5), (0, 2, 3, 22, 4), (0, 2, 3, 26, 3), (0, 2, 3, 29, 4), (0, 2, 3, 33, 6),
   (0, 5, 3, 5, 10), (0, 5, 3, 15, 4), (0, 5, 3, 19, 3), (0, 5, 3, 22, 2)]

theorem o43_27 : Ok 27 7 l43_27 :=
  .cons k43_19 <| .cons k43_20 <| .cons k43_21 <| .cons k43_22 <| .cons k43_23 <| .cons k43_24 <| .cons k43_25 <|
  .cons k43_26 <| .cons k43_27 <| .cons k43_28 <| .nil

end VolumeGap.SmallRange
