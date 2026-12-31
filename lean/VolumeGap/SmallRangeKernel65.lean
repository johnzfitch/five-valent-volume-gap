/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 65.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k65_1 : block 33 8 0 17 1 28 3 = true := by decide +kernel
theorem k65_2 : block 33 8 0 17 1 31 4 = true := by decide +kernel
theorem k65_3 : block 33 8 0 17 1 35 4 = true := by decide +kernel
theorem k65_4 : block 33 8 0 18 1 18 6 = true := by decide +kernel
theorem k65_5 : block 33 8 0 18 1 24 3 = true := by decide +kernel
theorem k65_6 : block 33 8 0 18 1 27 3 = true := by decide +kernel
theorem k65_7 : block 33 8 0 18 1 30 4 = true := by decide +kernel
theorem k65_8 : block 33 8 0 18 1 34 5 = true := by decide +kernel
theorem k65_9 : block 33 8 0 19 1 19 5 = true := by decide +kernel
theorem k65_10 : block 33 8 0 19 1 24 3 = true := by decide +kernel
theorem k65_11 : block 33 8 0 19 1 27 3 = true := by decide +kernel
theorem k65_12 : block 33 8 0 19 1 30 3 = true := by decide +kernel
theorem k65_13 : block 33 8 0 19 1 33 6 = true := by decide +kernel
theorem k65_14 : block 33 8 0 20 1 20 5 = true := by decide +kernel
theorem k65_15 : block 33 8 0 20 1 25 3 = true := by decide +kernel
theorem k65_16 : block 33 8 0 20 1 28 3 = true := by decide +kernel
theorem k65_17 : block 33 8 0 20 1 31 4 = true := by decide +kernel
theorem k65_18 : block 33 8 0 20 1 35 4 = true := by decide +kernel
theorem k65_19 : block 33 8 0 21 1 21 5 = true := by decide +kernel
theorem k65_20 : block 33 8 0 21 1 26 3 = true := by decide +kernel
theorem k65_21 : block 33 8 0 21 1 29 3 = true := by decide +kernel
theorem k65_22 : block 33 8 0 21 1 32 5 = true := by decide +kernel
theorem k65_23 : block 33 8 0 21 1 37 2 = true := by decide +kernel
theorem k65_24 : block 33 8 0 22 1 22 4 = true := by decide +kernel
theorem k65_25 : block 33 8 0 22 1 26 3 = true := by decide +kernel
theorem k65_26 : block 33 8 0 22 1 29 3 = true := by decide +kernel
theorem k65_27 : block 33 8 0 22 1 32 5 = true := by decide +kernel
theorem k65_28 : block 33 8 0 22 1 37 2 = true := by decide +kernel
theorem k65_29 : block 33 8 0 23 1 23 4 = true := by decide +kernel
theorem k65_30 : block 33 8 0 23 1 27 4 = true := by decide +kernel
theorem k65_31 : block 33 8 0 23 1 31 4 = true := by decide +kernel
theorem k65_32 : block 33 8 0 23 1 35 4 = true := by decide +kernel
theorem k65_33 : block 33 8 0 24 1 24 4 = true := by decide +kernel
theorem k65_34 : block 33 8 0 24 1 28 4 = true := by decide +kernel

/-- The blocks of `S = 33` in this part. -/
def l65_33 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 17, 1, 28, 3), (0, 17, 1, 31, 4), (0, 17, 1, 35, 4), (0, 18, 1, 18, 6), (0, 18, 1, 24, 3), (0, 18, 1, 27, 3),
   (0, 18, 1, 30, 4), (0, 18, 1, 34, 5), (0, 19, 1, 19, 5), (0, 19, 1, 24, 3), (0, 19, 1, 27, 3), (0, 19, 1, 30, 3),
   (0, 19, 1, 33, 6), (0, 20, 1, 20, 5), (0, 20, 1, 25, 3), (0, 20, 1, 28, 3), (0, 20, 1, 31, 4), (0, 20, 1, 35, 4),
   (0, 21, 1, 21, 5), (0, 21, 1, 26, 3), (0, 21, 1, 29, 3), (0, 21, 1, 32, 5), (0, 21, 1, 37, 2), (0, 22, 1, 22, 4),
   (0, 22, 1, 26, 3), (0, 22, 1, 29, 3), (0, 22, 1, 32, 5), (0, 22, 1, 37, 2), (0, 23, 1, 23, 4), (0, 23, 1, 27, 4),
   (0, 23, 1, 31, 4), (0, 23, 1, 35, 4), (0, 24, 1, 24, 4), (0, 24, 1, 28, 4)]

theorem o65_33 : Ok 33 8 l65_33 :=
  .cons k65_1 <| .cons k65_2 <| .cons k65_3 <| .cons k65_4 <| .cons k65_5 <| .cons k65_6 <| .cons k65_7 <|
  .cons k65_8 <| .cons k65_9 <| .cons k65_10 <| .cons k65_11 <| .cons k65_12 <| .cons k65_13 <| .cons k65_14 <|
  .cons k65_15 <| .cons k65_16 <| .cons k65_17 <| .cons k65_18 <| .cons k65_19 <| .cons k65_20 <| .cons k65_21 <|
  .cons k65_22 <| .cons k65_23 <| .cons k65_24 <| .cons k65_25 <| .cons k65_26 <| .cons k65_27 <| .cons k65_28 <|
  .cons k65_29 <| .cons k65_30 <| .cons k65_31 <| .cons k65_32 <| .cons k65_33 <| .cons k65_34 <| .nil

end VolumeGap.SmallRange
