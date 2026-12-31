/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 81.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k81_1 : block 38 8 0 2 4 2 14 = true := by decide +kernel
theorem k81_2 : block 38 8 0 2 4 16 3 = true := by decide +kernel
theorem k81_3 : block 38 8 0 2 4 19 2 = true := by decide +kernel
theorem k81_4 : block 38 8 0 2 4 21 2 = true := by decide +kernel
theorem k81_5 : block 38 8 0 2 4 23 2 = true := by decide +kernel
theorem k81_6 : block 38 8 0 2 4 25 2 = true := by decide +kernel
theorem k81_7 : block 38 8 0 2 4 27 2 = true := by decide +kernel
theorem k81_8 : block 38 8 0 2 4 29 2 = true := by decide +kernel
theorem k81_9 : block 38 8 0 2 4 31 2 = true := by decide +kernel
theorem k81_10 : block 38 8 0 2 4 33 3 = true := by decide +kernel
theorem k81_11 : block 38 8 0 2 4 36 3 = true := by decide +kernel
theorem k81_12 : block 38 8 0 6 2 6 11 = true := by decide +kernel
theorem k81_13 : block 38 8 0 6 2 17 4 = true := by decide +kernel
theorem k81_14 : block 38 8 0 6 2 21 3 = true := by decide +kernel
theorem k81_15 : block 38 8 0 6 2 24 2 = true := by decide +kernel
theorem k81_16 : block 38 8 0 6 2 26 2 = true := by decide +kernel
theorem k81_17 : block 38 8 0 6 2 28 3 = true := by decide +kernel
theorem k81_18 : block 38 8 0 6 2 31 3 = true := by decide +kernel
theorem k81_19 : block 38 8 0 6 2 34 5 = true := by decide +kernel
theorem k81_20 : block 38 8 0 8 2 8 10 = true := by decide +kernel
theorem k81_21 : block 38 8 0 8 2 18 3 = true := by decide +kernel
theorem k81_22 : block 38 8 0 8 2 21 4 = true := by decide +kernel
theorem k81_23 : block 38 8 0 8 2 25 2 = true := by decide +kernel
theorem k81_24 : block 38 8 0 8 2 27 2 = true := by decide +kernel
theorem k81_25 : block 38 8 0 8 2 29 4 = true := by decide +kernel
theorem k81_26 : block 38 8 0 8 2 33 6 = true := by decide +kernel
theorem k81_27 : block 38 8 0 10 2 10 8 = true := by decide +kernel
theorem k81_28 : block 38 8 0 10 2 18 3 = true := by decide +kernel
theorem k81_29 : block 38 8 0 10 2 21 4 = true := by decide +kernel
theorem k81_30 : block 38 8 0 10 2 25 3 = true := by decide +kernel

/-- The blocks of `S = 38` in this part. -/
def l81_38 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 14), (0, 2, 4, 16, 3), (0, 2, 4, 19, 2), (0, 2, 4, 21, 2), (0, 2, 4, 23, 2), (0, 2, 4, 25, 2),
   (0, 2, 4, 27, 2), (0, 2, 4, 29, 2), (0, 2, 4, 31, 2), (0, 2, 4, 33, 3), (0, 2, 4, 36, 3), (0, 6, 2, 6, 11),
   (0, 6, 2, 17, 4), (0, 6, 2, 21, 3), (0, 6, 2, 24, 2), (0, 6, 2, 26, 2), (0, 6, 2, 28, 3), (0, 6, 2, 31, 3),
   (0, 6, 2, 34, 5), (0, 8, 2, 8, 10), (0, 8, 2, 18, 3), (0, 8, 2, 21, 4), (0, 8, 2, 25, 2), (0, 8, 2, 27, 2),
   (0, 8, 2, 29, 4), (0, 8, 2, 33, 6), (0, 10, 2, 10, 8), (0, 10, 2, 18, 3), (0, 10, 2, 21, 4), (0, 10, 2, 25, 3)]

theorem o81_38 : Ok 38 8 l81_38 :=
  .cons k81_1 <| .cons k81_2 <| .cons k81_3 <| .cons k81_4 <| .cons k81_5 <| .cons k81_6 <| .cons k81_7 <|
  .cons k81_8 <| .cons k81_9 <| .cons k81_10 <| .cons k81_11 <| .cons k81_12 <| .cons k81_13 <| .cons k81_14 <|
  .cons k81_15 <| .cons k81_16 <| .cons k81_17 <| .cons k81_18 <| .cons k81_19 <| .cons k81_20 <| .cons k81_21 <|
  .cons k81_22 <| .cons k81_23 <| .cons k81_24 <| .cons k81_25 <| .cons k81_26 <| .cons k81_27 <| .cons k81_28 <|
  .cons k81_29 <| .cons k81_30 <| .nil

end VolumeGap.SmallRange
