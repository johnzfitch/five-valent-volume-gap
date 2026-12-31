/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 38.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k38_1 : block 25 7 0 5 3 26 3 = true := by decide +kernel
theorem k38_2 : block 25 7 0 5 3 29 3 = true := by decide +kernel
theorem k38_3 : block 25 7 0 5 3 32 2 = true := by decide +kernel
theorem k38_4 : block 25 7 0 5 3 34 5 = true := by decide +kernel
theorem k38_5 : block 25 7 0 8 2 8 10 = true := by decide +kernel
theorem k38_6 : block 25 7 0 8 2 18 3 = true := by decide +kernel
theorem k38_7 : block 25 7 0 8 2 21 4 = true := by decide +kernel
theorem k38_8 : block 25 7 0 8 2 25 3 = true := by decide +kernel
theorem k38_9 : block 25 7 0 8 2 28 2 = true := by decide +kernel
theorem k38_10 : block 25 7 0 8 2 30 2 = true := by decide +kernel
theorem k38_11 : block 25 7 0 8 2 32 7 = true := by decide +kernel
theorem k38_12 : block 25 7 0 10 2 10 10 = true := by decide +kernel
theorem k38_13 : block 25 7 0 10 2 20 3 = true := by decide +kernel
theorem k38_14 : block 25 7 0 10 2 23 3 = true := by decide +kernel
theorem k38_15 : block 25 7 0 10 2 26 3 = true := by decide +kernel
theorem k38_16 : block 25 7 0 10 2 29 3 = true := by decide +kernel
theorem k38_17 : block 25 7 0 10 2 32 5 = true := by decide +kernel
theorem k38_18 : block 25 7 0 10 2 37 2 = true := by decide +kernel
theorem k38_19 : block 25 7 0 12 2 12 7 = true := by decide +kernel
theorem k38_20 : block 25 7 0 12 2 19 3 = true := by decide +kernel
theorem k38_21 : block 25 7 0 12 2 22 2 = true := by decide +kernel
theorem k38_22 : block 25 7 0 12 2 24 2 = true := by decide +kernel
theorem k38_23 : block 25 7 0 12 2 26 2 = true := by decide +kernel
theorem k38_24 : block 25 7 0 12 2 28 2 = true := by decide +kernel
theorem k38_25 : block 25 7 0 12 2 30 3 = true := by decide +kernel
theorem k38_26 : block 25 7 0 12 2 33 6 = true := by decide +kernel
theorem k38_27 : block 25 7 0 14 2 14 5 = true := by decide +kernel

/-- The blocks of `S = 25` in this part. -/
def l38_25 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 5, 3, 26, 3), (0, 5, 3, 29, 3), (0, 5, 3, 32, 2), (0, 5, 3, 34, 5), (0, 8, 2, 8, 10), (0, 8, 2, 18, 3),
   (0, 8, 2, 21, 4), (0, 8, 2, 25, 3), (0, 8, 2, 28, 2), (0, 8, 2, 30, 2), (0, 8, 2, 32, 7), (0, 10, 2, 10, 10),
   (0, 10, 2, 20, 3), (0, 10, 2, 23, 3), (0, 10, 2, 26, 3), (0, 10, 2, 29, 3), (0, 10, 2, 32, 5), (0, 10, 2, 37, 2),
   (0, 12, 2, 12, 7), (0, 12, 2, 19, 3), (0, 12, 2, 22, 2), (0, 12, 2, 24, 2), (0, 12, 2, 26, 2), (0, 12, 2, 28, 2),
   (0, 12, 2, 30, 3), (0, 12, 2, 33, 6), (0, 14, 2, 14, 5)]

theorem o38_25 : Ok 25 7 l38_25 :=
  .cons k38_1 <| .cons k38_2 <| .cons k38_3 <| .cons k38_4 <| .cons k38_5 <| .cons k38_6 <| .cons k38_7 <|
  .cons k38_8 <| .cons k38_9 <| .cons k38_10 <| .cons k38_11 <| .cons k38_12 <| .cons k38_13 <| .cons k38_14 <|
  .cons k38_15 <| .cons k38_16 <| .cons k38_17 <| .cons k38_18 <| .cons k38_19 <| .cons k38_20 <| .cons k38_21 <|
  .cons k38_22 <| .cons k38_23 <| .cons k38_24 <| .cons k38_25 <| .cons k38_26 <| .cons k38_27 <| .nil

end VolumeGap.SmallRange
