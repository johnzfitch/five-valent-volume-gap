/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 82.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k82_1 : block 38 8 0 10 2 28 3 = true := by decide +kernel
theorem k82_2 : block 38 8 0 10 2 31 4 = true := by decide +kernel
theorem k82_3 : block 38 8 0 10 2 35 4 = true := by decide +kernel
theorem k82_4 : block 38 8 0 12 2 12 9 = true := by decide +kernel
theorem k82_5 : block 38 8 0 12 2 21 4 = true := by decide +kernel
theorem k82_6 : block 38 8 0 12 2 25 3 = true := by decide +kernel
theorem k82_7 : block 38 8 0 12 2 28 3 = true := by decide +kernel
theorem k82_8 : block 38 8 0 12 2 31 3 = true := by decide +kernel
theorem k82_9 : block 38 8 0 12 2 34 5 = true := by decide +kernel
theorem k82_10 : block 38 8 0 14 2 14 8 = true := by decide +kernel
theorem k82_11 : block 38 8 0 14 2 22 4 = true := by decide +kernel
theorem k82_12 : block 38 8 0 14 2 26 3 = true := by decide +kernel
theorem k82_13 : block 38 8 0 14 2 29 3 = true := by decide +kernel
theorem k82_14 : block 38 8 0 14 2 32 4 = true := by decide +kernel
theorem k82_15 : block 38 8 0 14 2 36 3 = true := by decide +kernel
theorem k82_16 : block 38 8 0 16 2 16 7 = true := by decide +kernel
theorem k82_17 : block 38 8 0 16 2 23 3 = true := by decide +kernel
theorem k82_18 : block 38 8 0 16 2 26 3 = true := by decide +kernel
theorem k82_19 : block 38 8 0 16 2 29 3 = true := by decide +kernel
theorem k82_20 : block 38 8 0 16 2 32 3 = true := by decide +kernel
theorem k82_21 : block 38 8 0 16 2 35 4 = true := by decide +kernel
theorem k82_22 : block 38 8 0 18 2 18 7 = true := by decide +kernel
theorem k82_23 : block 38 8 0 18 2 25 3 = true := by decide +kernel
theorem k82_24 : block 38 8 0 18 2 28 3 = true := by decide +kernel
theorem k82_25 : block 38 8 0 18 2 31 3 = true := by decide +kernel
theorem k82_26 : block 38 8 0 18 2 34 5 = true := by decide +kernel
theorem k82_27 : block 38 8 0 20 2 20 6 = true := by decide +kernel

/-- The blocks of `S = 38` in this part. -/
def l82_38 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 10, 2, 28, 3), (0, 10, 2, 31, 4), (0, 10, 2, 35, 4), (0, 12, 2, 12, 9), (0, 12, 2, 21, 4), (0, 12, 2, 25, 3),
   (0, 12, 2, 28, 3), (0, 12, 2, 31, 3), (0, 12, 2, 34, 5), (0, 14, 2, 14, 8), (0, 14, 2, 22, 4), (0, 14, 2, 26, 3),
   (0, 14, 2, 29, 3), (0, 14, 2, 32, 4), (0, 14, 2, 36, 3), (0, 16, 2, 16, 7), (0, 16, 2, 23, 3), (0, 16, 2, 26, 3),
   (0, 16, 2, 29, 3), (0, 16, 2, 32, 3), (0, 16, 2, 35, 4), (0, 18, 2, 18, 7), (0, 18, 2, 25, 3), (0, 18, 2, 28, 3),
   (0, 18, 2, 31, 3), (0, 18, 2, 34, 5), (0, 20, 2, 20, 6)]

theorem o82_38 : Ok 38 8 l82_38 :=
  .cons k82_1 <| .cons k82_2 <| .cons k82_3 <| .cons k82_4 <| .cons k82_5 <| .cons k82_6 <| .cons k82_7 <|
  .cons k82_8 <| .cons k82_9 <| .cons k82_10 <| .cons k82_11 <| .cons k82_12 <| .cons k82_13 <| .cons k82_14 <|
  .cons k82_15 <| .cons k82_16 <| .cons k82_17 <| .cons k82_18 <| .cons k82_19 <| .cons k82_20 <| .cons k82_21 <|
  .cons k82_22 <| .cons k82_23 <| .cons k82_24 <| .cons k82_25 <| .cons k82_26 <| .cons k82_27 <| .nil

end VolumeGap.SmallRange
