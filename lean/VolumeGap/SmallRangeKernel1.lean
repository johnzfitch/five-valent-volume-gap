/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 1.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k1_1 : block 6 4 0 2 6 2 37 = true := by decide +kernel
theorem k1_2 : block 6 4 0 8 9 8 18 = true := by decide +kernel
theorem k1_3 : block 6 4 0 8 9 26 13 = true := by decide +kernel
theorem k1_4 : block 6 4 0 17 7 17 22 = true := by decide +kernel
theorem k1_5 : block 6 4 0 24 15 24 15 = true := by decide +kernel
theorem k1_6 : block 7 4 0 2 4 2 22 = true := by decide +kernel
theorem k1_7 : block 7 4 0 2 4 24 15 = true := by decide +kernel
theorem k1_8 : block 7 4 0 6 4 6 13 = true := by decide +kernel
theorem k1_9 : block 7 4 0 6 4 19 7 = true := by decide +kernel
theorem k1_10 : block 7 4 0 6 4 26 13 = true := by decide +kernel
theorem k1_11 : block 7 4 0 10 3 10 11 = true := by decide +kernel
theorem k1_12 : block 7 4 0 10 3 21 8 = true := by decide +kernel
theorem k1_13 : block 7 4 0 10 3 29 10 = true := by decide +kernel

/-- The blocks of `S = 6` in this part. -/
def l1_6 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 6, 2, 37), (0, 8, 9, 8, 18), (0, 8, 9, 26, 13), (0, 17, 7, 17, 22), (0, 24, 15, 24, 15)]

theorem o1_6 : Ok 6 4 l1_6 :=
  .cons k1_1 <| .cons k1_2 <| .cons k1_3 <| .cons k1_4 <| .cons k1_5 <| .nil

/-- The blocks of `S = 7` in this part. -/
def l1_7 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 22), (0, 2, 4, 24, 15), (0, 6, 4, 6, 13), (0, 6, 4, 19, 7), (0, 6, 4, 26, 13), (0, 10, 3, 10, 11),
   (0, 10, 3, 21, 8), (0, 10, 3, 29, 10)]

theorem o1_7 : Ok 7 4 l1_7 :=
  .cons k1_6 <| .cons k1_7 <| .cons k1_8 <| .cons k1_9 <| .cons k1_10 <| .cons k1_11 <| .cons k1_12 <|
  .cons k1_13 <| .nil

end VolumeGap.SmallRange
