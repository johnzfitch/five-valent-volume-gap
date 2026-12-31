/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 12.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k12_1 : block 14 6 0 2 7 19 6 = true := by decide +kernel
theorem k12_2 : block 14 6 0 2 7 25 5 = true := by decide +kernel
theorem k12_3 : block 14 6 0 2 7 30 9 = true := by decide +kernel
theorem k12_4 : block 14 6 0 9 5 9 12 = true := by decide +kernel
theorem k12_5 : block 14 6 0 9 5 21 5 = true := by decide +kernel
theorem k12_6 : block 14 6 0 9 5 26 5 = true := by decide +kernel
theorem k12_7 : block 14 6 0 9 5 31 8 = true := by decide +kernel
theorem k12_8 : block 14 6 0 14 4 14 11 = true := by decide +kernel
theorem k12_9 : block 14 6 0 14 4 25 6 = true := by decide +kernel
theorem k12_10 : block 14 6 0 14 4 31 8 = true := by decide +kernel
theorem k12_11 : block 14 6 0 18 3 18 12 = true := by decide +kernel
theorem k12_12 : block 14 6 0 18 3 30 9 = true := by decide +kernel
theorem k12_13 : block 14 6 0 21 5 21 10 = true := by decide +kernel
theorem k12_14 : block 14 6 0 21 5 31 8 = true := by decide +kernel
theorem k12_15 : block 14 6 0 26 6 26 13 = true := by decide +kernel
theorem k12_16 : block 14 6 0 32 7 32 7 = true := by decide +kernel
theorem k12_17 : block 15 6 0 2 5 2 16 = true := by decide +kernel
theorem k12_18 : block 15 6 0 2 5 18 5 = true := by decide +kernel

/-- The blocks of `S = 14` in this part. -/
def l12_14 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 7, 19, 6), (0, 2, 7, 25, 5), (0, 2, 7, 30, 9), (0, 9, 5, 9, 12), (0, 9, 5, 21, 5), (0, 9, 5, 26, 5),
   (0, 9, 5, 31, 8), (0, 14, 4, 14, 11), (0, 14, 4, 25, 6), (0, 14, 4, 31, 8), (0, 18, 3, 18, 12),
   (0, 18, 3, 30, 9), (0, 21, 5, 21, 10), (0, 21, 5, 31, 8), (0, 26, 6, 26, 13), (0, 32, 7, 32, 7)]

theorem o12_14 : Ok 14 6 l12_14 :=
  .cons k12_1 <| .cons k12_2 <| .cons k12_3 <| .cons k12_4 <| .cons k12_5 <| .cons k12_6 <| .cons k12_7 <|
  .cons k12_8 <| .cons k12_9 <| .cons k12_10 <| .cons k12_11 <| .cons k12_12 <| .cons k12_13 <| .cons k12_14 <|
  .cons k12_15 <| .cons k12_16 <| .nil

/-- The blocks of `S = 15` in this part. -/
def l12_15 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 5, 2, 16), (0, 2, 5, 18, 5)]

theorem o12_15 : Ok 15 6 l12_15 :=
  .cons k12_17 <| .cons k12_18 <| .nil

end VolumeGap.SmallRange
