/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 11.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k11_1 : block 13 6 0 25 3 32 7 = true := by decide +kernel
theorem k11_2 : block 13 6 0 28 3 28 11 = true := by decide +kernel
theorem k11_3 : block 13 6 0 31 8 31 8 = true := by decide +kernel
theorem k11_4 : block 13 6 1 2 8 2 16 = true := by decide +kernel
theorem k11_5 : block 13 6 1 2 8 18 6 = true := by decide +kernel
theorem k11_6 : block 13 6 1 2 8 24 15 = true := by decide +kernel
theorem k11_7 : block 13 6 1 10 4 10 8 = true := by decide +kernel
theorem k11_8 : block 13 6 1 10 4 18 6 = true := by decide +kernel
theorem k11_9 : block 13 6 1 10 4 24 15 = true := by decide +kernel
theorem k11_10 : block 13 6 1 14 4 14 6 = true := by decide +kernel
theorem k11_11 : block 13 6 1 14 4 20 6 = true := by decide +kernel
theorem k11_12 : block 13 6 1 14 4 26 13 = true := by decide +kernel
theorem k11_13 : block 13 6 1 18 4 18 7 = true := by decide +kernel
theorem k11_14 : block 13 6 1 18 4 25 14 = true := by decide +kernel
theorem k11_15 : block 13 6 1 22 3 22 17 = true := by decide +kernel
theorem k11_16 : block 13 6 1 25 6 25 14 = true := by decide +kernel
theorem k11_17 : block 13 6 1 31 8 31 8 = true := by decide +kernel
theorem k11_18 : block 14 6 0 2 7 2 17 = true := by decide +kernel

/-- The blocks of `S = 13` in this part. -/
def l11_13 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 25, 3, 32, 7), (0, 28, 3, 28, 11), (0, 31, 8, 31, 8), (1, 2, 8, 2, 16), (1, 2, 8, 18, 6), (1, 2, 8, 24, 15),
   (1, 10, 4, 10, 8), (1, 10, 4, 18, 6), (1, 10, 4, 24, 15), (1, 14, 4, 14, 6), (1, 14, 4, 20, 6),
   (1, 14, 4, 26, 13), (1, 18, 4, 18, 7), (1, 18, 4, 25, 14), (1, 22, 3, 22, 17), (1, 25, 6, 25, 14),
   (1, 31, 8, 31, 8)]

theorem o11_13 : Ok 13 6 l11_13 :=
  .cons k11_1 <| .cons k11_2 <| .cons k11_3 <| .cons k11_4 <| .cons k11_5 <| .cons k11_6 <| .cons k11_7 <|
  .cons k11_8 <| .cons k11_9 <| .cons k11_10 <| .cons k11_11 <| .cons k11_12 <| .cons k11_13 <| .cons k11_14 <|
  .cons k11_15 <| .cons k11_16 <| .cons k11_17 <| .nil

/-- The blocks of `S = 14` in this part. -/
def l11_14 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 7, 2, 17)]

theorem o11_14 : Ok 14 6 l11_14 :=
  .cons k11_18 <| .nil

end VolumeGap.SmallRange
