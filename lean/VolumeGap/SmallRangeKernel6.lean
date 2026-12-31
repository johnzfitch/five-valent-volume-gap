/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 6.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k6_1 : block 10 5 0 21 4 21 18 = true := by decide +kernel
theorem k6_2 : block 10 5 0 25 14 25 14 = true := by decide +kernel
theorem k6_3 : block 11 5 0 2 5 2 17 = true := by decide +kernel
theorem k6_4 : block 11 5 0 2 5 19 6 = true := by decide +kernel
theorem k6_5 : block 11 5 0 2 5 25 6 = true := by decide +kernel
theorem k6_6 : block 11 5 0 2 5 31 8 = true := by decide +kernel
theorem k6_7 : block 11 5 0 7 3 7 11 = true := by decide +kernel
theorem k6_8 : block 11 5 0 7 3 18 6 = true := by decide +kernel
theorem k6_9 : block 11 5 0 7 3 24 6 = true := by decide +kernel
theorem k6_10 : block 11 5 0 7 3 30 9 = true := by decide +kernel
theorem k6_11 : block 11 5 0 10 2 10 10 = true := by decide +kernel
theorem k6_12 : block 11 5 0 10 2 20 7 = true := by decide +kernel
theorem k6_13 : block 11 5 0 10 2 27 12 = true := by decide +kernel
theorem k6_14 : block 11 5 0 12 3 12 7 = true := by decide +kernel
theorem k6_15 : block 11 5 0 12 3 19 4 = true := by decide +kernel
theorem k6_16 : block 11 5 0 12 3 23 4 = true := by decide +kernel

/-- The blocks of `S = 10` in this part. -/
def l6_10 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 21, 4, 21, 18), (0, 25, 14, 25, 14)]

theorem o6_10 : Ok 10 5 l6_10 :=
  .cons k6_1 <| .cons k6_2 <| .nil

/-- The blocks of `S = 11` in this part. -/
def l6_11 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 5, 2, 17), (0, 2, 5, 19, 6), (0, 2, 5, 25, 6), (0, 2, 5, 31, 8), (0, 7, 3, 7, 11), (0, 7, 3, 18, 6),
   (0, 7, 3, 24, 6), (0, 7, 3, 30, 9), (0, 10, 2, 10, 10), (0, 10, 2, 20, 7), (0, 10, 2, 27, 12), (0, 12, 3, 12, 7),
   (0, 12, 3, 19, 4), (0, 12, 3, 23, 4)]

theorem o6_11 : Ok 11 5 l6_11 :=
  .cons k6_3 <| .cons k6_4 <| .cons k6_5 <| .cons k6_6 <| .cons k6_7 <| .cons k6_8 <| .cons k6_9 <| .cons k6_10 <|
  .cons k6_11 <| .cons k6_12 <| .cons k6_13 <| .cons k6_14 <| .cons k6_15 <| .cons k6_16 <| .nil

end VolumeGap.SmallRange
