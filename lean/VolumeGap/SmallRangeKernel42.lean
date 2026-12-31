/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 42.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k42_1 : block 26 7 0 2 4 30 3 = true := by decide +kernel
theorem k42_2 : block 26 7 0 2 4 33 6 = true := by decide +kernel
theorem k42_3 : block 26 7 0 6 3 6 10 = true := by decide +kernel
theorem k42_4 : block 26 7 0 6 3 16 3 = true := by decide +kernel
theorem k42_5 : block 26 7 0 6 3 19 3 = true := by decide +kernel
theorem k42_6 : block 26 7 0 6 3 22 2 = true := by decide +kernel
theorem k42_7 : block 26 7 0 6 3 24 4 = true := by decide +kernel
theorem k42_8 : block 26 7 0 6 3 28 4 = true := by decide +kernel
theorem k42_9 : block 26 7 0 6 3 32 3 = true := by decide +kernel
theorem k42_10 : block 26 7 0 6 3 35 4 = true := by decide +kernel
theorem k42_11 : block 26 7 0 9 3 9 10 = true := by decide +kernel
theorem k42_12 : block 26 7 0 9 3 19 4 = true := by decide +kernel
theorem k42_13 : block 26 7 0 9 3 23 3 = true := by decide +kernel
theorem k42_14 : block 26 7 0 9 3 26 3 = true := by decide +kernel
theorem k42_15 : block 26 7 0 9 3 29 2 = true := by decide +kernel
theorem k42_16 : block 26 7 0 9 3 31 2 = true := by decide +kernel
theorem k42_17 : block 26 7 0 9 3 33 6 = true := by decide +kernel
theorem k42_18 : block 26 7 0 12 2 12 10 = true := by decide +kernel
theorem k42_19 : block 26 7 0 12 2 22 5 = true := by decide +kernel
theorem k42_20 : block 26 7 0 12 2 27 5 = true := by decide +kernel
theorem k42_21 : block 26 7 0 12 2 32 7 = true := by decide +kernel
theorem k42_22 : block 26 7 0 14 2 14 9 = true := by decide +kernel
theorem k42_23 : block 26 7 0 14 2 23 5 = true := by decide +kernel
theorem k42_24 : block 26 7 0 14 2 28 4 = true := by decide +kernel
theorem k42_25 : block 26 7 0 14 2 32 7 = true := by decide +kernel
theorem k42_26 : block 26 7 0 16 2 16 9 = true := by decide +kernel

/-- The blocks of `S = 26` in this part. -/
def l42_26 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 30, 3), (0, 2, 4, 33, 6), (0, 6, 3, 6, 10), (0, 6, 3, 16, 3), (0, 6, 3, 19, 3), (0, 6, 3, 22, 2),
   (0, 6, 3, 24, 4), (0, 6, 3, 28, 4), (0, 6, 3, 32, 3), (0, 6, 3, 35, 4), (0, 9, 3, 9, 10), (0, 9, 3, 19, 4),
   (0, 9, 3, 23, 3), (0, 9, 3, 26, 3), (0, 9, 3, 29, 2), (0, 9, 3, 31, 2), (0, 9, 3, 33, 6), (0, 12, 2, 12, 10),
   (0, 12, 2, 22, 5), (0, 12, 2, 27, 5), (0, 12, 2, 32, 7), (0, 14, 2, 14, 9), (0, 14, 2, 23, 5), (0, 14, 2, 28, 4),
   (0, 14, 2, 32, 7), (0, 16, 2, 16, 9)]

theorem o42_26 : Ok 26 7 l42_26 :=
  .cons k42_1 <| .cons k42_2 <| .cons k42_3 <| .cons k42_4 <| .cons k42_5 <| .cons k42_6 <| .cons k42_7 <|
  .cons k42_8 <| .cons k42_9 <| .cons k42_10 <| .cons k42_11 <| .cons k42_12 <| .cons k42_13 <| .cons k42_14 <|
  .cons k42_15 <| .cons k42_16 <| .cons k42_17 <| .cons k42_18 <| .cons k42_19 <| .cons k42_20 <| .cons k42_21 <|
  .cons k42_22 <| .cons k42_23 <| .cons k42_24 <| .cons k42_25 <| .cons k42_26 <| .nil

end VolumeGap.SmallRange
