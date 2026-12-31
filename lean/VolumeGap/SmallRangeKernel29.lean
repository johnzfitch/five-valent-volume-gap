/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 29.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k29_1 : block 21 7 0 25 3 25 4 = true := by decide +kernel
theorem k29_2 : block 21 7 0 25 3 29 3 = true := by decide +kernel
theorem k29_3 : block 21 7 0 25 3 32 3 = true := by decide +kernel
theorem k29_4 : block 21 7 0 25 3 35 4 = true := by decide +kernel
theorem k29_5 : block 21 7 0 28 3 28 5 = true := by decide +kernel
theorem k29_6 : block 21 7 0 28 3 33 6 = true := by decide +kernel
theorem k29_7 : block 21 7 0 31 8 31 8 = true := by decide +kernel
theorem k29_8 : block 21 7 1 2 6 2 21 = true := by decide +kernel
theorem k29_9 : block 21 7 1 2 6 23 4 = true := by decide +kernel
theorem k29_10 : block 21 7 1 2 6 27 12 = true := by decide +kernel
theorem k29_11 : block 21 7 1 8 4 8 12 = true := by decide +kernel
theorem k29_12 : block 21 7 1 8 4 20 5 = true := by decide +kernel
theorem k29_13 : block 21 7 1 8 4 25 3 = true := by decide +kernel
theorem k29_14 : block 21 7 1 8 4 28 7 = true := by decide +kernel
theorem k29_15 : block 21 7 1 8 4 35 4 = true := by decide +kernel
theorem k29_16 : block 21 7 1 12 4 12 6 = true := by decide +kernel
theorem k29_17 : block 21 7 1 12 4 18 3 = true := by decide +kernel
theorem k29_18 : block 21 7 1 12 4 21 3 = true := by decide +kernel
theorem k29_19 : block 21 7 1 12 4 24 4 = true := by decide +kernel
theorem k29_20 : block 21 7 1 12 4 28 11 = true := by decide +kernel
theorem k29_21 : block 21 7 1 16 3 16 5 = true := by decide +kernel
theorem k29_22 : block 21 7 1 16 3 21 3 = true := by decide +kernel
theorem k29_23 : block 21 7 1 16 3 24 5 = true := by decide +kernel
theorem k29_24 : block 21 7 1 16 3 29 10 = true := by decide +kernel
theorem k29_25 : block 21 7 1 19 3 19 4 = true := by decide +kernel

/-- The blocks of `S = 21` in this part. -/
def l29_21 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 25, 3, 25, 4), (0, 25, 3, 29, 3), (0, 25, 3, 32, 3), (0, 25, 3, 35, 4), (0, 28, 3, 28, 5), (0, 28, 3, 33, 6),
   (0, 31, 8, 31, 8), (1, 2, 6, 2, 21), (1, 2, 6, 23, 4), (1, 2, 6, 27, 12), (1, 8, 4, 8, 12), (1, 8, 4, 20, 5),
   (1, 8, 4, 25, 3), (1, 8, 4, 28, 7), (1, 8, 4, 35, 4), (1, 12, 4, 12, 6), (1, 12, 4, 18, 3), (1, 12, 4, 21, 3),
   (1, 12, 4, 24, 4), (1, 12, 4, 28, 11), (1, 16, 3, 16, 5), (1, 16, 3, 21, 3), (1, 16, 3, 24, 5),
   (1, 16, 3, 29, 10), (1, 19, 3, 19, 4)]

theorem o29_21 : Ok 21 7 l29_21 :=
  .cons k29_1 <| .cons k29_2 <| .cons k29_3 <| .cons k29_4 <| .cons k29_5 <| .cons k29_6 <| .cons k29_7 <|
  .cons k29_8 <| .cons k29_9 <| .cons k29_10 <| .cons k29_11 <| .cons k29_12 <| .cons k29_13 <| .cons k29_14 <|
  .cons k29_15 <| .cons k29_16 <| .cons k29_17 <| .cons k29_18 <| .cons k29_19 <| .cons k29_20 <| .cons k29_21 <|
  .cons k29_22 <| .cons k29_23 <| .cons k29_24 <| .cons k29_25 <| .nil

end VolumeGap.SmallRange
