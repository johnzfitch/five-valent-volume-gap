/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 32.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k32_1 : block 23 7 0 2 3 23 4 = true := by decide +kernel
theorem k32_2 : block 23 7 0 2 3 27 3 = true := by decide +kernel
theorem k32_3 : block 23 7 0 2 3 30 3 = true := by decide +kernel
theorem k32_4 : block 23 7 0 2 3 33 6 = true := by decide +kernel
theorem k32_5 : block 23 7 0 5 3 5 10 = true := by decide +kernel
theorem k32_6 : block 23 7 0 5 3 15 4 = true := by decide +kernel
theorem k32_7 : block 23 7 0 5 3 19 4 = true := by decide +kernel
theorem k32_8 : block 23 7 0 5 3 23 3 = true := by decide +kernel
theorem k32_9 : block 23 7 0 5 3 26 3 = true := by decide +kernel
theorem k32_10 : block 23 7 0 5 3 29 2 = true := by decide +kernel
theorem k32_11 : block 23 7 0 5 3 31 2 = true := by decide +kernel
theorem k32_12 : block 23 7 0 5 3 33 6 = true := by decide +kernel
theorem k32_13 : block 23 7 0 8 2 8 12 = true := by decide +kernel
theorem k32_14 : block 23 7 0 8 2 20 4 = true := by decide +kernel
theorem k32_15 : block 23 7 0 8 2 24 2 = true := by decide +kernel
theorem k32_16 : block 23 7 0 8 2 26 2 = true := by decide +kernel
theorem k32_17 : block 23 7 0 8 2 28 4 = true := by decide +kernel
theorem k32_18 : block 23 7 0 8 2 32 7 = true := by decide +kernel
theorem k32_19 : block 23 7 0 10 2 10 7 = true := by decide +kernel
theorem k32_20 : block 23 7 0 10 2 17 3 = true := by decide +kernel
theorem k32_21 : block 23 7 0 10 2 20 3 = true := by decide +kernel
theorem k32_22 : block 23 7 0 10 2 23 3 = true := by decide +kernel
theorem k32_23 : block 23 7 0 10 2 26 3 = true := by decide +kernel
theorem k32_24 : block 23 7 0 10 2 29 3 = true := by decide +kernel
theorem k32_25 : block 23 7 0 10 2 32 7 = true := by decide +kernel
theorem k32_26 : block 23 7 0 12 2 12 7 = true := by decide +kernel
theorem k32_27 : block 23 7 0 12 2 19 3 = true := by decide +kernel

/-- The blocks of `S = 23` in this part. -/
def l32_23 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 3, 23, 4), (0, 2, 3, 27, 3), (0, 2, 3, 30, 3), (0, 2, 3, 33, 6), (0, 5, 3, 5, 10), (0, 5, 3, 15, 4),
   (0, 5, 3, 19, 4), (0, 5, 3, 23, 3), (0, 5, 3, 26, 3), (0, 5, 3, 29, 2), (0, 5, 3, 31, 2), (0, 5, 3, 33, 6),
   (0, 8, 2, 8, 12), (0, 8, 2, 20, 4), (0, 8, 2, 24, 2), (0, 8, 2, 26, 2), (0, 8, 2, 28, 4), (0, 8, 2, 32, 7),
   (0, 10, 2, 10, 7), (0, 10, 2, 17, 3), (0, 10, 2, 20, 3), (0, 10, 2, 23, 3), (0, 10, 2, 26, 3), (0, 10, 2, 29, 3),
   (0, 10, 2, 32, 7), (0, 12, 2, 12, 7), (0, 12, 2, 19, 3)]

theorem o32_23 : Ok 23 7 l32_23 :=
  .cons k32_1 <| .cons k32_2 <| .cons k32_3 <| .cons k32_4 <| .cons k32_5 <| .cons k32_6 <| .cons k32_7 <|
  .cons k32_8 <| .cons k32_9 <| .cons k32_10 <| .cons k32_11 <| .cons k32_12 <| .cons k32_13 <| .cons k32_14 <|
  .cons k32_15 <| .cons k32_16 <| .cons k32_17 <| .cons k32_18 <| .cons k32_19 <| .cons k32_20 <| .cons k32_21 <|
  .cons k32_22 <| .cons k32_23 <| .cons k32_24 <| .cons k32_25 <| .cons k32_26 <| .cons k32_27 <| .nil

end VolumeGap.SmallRange
