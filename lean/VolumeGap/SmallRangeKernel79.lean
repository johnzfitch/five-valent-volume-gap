/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 79.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k79_1 : block 37 8 0 21 1 21 5 = true := by decide +kernel
theorem k79_2 : block 37 8 0 21 1 26 3 = true := by decide +kernel
theorem k79_3 : block 37 8 0 21 1 29 3 = true := by decide +kernel
theorem k79_4 : block 37 8 0 21 1 32 4 = true := by decide +kernel
theorem k79_5 : block 37 8 0 21 1 36 3 = true := by decide +kernel
theorem k79_6 : block 37 8 0 22 1 22 4 = true := by decide +kernel
theorem k79_7 : block 37 8 0 22 1 26 3 = true := by decide +kernel
theorem k79_8 : block 37 8 0 22 1 29 3 = true := by decide +kernel
theorem k79_9 : block 37 8 0 22 1 32 4 = true := by decide +kernel
theorem k79_10 : block 37 8 0 22 1 36 3 = true := by decide +kernel
theorem k79_11 : block 37 8 0 23 1 23 4 = true := by decide +kernel
theorem k79_12 : block 37 8 0 23 1 27 3 = true := by decide +kernel
theorem k79_13 : block 37 8 0 23 1 30 3 = true := by decide +kernel
theorem k79_14 : block 37 8 0 23 1 33 6 = true := by decide +kernel
theorem k79_15 : block 37 8 0 24 1 24 4 = true := by decide +kernel
theorem k79_16 : block 37 8 0 24 1 28 3 = true := by decide +kernel
theorem k79_17 : block 37 8 0 24 1 31 4 = true := by decide +kernel
theorem k79_18 : block 37 8 0 24 1 35 4 = true := by decide +kernel
theorem k79_19 : block 37 8 0 25 2 25 3 = true := by decide +kernel
theorem k79_20 : block 37 8 0 25 2 28 2 = true := by decide +kernel
theorem k79_21 : block 37 8 0 25 2 30 2 = true := by decide +kernel
theorem k79_22 : block 37 8 0 25 2 32 2 = true := by decide +kernel
theorem k79_23 : block 37 8 0 25 2 34 3 = true := by decide +kernel
theorem k79_24 : block 37 8 0 25 2 37 2 = true := by decide +kernel
theorem k79_25 : block 37 8 0 27 2 27 3 = true := by decide +kernel
theorem k79_26 : block 37 8 0 27 2 30 2 = true := by decide +kernel
theorem k79_27 : block 37 8 0 27 2 32 2 = true := by decide +kernel
theorem k79_28 : block 37 8 0 27 2 34 5 = true := by decide +kernel
theorem k79_29 : block 37 8 0 29 2 29 4 = true := by decide +kernel
theorem k79_30 : block 37 8 0 29 2 33 3 = true := by decide +kernel
theorem k79_31 : block 37 8 0 29 2 36 3 = true := by decide +kernel
theorem k79_32 : block 37 8 0 31 3 31 4 = true := by decide +kernel
theorem k79_33 : block 37 8 0 31 3 35 4 = true := by decide +kernel
theorem k79_34 : block 37 8 0 34 5 34 5 = true := by decide +kernel

/-- The blocks of `S = 37` in this part. -/
def l79_37 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 21, 1, 21, 5), (0, 21, 1, 26, 3), (0, 21, 1, 29, 3), (0, 21, 1, 32, 4), (0, 21, 1, 36, 3), (0, 22, 1, 22, 4),
   (0, 22, 1, 26, 3), (0, 22, 1, 29, 3), (0, 22, 1, 32, 4), (0, 22, 1, 36, 3), (0, 23, 1, 23, 4), (0, 23, 1, 27, 3),
   (0, 23, 1, 30, 3), (0, 23, 1, 33, 6), (0, 24, 1, 24, 4), (0, 24, 1, 28, 3), (0, 24, 1, 31, 4), (0, 24, 1, 35, 4),
   (0, 25, 2, 25, 3), (0, 25, 2, 28, 2), (0, 25, 2, 30, 2), (0, 25, 2, 32, 2), (0, 25, 2, 34, 3), (0, 25, 2, 37, 2),
   (0, 27, 2, 27, 3), (0, 27, 2, 30, 2), (0, 27, 2, 32, 2), (0, 27, 2, 34, 5), (0, 29, 2, 29, 4), (0, 29, 2, 33, 3),
   (0, 29, 2, 36, 3), (0, 31, 3, 31, 4), (0, 31, 3, 35, 4), (0, 34, 5, 34, 5)]

theorem o79_37 : Ok 37 8 l79_37 :=
  .cons k79_1 <| .cons k79_2 <| .cons k79_3 <| .cons k79_4 <| .cons k79_5 <| .cons k79_6 <| .cons k79_7 <|
  .cons k79_8 <| .cons k79_9 <| .cons k79_10 <| .cons k79_11 <| .cons k79_12 <| .cons k79_13 <| .cons k79_14 <|
  .cons k79_15 <| .cons k79_16 <| .cons k79_17 <| .cons k79_18 <| .cons k79_19 <| .cons k79_20 <| .cons k79_21 <|
  .cons k79_22 <| .cons k79_23 <| .cons k79_24 <| .cons k79_25 <| .cons k79_26 <| .cons k79_27 <| .cons k79_28 <|
  .cons k79_29 <| .cons k79_30 <| .cons k79_31 <| .cons k79_32 <| .cons k79_33 <| .cons k79_34 <| .nil

end VolumeGap.SmallRange
