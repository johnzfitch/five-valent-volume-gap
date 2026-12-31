/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 30.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k30_1 : block 21 7 1 19 3 23 4 = true := by decide +kernel
theorem k30_2 : block 21 7 1 19 3 27 12 = true := by decide +kernel
theorem k30_3 : block 21 7 1 22 2 22 7 = true := by decide +kernel
theorem k30_4 : block 21 7 1 22 2 29 10 = true := by decide +kernel
theorem k30_5 : block 21 7 1 24 4 24 5 = true := by decide +kernel
theorem k30_6 : block 21 7 1 24 4 29 10 = true := by decide +kernel
theorem k30_7 : block 21 7 1 28 6 28 11 = true := by decide +kernel
theorem k30_8 : block 21 7 1 34 5 34 5 = true := by decide +kernel
theorem k30_9 : block 22 7 0 2 4 2 14 = true := by decide +kernel
theorem k30_10 : block 22 7 0 2 4 16 4 = true := by decide +kernel
theorem k30_11 : block 22 7 0 2 4 20 4 = true := by decide +kernel
theorem k30_12 : block 22 7 0 2 4 24 3 = true := by decide +kernel
theorem k30_13 : block 22 7 0 2 4 27 3 = true := by decide +kernel
theorem k30_14 : block 22 7 0 2 4 30 4 = true := by decide +kernel
theorem k30_15 : block 22 7 0 2 4 34 5 = true := by decide +kernel
theorem k30_16 : block 22 7 0 6 3 6 10 = true := by decide +kernel
theorem k30_17 : block 22 7 0 6 3 16 4 = true := by decide +kernel
theorem k30_18 : block 22 7 0 6 3 20 3 = true := by decide +kernel
theorem k30_19 : block 22 7 0 6 3 23 3 = true := by decide +kernel
theorem k30_20 : block 22 7 0 6 3 26 2 = true := by decide +kernel
theorem k30_21 : block 22 7 0 6 3 28 3 = true := by decide +kernel
theorem k30_22 : block 22 7 0 6 3 31 8 = true := by decide +kernel
theorem k30_23 : block 22 7 0 9 3 9 8 = true := by decide +kernel
theorem k30_24 : block 22 7 0 9 3 17 3 = true := by decide +kernel
theorem k30_25 : block 22 7 0 9 3 20 5 = true := by decide +kernel
theorem k30_26 : block 22 7 0 9 3 25 4 = true := by decide +kernel
theorem k30_27 : block 22 7 0 9 3 29 4 = true := by decide +kernel
theorem k30_28 : block 22 7 0 9 3 33 6 = true := by decide +kernel

/-- The blocks of `S = 21` in this part. -/
def l30_21 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 19, 3, 23, 4), (1, 19, 3, 27, 12), (1, 22, 2, 22, 7), (1, 22, 2, 29, 10), (1, 24, 4, 24, 5),
   (1, 24, 4, 29, 10), (1, 28, 6, 28, 11), (1, 34, 5, 34, 5)]

theorem o30_21 : Ok 21 7 l30_21 :=
  .cons k30_1 <| .cons k30_2 <| .cons k30_3 <| .cons k30_4 <| .cons k30_5 <| .cons k30_6 <| .cons k30_7 <|
  .cons k30_8 <| .nil

/-- The blocks of `S = 22` in this part. -/
def l30_22 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 14), (0, 2, 4, 16, 4), (0, 2, 4, 20, 4), (0, 2, 4, 24, 3), (0, 2, 4, 27, 3), (0, 2, 4, 30, 4),
   (0, 2, 4, 34, 5), (0, 6, 3, 6, 10), (0, 6, 3, 16, 4), (0, 6, 3, 20, 3), (0, 6, 3, 23, 3), (0, 6, 3, 26, 2),
   (0, 6, 3, 28, 3), (0, 6, 3, 31, 8), (0, 9, 3, 9, 8), (0, 9, 3, 17, 3), (0, 9, 3, 20, 5), (0, 9, 3, 25, 4),
   (0, 9, 3, 29, 4), (0, 9, 3, 33, 6)]

theorem o30_22 : Ok 22 7 l30_22 :=
  .cons k30_9 <| .cons k30_10 <| .cons k30_11 <| .cons k30_12 <| .cons k30_13 <| .cons k30_14 <| .cons k30_15 <|
  .cons k30_16 <| .cons k30_17 <| .cons k30_18 <| .cons k30_19 <| .cons k30_20 <| .cons k30_21 <| .cons k30_22 <|
  .cons k30_23 <| .cons k30_24 <| .cons k30_25 <| .cons k30_26 <| .cons k30_27 <| .cons k30_28 <| .nil

end VolumeGap.SmallRange
