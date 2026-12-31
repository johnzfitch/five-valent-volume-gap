/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 59.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k59_1 : block 31 8 0 21 1 29 4 = true := by decide +kernel
theorem k59_2 : block 31 8 0 21 1 33 6 = true := by decide +kernel
theorem k59_3 : block 31 8 0 22 1 22 4 = true := by decide +kernel
theorem k59_4 : block 31 8 0 22 1 26 3 = true := by decide +kernel
theorem k59_5 : block 31 8 0 22 1 29 3 = true := by decide +kernel
theorem k59_6 : block 31 8 0 22 1 32 7 = true := by decide +kernel
theorem k59_7 : block 31 8 0 23 2 23 3 = true := by decide +kernel
theorem k59_8 : block 31 8 0 23 2 26 2 = true := by decide +kernel
theorem k59_9 : block 31 8 0 23 2 28 2 = true := by decide +kernel
theorem k59_10 : block 31 8 0 23 2 30 2 = true := by decide +kernel
theorem k59_11 : block 31 8 0 23 2 32 2 = true := by decide +kernel
theorem k59_12 : block 31 8 0 23 2 34 5 = true := by decide +kernel
theorem k59_13 : block 31 8 0 25 2 25 3 = true := by decide +kernel
theorem k59_14 : block 31 8 0 25 2 28 2 = true := by decide +kernel
theorem k59_15 : block 31 8 0 25 2 30 2 = true := by decide +kernel
theorem k59_16 : block 31 8 0 25 2 32 3 = true := by decide +kernel
theorem k59_17 : block 31 8 0 25 2 35 4 = true := by decide +kernel
theorem k59_18 : block 31 8 0 27 2 27 4 = true := by decide +kernel
theorem k59_19 : block 31 8 0 27 2 31 3 = true := by decide +kernel
theorem k59_20 : block 31 8 0 27 2 34 5 = true := by decide +kernel
theorem k59_21 : block 31 8 0 29 2 29 4 = true := by decide +kernel
theorem k59_22 : block 31 8 0 29 2 33 6 = true := by decide +kernel
theorem k59_23 : block 31 8 0 31 2 31 8 = true := by decide +kernel
theorem k59_24 : block 31 8 0 33 6 33 6 = true := by decide +kernel
theorem k59_25 : block 31 8 1 2 7 2 37 = true := by decide +kernel
theorem k59_26 : block 31 8 1 9 6 9 16 = true := by decide +kernel

/-- The blocks of `S = 31` in this part. -/
def l59_31 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 21, 1, 29, 4), (0, 21, 1, 33, 6), (0, 22, 1, 22, 4), (0, 22, 1, 26, 3), (0, 22, 1, 29, 3), (0, 22, 1, 32, 7),
   (0, 23, 2, 23, 3), (0, 23, 2, 26, 2), (0, 23, 2, 28, 2), (0, 23, 2, 30, 2), (0, 23, 2, 32, 2), (0, 23, 2, 34, 5),
   (0, 25, 2, 25, 3), (0, 25, 2, 28, 2), (0, 25, 2, 30, 2), (0, 25, 2, 32, 3), (0, 25, 2, 35, 4), (0, 27, 2, 27, 4),
   (0, 27, 2, 31, 3), (0, 27, 2, 34, 5), (0, 29, 2, 29, 4), (0, 29, 2, 33, 6), (0, 31, 2, 31, 8), (0, 33, 6, 33, 6),
   (1, 2, 7, 2, 37), (1, 9, 6, 9, 16)]

theorem o59_31 : Ok 31 8 l59_31 :=
  .cons k59_1 <| .cons k59_2 <| .cons k59_3 <| .cons k59_4 <| .cons k59_5 <| .cons k59_6 <| .cons k59_7 <|
  .cons k59_8 <| .cons k59_9 <| .cons k59_10 <| .cons k59_11 <| .cons k59_12 <| .cons k59_13 <| .cons k59_14 <|
  .cons k59_15 <| .cons k59_16 <| .cons k59_17 <| .cons k59_18 <| .cons k59_19 <| .cons k59_20 <| .cons k59_21 <|
  .cons k59_22 <| .cons k59_23 <| .cons k59_24 <| .cons k59_25 <| .cons k59_26 <| .nil

end VolumeGap.SmallRange
