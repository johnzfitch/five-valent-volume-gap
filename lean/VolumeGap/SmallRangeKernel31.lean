/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 31.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k31_1 : block 22 7 0 12 3 12 9 = true := by decide +kernel
theorem k31_2 : block 22 7 0 12 3 21 4 = true := by decide +kernel
theorem k31_3 : block 22 7 0 12 3 25 4 = true := by decide +kernel
theorem k31_4 : block 22 7 0 12 3 29 4 = true := by decide +kernel
theorem k31_5 : block 22 7 0 12 3 33 6 = true := by decide +kernel
theorem k31_6 : block 22 7 0 15 2 15 10 = true := by decide +kernel
theorem k31_7 : block 22 7 0 15 2 25 6 = true := by decide +kernel
theorem k31_8 : block 22 7 0 15 2 31 8 = true := by decide +kernel
theorem k31_9 : block 22 7 0 17 3 17 8 = true := by decide +kernel
theorem k31_10 : block 22 7 0 17 3 25 4 = true := by decide +kernel
theorem k31_11 : block 22 7 0 17 3 29 4 = true := by decide +kernel
theorem k31_12 : block 22 7 0 17 3 33 6 = true := by decide +kernel
theorem k31_13 : block 22 7 0 20 2 20 10 = true := by decide +kernel
theorem k31_14 : block 22 7 0 20 2 30 9 = true := by decide +kernel
theorem k31_15 : block 22 7 0 22 3 22 8 = true := by decide +kernel
theorem k31_16 : block 22 7 0 22 3 30 4 = true := by decide +kernel
theorem k31_17 : block 22 7 0 22 3 34 5 = true := by decide +kernel
theorem k31_18 : block 22 7 0 25 4 25 8 = true := by decide +kernel
theorem k31_19 : block 22 7 0 25 4 33 6 = true := by decide +kernel
theorem k31_20 : block 22 7 0 29 5 29 10 = true := by decide +kernel
theorem k31_21 : block 22 7 0 34 5 34 5 = true := by decide +kernel
theorem k31_22 : block 23 7 0 2 3 2 16 = true := by decide +kernel
theorem k31_23 : block 23 7 0 2 3 18 5 = true := by decide +kernel

/-- The blocks of `S = 22` in this part. -/
def l31_22 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 12, 3, 12, 9), (0, 12, 3, 21, 4), (0, 12, 3, 25, 4), (0, 12, 3, 29, 4), (0, 12, 3, 33, 6),
   (0, 15, 2, 15, 10), (0, 15, 2, 25, 6), (0, 15, 2, 31, 8), (0, 17, 3, 17, 8), (0, 17, 3, 25, 4),
   (0, 17, 3, 29, 4), (0, 17, 3, 33, 6), (0, 20, 2, 20, 10), (0, 20, 2, 30, 9), (0, 22, 3, 22, 8),
   (0, 22, 3, 30, 4), (0, 22, 3, 34, 5), (0, 25, 4, 25, 8), (0, 25, 4, 33, 6), (0, 29, 5, 29, 10),
   (0, 34, 5, 34, 5)]

theorem o31_22 : Ok 22 7 l31_22 :=
  .cons k31_1 <| .cons k31_2 <| .cons k31_3 <| .cons k31_4 <| .cons k31_5 <| .cons k31_6 <| .cons k31_7 <|
  .cons k31_8 <| .cons k31_9 <| .cons k31_10 <| .cons k31_11 <| .cons k31_12 <| .cons k31_13 <| .cons k31_14 <|
  .cons k31_15 <| .cons k31_16 <| .cons k31_17 <| .cons k31_18 <| .cons k31_19 <| .cons k31_20 <| .cons k31_21 <|
  .nil

/-- The blocks of `S = 23` in this part. -/
def l31_23 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 3, 2, 16), (0, 2, 3, 18, 5)]

theorem o31_23 : Ok 23 7 l31_23 :=
  .cons k31_22 <| .cons k31_23 <| .nil

end VolumeGap.SmallRange
