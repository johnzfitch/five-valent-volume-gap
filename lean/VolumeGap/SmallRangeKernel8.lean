/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 8.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k8_1 : block 11 5 1 9 5 17 6 = true := by decide +kernel
theorem k8_2 : block 11 5 1 9 5 23 16 = true := by decide +kernel
theorem k8_3 : block 11 5 1 14 4 14 8 = true := by decide +kernel
theorem k8_4 : block 11 5 1 14 4 22 17 = true := by decide +kernel
theorem k8_5 : block 11 5 1 18 5 18 7 = true := by decide +kernel
theorem k8_6 : block 11 5 1 18 5 25 14 = true := by decide +kernel
theorem k8_7 : block 11 5 1 23 5 23 16 = true := by decide +kernel
theorem k8_8 : block 11 5 1 28 11 28 11 = true := by decide +kernel
theorem k8_9 : block 12 5 0 2 5 2 23 = true := by decide +kernel
theorem k8_10 : block 12 5 0 2 5 25 14 = true := by decide +kernel
theorem k8_11 : block 12 5 0 7 5 7 15 = true := by decide +kernel
theorem k8_12 : block 12 5 0 7 5 22 7 = true := by decide +kernel
theorem k8_13 : block 12 5 0 7 5 29 10 = true := by decide +kernel
theorem k8_14 : block 12 5 0 12 5 12 12 = true := by decide +kernel
theorem k8_15 : block 12 5 0 12 5 24 6 = true := by decide +kernel
theorem k8_16 : block 12 5 0 12 5 30 9 = true := by decide +kernel

/-- The blocks of `S = 11` in this part. -/
def l8_11 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 9, 5, 17, 6), (1, 9, 5, 23, 16), (1, 14, 4, 14, 8), (1, 14, 4, 22, 17), (1, 18, 5, 18, 7),
   (1, 18, 5, 25, 14), (1, 23, 5, 23, 16), (1, 28, 11, 28, 11)]

theorem o8_11 : Ok 11 5 l8_11 :=
  .cons k8_1 <| .cons k8_2 <| .cons k8_3 <| .cons k8_4 <| .cons k8_5 <| .cons k8_6 <| .cons k8_7 <| .cons k8_8 <| .nil

/-- The blocks of `S = 12` in this part. -/
def l8_12 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 5, 2, 23), (0, 2, 5, 25, 14), (0, 7, 5, 7, 15), (0, 7, 5, 22, 7), (0, 7, 5, 29, 10), (0, 12, 5, 12, 12),
   (0, 12, 5, 24, 6), (0, 12, 5, 30, 9)]

theorem o8_12 : Ok 12 5 l8_12 :=
  .cons k8_9 <| .cons k8_10 <| .cons k8_11 <| .cons k8_12 <| .cons k8_13 <| .cons k8_14 <| .cons k8_15 <|
  .cons k8_16 <| .nil

end VolumeGap.SmallRange
