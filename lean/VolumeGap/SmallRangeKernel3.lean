/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 3.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k3_1 : block 8 4 0 2 7 2 24 = true := by decide +kernel
theorem k3_2 : block 8 4 0 2 7 26 13 = true := by decide +kernel
theorem k3_3 : block 8 4 0 9 6 9 17 = true := by decide +kernel
theorem k3_4 : block 8 4 0 9 6 26 13 = true := by decide +kernel
theorem k3_5 : block 8 4 0 15 8 15 14 = true := by decide +kernel
theorem k3_6 : block 8 4 0 15 8 29 10 = true := by decide +kernel
theorem k3_7 : block 8 4 0 23 16 23 16 = true := by decide +kernel
theorem k3_8 : block 9 5 0 2 4 2 20 = true := by decide +kernel
theorem k3_9 : block 9 5 0 2 4 22 11 = true := by decide +kernel
theorem k3_10 : block 9 5 0 2 4 33 6 = true := by decide +kernel
theorem k3_11 : block 9 5 0 6 3 6 14 = true := by decide +kernel
theorem k3_12 : block 9 5 0 6 3 20 8 = true := by decide +kernel
theorem k3_13 : block 9 5 0 6 3 28 11 = true := by decide +kernel
theorem k3_14 : block 9 5 0 9 4 9 8 = true := by decide +kernel

/-- The blocks of `S = 8` in this part. -/
def l3_8 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 7, 2, 24), (0, 2, 7, 26, 13), (0, 9, 6, 9, 17), (0, 9, 6, 26, 13), (0, 15, 8, 15, 14), (0, 15, 8, 29, 10),
   (0, 23, 16, 23, 16)]

theorem o3_8 : Ok 8 4 l3_8 :=
  .cons k3_1 <| .cons k3_2 <| .cons k3_3 <| .cons k3_4 <| .cons k3_5 <| .cons k3_6 <| .cons k3_7 <| .nil

/-- The blocks of `S = 9` in this part. -/
def l3_9 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 20), (0, 2, 4, 22, 11), (0, 2, 4, 33, 6), (0, 6, 3, 6, 14), (0, 6, 3, 20, 8), (0, 6, 3, 28, 11),
   (0, 9, 4, 9, 8)]

theorem o3_9 : Ok 9 5 l3_9 :=
  .cons k3_8 <| .cons k3_9 <| .cons k3_10 <| .cons k3_11 <| .cons k3_12 <| .cons k3_13 <| .cons k3_14 <| .nil

end VolumeGap.SmallRange
