/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 83.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k83_1 : block 38 8 0 20 2 26 3 = true := by decide +kernel
theorem k83_2 : block 38 8 0 20 2 29 3 = true := by decide +kernel
theorem k83_3 : block 38 8 0 20 2 32 3 = true := by decide +kernel
theorem k83_4 : block 38 8 0 20 2 35 4 = true := by decide +kernel
theorem k83_5 : block 38 8 0 22 2 22 6 = true := by decide +kernel
theorem k83_6 : block 38 8 0 22 2 28 3 = true := by decide +kernel
theorem k83_7 : block 38 8 0 22 2 31 3 = true := by decide +kernel
theorem k83_8 : block 38 8 0 22 2 34 5 = true := by decide +kernel
theorem k83_9 : block 38 8 0 24 2 24 6 = true := by decide +kernel
theorem k83_10 : block 38 8 0 24 2 30 4 = true := by decide +kernel
theorem k83_11 : block 38 8 0 24 2 34 5 = true := by decide +kernel
theorem k83_12 : block 38 8 0 26 4 26 5 = true := by decide +kernel
theorem k83_13 : block 38 8 0 26 4 31 3 = true := by decide +kernel
theorem k83_14 : block 38 8 0 26 4 34 2 = true := by decide +kernel
theorem k83_15 : block 38 8 0 26 4 36 3 = true := by decide +kernel
theorem k83_16 : block 38 8 0 30 2 30 9 = true := by decide +kernel
theorem k83_17 : block 38 8 0 32 7 32 7 = true := by decide +kernel

/-- The blocks of `S = 38` in this part. -/
def l83_38 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 20, 2, 26, 3), (0, 20, 2, 29, 3), (0, 20, 2, 32, 3), (0, 20, 2, 35, 4), (0, 22, 2, 22, 6), (0, 22, 2, 28, 3),
   (0, 22, 2, 31, 3), (0, 22, 2, 34, 5), (0, 24, 2, 24, 6), (0, 24, 2, 30, 4), (0, 24, 2, 34, 5), (0, 26, 4, 26, 5),
   (0, 26, 4, 31, 3), (0, 26, 4, 34, 2), (0, 26, 4, 36, 3), (0, 30, 2, 30, 9), (0, 32, 7, 32, 7)]

theorem o83_38 : Ok 38 8 l83_38 :=
  .cons k83_1 <| .cons k83_2 <| .cons k83_3 <| .cons k83_4 <| .cons k83_5 <| .cons k83_6 <| .cons k83_7 <|
  .cons k83_8 <| .cons k83_9 <| .cons k83_10 <| .cons k83_11 <| .cons k83_12 <| .cons k83_13 <| .cons k83_14 <|
  .cons k83_15 <| .cons k83_16 <| .cons k83_17 <| .nil

end VolumeGap.SmallRange
