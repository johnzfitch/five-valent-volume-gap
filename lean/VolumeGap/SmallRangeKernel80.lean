/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 80.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k80_1 : block 37 8 1 2 10 2 37 = true := by decide +kernel
theorem k80_2 : block 37 8 1 12 5 12 17 = true := by decide +kernel
theorem k80_3 : block 37 8 1 12 5 29 3 = true := by decide +kernel
theorem k80_4 : block 37 8 1 12 5 32 7 = true := by decide +kernel
theorem k80_5 : block 37 8 1 17 3 17 8 = true := by decide +kernel
theorem k80_6 : block 37 8 1 17 3 25 3 = true := by decide +kernel
theorem k80_7 : block 37 8 1 17 3 28 3 = true := by decide +kernel
theorem k80_8 : block 37 8 1 17 3 31 8 = true := by decide +kernel
theorem k80_9 : block 37 8 1 20 2 20 5 = true := by decide +kernel
theorem k80_10 : block 37 8 1 20 2 25 4 = true := by decide +kernel
theorem k80_11 : block 37 8 1 20 2 29 10 = true := by decide +kernel
theorem k80_12 : block 37 8 1 22 2 22 4 = true := by decide +kernel
theorem k80_13 : block 37 8 1 22 2 26 3 = true := by decide +kernel
theorem k80_14 : block 37 8 1 22 2 29 10 = true := by decide +kernel
theorem k80_15 : block 37 8 1 24 3 24 3 = true := by decide +kernel
theorem k80_16 : block 37 8 1 24 3 27 2 = true := by decide +kernel
theorem k80_17 : block 37 8 1 24 3 29 3 = true := by decide +kernel
theorem k80_18 : block 37 8 1 24 3 32 7 = true := by decide +kernel
theorem k80_19 : block 37 8 1 27 3 27 4 = true := by decide +kernel
theorem k80_20 : block 37 8 1 27 3 31 8 = true := by decide +kernel
theorem k80_21 : block 37 8 1 30 3 30 9 = true := by decide +kernel
theorem k80_22 : block 37 8 1 33 6 33 6 = true := by decide +kernel

/-- The blocks of `S = 37` in this part. -/
def l80_37 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 2, 10, 2, 37), (1, 12, 5, 12, 17), (1, 12, 5, 29, 3), (1, 12, 5, 32, 7), (1, 17, 3, 17, 8),
   (1, 17, 3, 25, 3), (1, 17, 3, 28, 3), (1, 17, 3, 31, 8), (1, 20, 2, 20, 5), (1, 20, 2, 25, 4),
   (1, 20, 2, 29, 10), (1, 22, 2, 22, 4), (1, 22, 2, 26, 3), (1, 22, 2, 29, 10), (1, 24, 3, 24, 3),
   (1, 24, 3, 27, 2), (1, 24, 3, 29, 3), (1, 24, 3, 32, 7), (1, 27, 3, 27, 4), (1, 27, 3, 31, 8), (1, 30, 3, 30, 9),
   (1, 33, 6, 33, 6)]

theorem o80_37 : Ok 37 8 l80_37 :=
  .cons k80_1 <| .cons k80_2 <| .cons k80_3 <| .cons k80_4 <| .cons k80_5 <| .cons k80_6 <| .cons k80_7 <|
  .cons k80_8 <| .cons k80_9 <| .cons k80_10 <| .cons k80_11 <| .cons k80_12 <| .cons k80_13 <| .cons k80_14 <|
  .cons k80_15 <| .cons k80_16 <| .cons k80_17 <| .cons k80_18 <| .cons k80_19 <| .cons k80_20 <| .cons k80_21 <|
  .cons k80_22 <| .nil

end VolumeGap.SmallRange
