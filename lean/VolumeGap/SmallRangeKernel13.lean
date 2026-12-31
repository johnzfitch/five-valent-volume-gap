/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 13.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k13_1 : block 15 6 0 2 5 23 4 = true := by decide +kernel
theorem k13_2 : block 15 6 0 2 5 27 4 = true := by decide +kernel
theorem k13_3 : block 15 6 0 2 5 31 8 = true := by decide +kernel
theorem k13_4 : block 15 6 0 7 3 7 10 = true := by decide +kernel
theorem k13_5 : block 15 6 0 7 3 17 4 = true := by decide +kernel
theorem k13_6 : block 15 6 0 7 3 21 4 = true := by decide +kernel
theorem k13_7 : block 15 6 0 7 3 25 4 = true := by decide +kernel
theorem k13_8 : block 15 6 0 7 3 29 5 = true := by decide +kernel
theorem k13_9 : block 15 6 0 7 3 34 5 = true := by decide +kernel
theorem k13_10 : block 15 6 0 10 3 10 7 = true := by decide +kernel
theorem k13_11 : block 15 6 0 10 3 17 3 = true := by decide +kernel
theorem k13_12 : block 15 6 0 10 3 20 3 = true := by decide +kernel
theorem k13_13 : block 15 6 0 10 3 23 3 = true := by decide +kernel
theorem k13_14 : block 15 6 0 10 3 26 3 = true := by decide +kernel
theorem k13_15 : block 15 6 0 10 3 29 3 = true := by decide +kernel
theorem k13_16 : block 15 6 0 10 3 32 7 = true := by decide +kernel
theorem k13_17 : block 15 6 0 13 2 13 6 = true := by decide +kernel
theorem k13_18 : block 15 6 0 13 2 19 4 = true := by decide +kernel
theorem k13_19 : block 15 6 0 13 2 23 4 = true := by decide +kernel
theorem k13_20 : block 15 6 0 13 2 27 4 = true := by decide +kernel

/-- The blocks of `S = 15` in this part. -/
def l13_15 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 5, 23, 4), (0, 2, 5, 27, 4), (0, 2, 5, 31, 8), (0, 7, 3, 7, 10), (0, 7, 3, 17, 4), (0, 7, 3, 21, 4),
   (0, 7, 3, 25, 4), (0, 7, 3, 29, 5), (0, 7, 3, 34, 5), (0, 10, 3, 10, 7), (0, 10, 3, 17, 3), (0, 10, 3, 20, 3),
   (0, 10, 3, 23, 3), (0, 10, 3, 26, 3), (0, 10, 3, 29, 3), (0, 10, 3, 32, 7), (0, 13, 2, 13, 6), (0, 13, 2, 19, 4),
   (0, 13, 2, 23, 4), (0, 13, 2, 27, 4)]

theorem o13_15 : Ok 15 6 l13_15 :=
  .cons k13_1 <| .cons k13_2 <| .cons k13_3 <| .cons k13_4 <| .cons k13_5 <| .cons k13_6 <| .cons k13_7 <|
  .cons k13_8 <| .cons k13_9 <| .cons k13_10 <| .cons k13_11 <| .cons k13_12 <| .cons k13_13 <| .cons k13_14 <|
  .cons k13_15 <| .cons k13_16 <| .cons k13_17 <| .cons k13_18 <| .cons k13_19 <| .cons k13_20 <| .nil

end VolumeGap.SmallRange
