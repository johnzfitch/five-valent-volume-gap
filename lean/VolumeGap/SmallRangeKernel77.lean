/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 77.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k77_1 : block 37 8 0 5 3 19 2 = true := by decide +kernel
theorem k77_2 : block 37 8 0 5 3 21 2 = true := by decide +kernel
theorem k77_3 : block 37 8 0 5 3 23 2 = true := by decide +kernel
theorem k77_4 : block 37 8 0 5 3 25 1 = true := by decide +kernel
theorem k77_5 : block 37 8 0 5 3 26 3 = true := by decide +kernel
theorem k77_6 : block 37 8 0 5 3 29 2 = true := by decide +kernel
theorem k77_7 : block 37 8 0 5 3 31 2 = true := by decide +kernel
theorem k77_8 : block 37 8 0 5 3 33 2 = true := by decide +kernel
theorem k77_9 : block 37 8 0 5 3 35 4 = true := by decide +kernel
theorem k77_10 : block 37 8 0 8 2 8 12 = true := by decide +kernel
theorem k77_11 : block 37 8 0 8 2 20 3 = true := by decide +kernel
theorem k77_12 : block 37 8 0 8 2 23 2 = true := by decide +kernel
theorem k77_13 : block 37 8 0 8 2 25 4 = true := by decide +kernel
theorem k77_14 : block 37 8 0 8 2 29 4 = true := by decide +kernel
theorem k77_15 : block 37 8 0 8 2 33 6 = true := by decide +kernel
theorem k77_16 : block 37 8 0 10 2 10 8 = true := by decide +kernel
theorem k77_17 : block 37 8 0 10 2 18 3 = true := by decide +kernel
theorem k77_18 : block 37 8 0 10 2 21 4 = true := by decide +kernel
theorem k77_19 : block 37 8 0 10 2 25 3 = true := by decide +kernel
theorem k77_20 : block 37 8 0 10 2 28 3 = true := by decide +kernel
theorem k77_21 : block 37 8 0 10 2 31 3 = true := by decide +kernel
theorem k77_22 : block 37 8 0 10 2 34 5 = true := by decide +kernel
theorem k77_23 : block 37 8 0 12 2 12 9 = true := by decide +kernel
theorem k77_24 : block 37 8 0 12 2 21 4 = true := by decide +kernel
theorem k77_25 : block 37 8 0 12 2 25 3 = true := by decide +kernel
theorem k77_26 : block 37 8 0 12 2 28 2 = true := by decide +kernel
theorem k77_27 : block 37 8 0 12 2 30 2 = true := by decide +kernel
theorem k77_28 : block 37 8 0 12 2 32 3 = true := by decide +kernel
theorem k77_29 : block 37 8 0 12 2 35 4 = true := by decide +kernel

/-- The blocks of `S = 37` in this part. -/
def l77_37 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 5, 3, 19, 2), (0, 5, 3, 21, 2), (0, 5, 3, 23, 2), (0, 5, 3, 25, 1), (0, 5, 3, 26, 3), (0, 5, 3, 29, 2),
   (0, 5, 3, 31, 2), (0, 5, 3, 33, 2), (0, 5, 3, 35, 4), (0, 8, 2, 8, 12), (0, 8, 2, 20, 3), (0, 8, 2, 23, 2),
   (0, 8, 2, 25, 4), (0, 8, 2, 29, 4), (0, 8, 2, 33, 6), (0, 10, 2, 10, 8), (0, 10, 2, 18, 3), (0, 10, 2, 21, 4),
   (0, 10, 2, 25, 3), (0, 10, 2, 28, 3), (0, 10, 2, 31, 3), (0, 10, 2, 34, 5), (0, 12, 2, 12, 9), (0, 12, 2, 21, 4),
   (0, 12, 2, 25, 3), (0, 12, 2, 28, 2), (0, 12, 2, 30, 2), (0, 12, 2, 32, 3), (0, 12, 2, 35, 4)]

theorem o77_37 : Ok 37 8 l77_37 :=
  .cons k77_1 <| .cons k77_2 <| .cons k77_3 <| .cons k77_4 <| .cons k77_5 <| .cons k77_6 <| .cons k77_7 <|
  .cons k77_8 <| .cons k77_9 <| .cons k77_10 <| .cons k77_11 <| .cons k77_12 <| .cons k77_13 <| .cons k77_14 <|
  .cons k77_15 <| .cons k77_16 <| .cons k77_17 <| .cons k77_18 <| .cons k77_19 <| .cons k77_20 <| .cons k77_21 <|
  .cons k77_22 <| .cons k77_23 <| .cons k77_24 <| .cons k77_25 <| .cons k77_26 <| .cons k77_27 <| .cons k77_28 <|
  .cons k77_29 <| .nil

end VolumeGap.SmallRange
