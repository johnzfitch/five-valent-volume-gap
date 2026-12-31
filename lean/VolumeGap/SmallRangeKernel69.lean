/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 69.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k69_1 : block 34 8 0 16 2 24 3 = true := by decide +kernel
theorem k69_2 : block 34 8 0 16 2 27 3 = true := by decide +kernel
theorem k69_3 : block 34 8 0 16 2 30 3 = true := by decide +kernel
theorem k69_4 : block 34 8 0 16 2 33 5 = true := by decide +kernel
theorem k69_5 : block 34 8 0 16 2 38 1 = true := by decide +kernel
theorem k69_6 : block 34 8 0 18 2 18 7 = true := by decide +kernel
theorem k69_7 : block 34 8 0 18 2 25 4 = true := by decide +kernel
theorem k69_8 : block 34 8 0 18 2 29 3 = true := by decide +kernel
theorem k69_9 : block 34 8 0 18 2 32 4 = true := by decide +kernel
theorem k69_10 : block 34 8 0 18 2 36 3 = true := by decide +kernel
theorem k69_11 : block 34 8 0 20 2 20 7 = true := by decide +kernel
theorem k69_12 : block 34 8 0 20 2 27 4 = true := by decide +kernel
theorem k69_13 : block 34 8 0 20 2 31 4 = true := by decide +kernel
theorem k69_14 : block 34 8 0 20 2 35 4 = true := by decide +kernel
theorem k69_15 : block 34 8 0 22 2 22 7 = true := by decide +kernel
theorem k69_16 : block 34 8 0 22 2 29 4 = true := by decide +kernel
theorem k69_17 : block 34 8 0 22 2 33 6 = true := by decide +kernel
theorem k69_18 : block 34 8 0 24 2 24 7 = true := by decide +kernel
theorem k69_19 : block 34 8 0 24 2 31 5 = true := by decide +kernel
theorem k69_20 : block 34 8 0 24 2 36 3 = true := by decide +kernel
theorem k69_21 : block 34 8 0 26 2 26 7 = true := by decide +kernel
theorem k69_22 : block 34 8 0 26 2 33 6 = true := by decide +kernel
theorem k69_23 : block 34 8 0 28 3 28 6 = true := by decide +kernel
theorem k69_24 : block 34 8 0 28 3 34 5 = true := by decide +kernel
theorem k69_25 : block 34 8 0 31 5 31 8 = true := by decide +kernel
theorem k69_26 : block 34 8 0 36 3 36 3 = true := by decide +kernel
theorem k69_27 : block 35 8 0 2 4 2 14 = true := by decide +kernel
theorem k69_28 : block 35 8 0 2 4 16 3 = true := by decide +kernel

/-- The blocks of `S = 34` in this part. -/
def l69_34 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 16, 2, 24, 3), (0, 16, 2, 27, 3), (0, 16, 2, 30, 3), (0, 16, 2, 33, 5), (0, 16, 2, 38, 1), (0, 18, 2, 18, 7),
   (0, 18, 2, 25, 4), (0, 18, 2, 29, 3), (0, 18, 2, 32, 4), (0, 18, 2, 36, 3), (0, 20, 2, 20, 7), (0, 20, 2, 27, 4),
   (0, 20, 2, 31, 4), (0, 20, 2, 35, 4), (0, 22, 2, 22, 7), (0, 22, 2, 29, 4), (0, 22, 2, 33, 6), (0, 24, 2, 24, 7),
   (0, 24, 2, 31, 5), (0, 24, 2, 36, 3), (0, 26, 2, 26, 7), (0, 26, 2, 33, 6), (0, 28, 3, 28, 6), (0, 28, 3, 34, 5),
   (0, 31, 5, 31, 8), (0, 36, 3, 36, 3)]

theorem o69_34 : Ok 34 8 l69_34 :=
  .cons k69_1 <| .cons k69_2 <| .cons k69_3 <| .cons k69_4 <| .cons k69_5 <| .cons k69_6 <| .cons k69_7 <|
  .cons k69_8 <| .cons k69_9 <| .cons k69_10 <| .cons k69_11 <| .cons k69_12 <| .cons k69_13 <| .cons k69_14 <|
  .cons k69_15 <| .cons k69_16 <| .cons k69_17 <| .cons k69_18 <| .cons k69_19 <| .cons k69_20 <| .cons k69_21 <|
  .cons k69_22 <| .cons k69_23 <| .cons k69_24 <| .cons k69_25 <| .cons k69_26 <| .nil

/-- The blocks of `S = 35` in this part. -/
def l69_35 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 14), (0, 2, 4, 16, 3)]

theorem o69_35 : Ok 35 8 l69_35 :=
  .cons k69_27 <| .cons k69_28 <| .nil

end VolumeGap.SmallRange
