/-
"Which Angular Modes Reach the Far End?" (`uniform_gap/growth/strip/modes.tex`), Section "What the sign selects": raising two spins by one half can
increase the first positive level of `8T` and decrease the second. The example has `J = 3/2` and the outer spins `(1, 1), (1/2, 1)` and
`(3/2, 3/2), (1/2, 1)`; all spins are doubled below.
-/
import HalfStrip.Defs
import AngularModes.ExampleLevels

namespace AngularModes

open VolumeGap HalfStrip SquareRootGrowth

/-! ### FROZEN statements -/

/-- The first multiset has exactly two positive levels, whose squares are the roots of `X² - 720 X + 37120`. -/
theorem levels_shift_one : (∀ x, levelCount (gridMatrix 2 2 3 2 2 1 2) x ≤ 2) ∧ (∃ x, levelCount (gridMatrix 2 2 3 2 2 1 2) x = 2) ∧
    (∀ i < 2, (level (gridMatrix 2 2 3 2 2 1 2) i ^ 2) ^ 2 - 720 * level (gridMatrix 2 2 3 2 2 1 2) i ^ 2 + 37120 = 0) ∧
    level (gridMatrix 2 2 3 2 2 1 2) 0 ^ 2 ∈ Set.Ioo (0 : ℝ) 64 ∧ level (gridMatrix 2 2 3 2 2 1 2) 1 ^ 2 ∈ Set.Ioo (625 : ℝ) 676 := by
  obtain ⟨r, h0, hm, h, hp, h1, h2⟩ := Levels.data_one
  have hl := Count.level_sq gridMatrix_isHermitian h0 hm h
  refine ⟨Count.levelCount_le gridMatrix_isHermitian h0 h, Count.exists_levelCount gridMatrix_isHermitian h0 h, fun i hi => ?_, ?_, ?_⟩
  · rw [hl ⟨i, hi⟩]; exact hp _
  · rw [show level (gridMatrix 2 2 3 2 2 1 2) 0 ^ 2 = r 0 from hl 0]; exact h1
  · rw [show level (gridMatrix 2 2 3 2 2 1 2) 1 ^ 2 = r 1 from hl 1]; exact h2

/-- The second multiset has exactly three positive levels, whose squares are the roots of `X³ - 1784 X² + 416016 X - 26127360`. -/
theorem levels_shift_three : (∀ x, levelCount (gridMatrix 2 2 3 3 3 1 2) x ≤ 3) ∧ (∃ x, levelCount (gridMatrix 2 2 3 3 3 1 2) x = 3) ∧
    (∀ i < 3, (level (gridMatrix 2 2 3 3 3 1 2) i ^ 2) ^ 3 - 1784 * (level (gridMatrix 2 2 3 3 3 1 2) i ^ 2) ^ 2 +
      416016 * level (gridMatrix 2 2 3 3 3 1 2) i ^ 2 - 26127360 = 0) ∧
    level (gridMatrix 2 2 3 3 3 1 2) 0 ^ 2 ∈ Set.Ioo (121 : ℝ) 131 ∧ level (gridMatrix 2 2 3 3 3 1 2) 1 ^ 2 ∈ Set.Ioo (131 : ℝ) 144 ∧
      level (gridMatrix 2 2 3 3 3 1 2) 2 ^ 2 ∈ Set.Ioo (144 : ℝ) 1600 := by
  obtain ⟨r, h0, hm, h, hp, h1, h2, h3⟩ := Levels.data_three
  have hl := Count.level_sq gridMatrix_isHermitian h0 hm h
  refine ⟨Count.levelCount_le gridMatrix_isHermitian h0 h, Count.exists_levelCount gridMatrix_isHermitian h0 h, fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [hl ⟨i, hi⟩]; exact hp _
  · rw [show level (gridMatrix 2 2 3 3 3 1 2) 0 ^ 2 = r 0 from hl 0]; exact h1
  · rw [show level (gridMatrix 2 2 3 3 3 1 2) 1 ^ 2 = r 1 from hl 1]; exact h2
  · rw [show level (gridMatrix 2 2 3 3 3 1 2) 2 ^ 2 = r 2 from hl 2]; exact h3

/-- Raising the two spins increases `q₁` and decreases `q₂`. -/
theorem opposite_orders : level (gridMatrix 2 2 3 2 2 1 2) 0 < level (gridMatrix 2 2 3 3 3 1 2) 0 ∧
    level (gridMatrix 2 2 3 3 3 1 2) 1 < level (gridMatrix 2 2 3 2 2 1 2) 1 := by
  obtain ⟨-, -, -, a0, a1⟩ := levels_shift_one
  obtain ⟨-, -, -, b0, b1, -⟩ := levels_shift_three
  obtain ⟨r, h0, hm, h, -⟩ := Levels.data_one
  obtain ⟨r', h0', hm', h', -⟩ := Levels.data_three
  have p1 : 0 ≤ level (gridMatrix 2 2 3 2 2 1 2) 1 :=
    (Count.level_eq gridMatrix_isHermitian h0 hm h 1).symm ▸ Real.sqrt_nonneg _
  have p0 : 0 ≤ level (gridMatrix 2 2 3 3 3 1 2) 0 :=
    (Count.level_eq gridMatrix_isHermitian h0' hm' h' 0).symm ▸ Real.sqrt_nonneg _
  exact ⟨lt_of_pow_lt_pow_left₀ 2 p0 (by linarith [a0.2, b0.1]), lt_of_pow_lt_pow_left₀ 2 p1 (by linarith [a1.1, b1.2])⟩

end AngularModes
