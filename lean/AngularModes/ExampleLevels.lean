/-
The squares of the levels of the two matrices of the example: the roots of the two polynomials, enclosed by sign changes.
-/
import AngularModes.ExampleCount
import AngularModes.ExampleMatrix

namespace AngularModes.Levels

open VolumeGap Polynomial

theorem root_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (h : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Ioo' hab hf.continuousOn ⟨h2, h1⟩
  · exact intermediate_value_Ioo hab hf.continuousOn ⟨h1, h2⟩

theorem data_one : ∃ r : Fin 2 → ℝ, (∀ i, 0 < r i) ∧ StrictMono r ∧
    (gridMatrix 2 2 3 2 2 1 2).charpoly = X ^ 1 * ∏ i, (X ^ 2 - C (r i)) ∧ (∀ i, r i ^ 2 - 720 * r i + 37120 = 0) ∧
    r 0 ∈ Set.Ioo (0 : ℝ) 64 ∧ r 1 ∈ Set.Ioo (625 : ℝ) 676 := by
  have hc : Continuous fun x : ℝ => x ^ 2 - 720 * x + 37120 := by fun_prop
  obtain ⟨a, ha, ha0⟩ := root_between hc (a := 0) (b := 64) (by norm_num) (by norm_num)
  obtain ⟨b, hb, hb0⟩ := root_between hc (a := 625) (b := 676) (by norm_num) (by norm_num)
  have hab : a < b := by linarith [ha.2, hb.1]
  have h1 : a + b = 720 := by
    have : (a - b) * (a + b - 720) = 0 := by linear_combination ha0 - hb0
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have h2 : a * b = 37120 := by linear_combination -ha0 + a * h1
  refine ⟨![a, b], ?_, ?_, ?_, ?_, ha, hb⟩
  · intro i; fin_cases i <;> simp <;> linarith [ha.1, hb.1]
  · rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simpa using hab
  · rw [Mat.charpoly_one, ← h1, ← h2]
    simp [Fin.prod_univ_succ]
    ring
  · intro i; fin_cases i <;> simpa

theorem data_three : ∃ r : Fin 3 → ℝ, (∀ i, 0 < r i) ∧ StrictMono r ∧
    (gridMatrix 2 2 3 3 3 1 2).charpoly = X ^ 0 * ∏ i, (X ^ 2 - C (r i)) ∧
    (∀ i, r i ^ 3 - 1784 * r i ^ 2 + 416016 * r i - 26127360 = 0) ∧
    r 0 ∈ Set.Ioo (121 : ℝ) 131 ∧ r 1 ∈ Set.Ioo (131 : ℝ) 144 ∧ r 2 ∈ Set.Ioo (144 : ℝ) 1600 := by
  have hf : Continuous fun x : ℝ => x ^ 3 - 1784 * x ^ 2 + 416016 * x - 26127360 := by fun_prop
  obtain ⟨a, ha, ha0⟩ := root_between hf (a := 121) (b := 131) (by norm_num) (by norm_num)
  obtain ⟨b, hb, hb0⟩ := root_between hf (a := 131) (b := 144) (by norm_num) (by norm_num)
  obtain ⟨c, hc, hc0⟩ := root_between hf (a := 144) (b := 1600) (by norm_num) (by norm_num)
  have hab : a < b := ha.2.trans hb.1
  have hbc : b < c := hb.2.trans hc.1
  have e1 : a ^ 2 + a * b + b ^ 2 - 1784 * (a + b) + 416016 = 0 :=
    (mul_eq_zero.1 (by linear_combination ha0 - hb0 : (a - b) * (a ^ 2 + a * b + b ^ 2 - 1784 * (a + b) + 416016) = 0)).resolve_left
      (by linarith)
  have e2 : c ^ 2 + c * b + b ^ 2 - 1784 * (c + b) + 416016 = 0 :=
    (mul_eq_zero.1 (by linear_combination hc0 - hb0 : (c - b) * (c ^ 2 + c * b + b ^ 2 - 1784 * (c + b) + 416016) = 0)).resolve_left
      (by linarith)
  have h1 : a + b + c = 1784 := by
    have := (mul_eq_zero.1 (by linear_combination e1 - e2 : (a - c) * (a + b + c - 1784) = 0)).resolve_left (by linarith)
    linarith
  have h2 : a * b + b * c + a * c = 416016 := by linear_combination -e1 + (a + b) * h1
  have h3 : a * b * c = 26127360 := by linear_combination ha0 - a ^ 2 * h1 + a * h2
  refine ⟨![a, b, c], ?_, ?_, ?_, ?_, ha, hb, hc⟩
  · intro i; fin_cases i <;> simp <;> linarith [ha.1, hb.1, hc.1]
  · rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i
    · simpa using hab
    · simpa using hbc
  · rw [Mat.charpoly_three, ← h1, ← h2, ← h3]
    simp [Fin.prod_univ_succ]
    ring
  · intro i; fin_cases i <;> simpa

end AngularModes.Levels
