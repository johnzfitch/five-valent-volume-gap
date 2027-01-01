/-
"Prescribing the Mean up to the Boundary" (`uniform_gap/growth/patterns/boundary/boundary.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
-/
import PrescribedMean.Main

namespace Papers.Boundary

section

open PrescribedMean
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- **Theorem 1.1** (Left end): The mean on the whole left end determines the zero mode. -/
theorem theorem_1_1_left_injective {m n : ℕ} (hmn : m ≤ n) :
    ∀ Z ∈ zeroModes (leftGraph m (2 * n)), IsMean (Ioi 0) Z 0 → Z = 0 :=
  PrescribedMean.left_injective hmn

/-- **Theorem 1.1**: The means on the whole left end are a closed subspace of codimension `n`. -/
theorem theorem_1_1_left_codimension {m n : ℕ} (hmn : m ≤ n) :
    ∃ W : Submodule ℝ (Rad (Ioi 0)), means (leftGraph m (2 * n)) (Ioi 0) = W ∧ IsClosed (W : Set (Rad (Ioi 0))) ∧ Module.rank ℝ Wᗮ = n :=
  PrescribedMean.left_codimension hmn

/-- **Theorem 1.1**: The functions orthogonal to all means are analytic, also at infinity in `z = e^{-s}`, where they vanish. -/
theorem theorem_1_1_left_obstruction {m n : ℕ} (hmn : m ≤ n) {h : Rad (Ioi 0)} (hh : ∀ f ∈ means (leftGraph m (2 * n)) (Ioi 0), inner ℝ f h = 0) :
    ∃ g, IsObstruction h g :=
  PrescribedMean.left_obstruction hmn hh

/-- **Theorem 1.1**: On a bounded interval at the boundary every mean occurs. -/
theorem theorem_1_1_left_bounded {m n : ℕ} (hmn : m ≤ n) {Y : ℝ} (hY : 0 < Y) :
    means (leftGraph m (2 * n)) (Ioo 0 Y) = univ ∧ cost (leftGraph m (2 * n)) (Ioo 0 Y) < ⊤ :=
  PrescribedMean.left_bounded hmn hY

/-- **Theorem 1.1**: The cost on short intervals: `C - 1` is of the order `Y` for `n = 0` and `Y |log Y|` for `n > 0`. -/
theorem theorem_1_1_left_short {m n : ℕ} (hmn : m ≤ n) :
    ∃ a b Y₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < Y₀ ∧ ∀ Y ∈ Ioo 0 Y₀,
    ENNReal.ofReal (1 + a * (if n = 0 then Y else Y * |Real.log Y|)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) ∧
      cost (leftGraph m (2 * n)) (Ioo 0 Y) ≤ ENNReal.ofReal (1 + b * (if n = 0 then Y else Y * |Real.log Y|)) :=
  PrescribedMean.left_short hmn

/-- **Theorem 1.1**: The cost on long intervals for `n > 0`: it is of the order `e^{D Y}`, where `D ≥ n` is the largest order of vanishing in `z` of
an obstruction. -/
theorem theorem_1_1_left_long {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) :
    ∃ D : ℕ, n ≤ D ∧
    IsGreatest {d : ℕ | ∃ h g, h ≠ 0 ∧ (∀ f ∈ means (leftGraph m (2 * n)) (Ioi 0), inner ℝ f h = 0) ∧ IsObstruction h g ∧ analyticOrderAt g 0 = d} D ∧
    ∃ a b Y₀ : ℝ, 0 < a ∧ 0 < b ∧ ∀ Y ≥ Y₀, ENNReal.ofReal (a * Real.exp (D * Y)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) ∧
      cost (leftGraph m (2 * n)) (Ioo 0 Y) ≤ ENNReal.ofReal (b * Real.exp (D * Y)) :=
  PrescribedMean.left_long hmn hn

/-- **Theorem 1.1**: For `n = 0` the costs are bounded, even on the whole end. -/
theorem theorem_1_1_left_zero :
    cost (leftGraph 0 0) (Ioi 0) < ⊤ ∧ ∀ Y > 0, cost (leftGraph 0 0) (Ioo 0 Y) ≤ cost (leftGraph 0 0) (Ioi 0) :=
  PrescribedMean.left_zero

/-- **Theorem 1.2** (Right end): On `(-∞, Y)` at the right end the means are dense, and not everything. -/
theorem theorem_1_2_right_dense (k : ℤ) (Y : ℝ) :
    Dense (means (rightGraph (2 * k)) (Iio Y)) ∧ means (rightGraph (2 * k)) (Iio Y) ≠ univ :=
  PrescribedMean.right_dense k Y

/-- **Theorem 1.2**: An impossible mean: `h(s) = ∑ j⁻¹ η(s - Y + 2j)` for a smooth unit bump `η` supported in `(0, 1)`. -/
theorem theorem_1_2_right_impossible (k : ℤ) (Y : ℝ) {η : ℝ → ℝ} (h1 : ContDiff ℝ ∞ η) (h2 : tsupport η ⊆ Ioo 0 1) (h3 : ∫ x, η x ^ 2 = 1) :
    ∃ h : Rad (Iio Y), h =ᵐ[volume.restrict (Iio Y)] (fun s => ∑' j : ℕ, 1 / (j + 1 : ℝ) * η (s - Y + 2 * (j + 1))) ∧
      h ∉ means (rightGraph (2 * k)) (Iio Y) :=
  PrescribedMean.right_impossible k Y h1 h2 h3

/-- **Theorem 1.2**: The costs at the right end grow at least like `e^{-S / 2}` as `S → -∞`. -/
theorem theorem_1_2_right_cost (k : ℤ) (Y : ℝ) :
    ∃ c > 0, ∃ S₀ < Y, ∀ S ≤ S₀, ENNReal.ofReal (c * Real.exp (-S / 2)) ≤ cost (rightGraph (2 * k)) (Ioo S Y) ∧
    ENNReal.ofReal (c * Real.exp (-S / 2)) ≤ cost (rightGraph (2 * k)) (Ioi S) :=
  PrescribedMean.right_cost k Y

/-- **Theorem 1.2**: The means on the whole right end are not everything either. -/
theorem theorem_1_2_right_not_onto (k : ℤ) :
    means (rightGraph (2 * k)) univ ≠ univ :=
  PrescribedMean.right_not_onto k

end

end Papers.Boundary
