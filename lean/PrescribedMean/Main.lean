/-
The main theorems of "Prescribing the Mean up to the Boundary" (`boundary.tex`), and Theorem 1.2 of the paper on the wave transform (`transform.tex`).
-/
import PrescribedMean.Defs
import PrescribedMean.Left
import PrescribedMean.Right

namespace PrescribedMean

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ### FROZEN statements: compact intervals inside an end (`transform.tex`, Theorem 1.2) -/

/-- For half-odd common spin there are no zero modes, at either end. -/
theorem no_zeroModes {m dn : ℕ} {lam : ℤ} (hn : Odd dn) (hl : Odd lam) : zeroModes (leftGraph m dn) = ⊥ ∧ zeroModes (rightGraph lam) = ⊥ :=
  ⟨Left.no_zeroModes hn, Right.no_zeroModes_right hl⟩

/-- For integral common spin every function on a compact interval inside the left end is the mean of a zero mode, with a bound. -/
theorem left_interior {m n : ℕ} (hmn : m ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    means (leftGraph m (2 * n)) (Icc a b) = univ ∧ cost (leftGraph m (2 * n)) (Icc a b) < ⊤ :=
  Left.left_interior hmn ha hab

/-- The same at the right end. -/
theorem right_interior (k : ℤ) {a b : ℝ} (hab : a < b) :
    means (rightGraph (2 * k)) (Icc a b) = univ ∧ cost (rightGraph (2 * k)) (Icc a b) < ⊤ :=
  Right.right_interior k hab

/-! ### FROZEN statements: intervals that reach the boundary (`boundary.tex`, Theorem 1.1) -/

/-- The mean on the whole left end determines the zero mode. -/
theorem left_injective {m n : ℕ} (hmn : m ≤ n) : ∀ Z ∈ zeroModes (leftGraph m (2 * n)), IsMean (Ioi 0) Z 0 → Z = 0 :=
  Left.left_injective hmn

/-- The means on the whole left end are a closed subspace of codimension `n`. -/
theorem left_codimension {m n : ℕ} (hmn : m ≤ n) :
    ∃ W : Submodule ℝ (Rad (Ioi 0)), means (leftGraph m (2 * n)) (Ioi 0) = W ∧ IsClosed (W : Set (Rad (Ioi 0))) ∧ Module.rank ℝ Wᗮ = n :=
  Left.left_codimension hmn

/-- The functions orthogonal to all means are analytic, also at infinity in `z = e^{-s}`, where they vanish. -/
theorem left_obstruction {m n : ℕ} (hmn : m ≤ n) {h : Rad (Ioi 0)} (hh : ∀ f ∈ means (leftGraph m (2 * n)) (Ioi 0), inner ℝ f h = 0) :
    ∃ g, IsObstruction h g :=
  Left.left_obstruction hmn hh

/-- On a bounded interval at the boundary every mean occurs. -/
theorem left_bounded {m n : ℕ} (hmn : m ≤ n) {Y : ℝ} (hY : 0 < Y) :
    means (leftGraph m (2 * n)) (Ioo 0 Y) = univ ∧ cost (leftGraph m (2 * n)) (Ioo 0 Y) < ⊤ :=
  Left.left_bounded hmn hY

/-- The cost on short intervals: `C - 1` is of the order `Y` for `n = 0` and `Y |log Y|` for `n > 0`. -/
theorem left_short {m n : ℕ} (hmn : m ≤ n) : ∃ a b Y₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < Y₀ ∧ ∀ Y ∈ Ioo 0 Y₀,
    ENNReal.ofReal (1 + a * (if n = 0 then Y else Y * |Real.log Y|)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) ∧
      cost (leftGraph m (2 * n)) (Ioo 0 Y) ≤ ENNReal.ofReal (1 + b * (if n = 0 then Y else Y * |Real.log Y|)) :=
  Left.left_short hmn

/-- The cost on long intervals for `n > 0`: it is of the order `e^{D Y}`, where `D ≥ n` is the largest order of vanishing in `z` of an obstruction. -/
theorem left_long {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) : ∃ D : ℕ, n ≤ D ∧
    IsGreatest {d : ℕ | ∃ h g, h ≠ 0 ∧ (∀ f ∈ means (leftGraph m (2 * n)) (Ioi 0), inner ℝ f h = 0) ∧ IsObstruction h g ∧ analyticOrderAt g 0 = d} D ∧
    ∃ a b Y₀ : ℝ, 0 < a ∧ 0 < b ∧ ∀ Y ≥ Y₀, ENNReal.ofReal (a * Real.exp (D * Y)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) ∧
      cost (leftGraph m (2 * n)) (Ioo 0 Y) ≤ ENNReal.ofReal (b * Real.exp (D * Y)) :=
  Left.left_long hmn hn

/-- For `n = 0` the costs are bounded, even on the whole end. -/
theorem left_zero : cost (leftGraph 0 0) (Ioi 0) < ⊤ ∧ ∀ Y > 0, cost (leftGraph 0 0) (Ioo 0 Y) ≤ cost (leftGraph 0 0) (Ioi 0) :=
  Left.left_zero

/-! ### FROZEN statements: intervals that reach the boundary (`boundary.tex`, Theorem 1.2) -/

/-- On `(-∞, Y)` at the right end the means are dense, and not everything. -/
theorem right_dense (k : ℤ) (Y : ℝ) : Dense (means (rightGraph (2 * k)) (Iio Y)) ∧ means (rightGraph (2 * k)) (Iio Y) ≠ univ :=
  Right.right_dense k Y

/-- An impossible mean: `h(s) = ∑ j⁻¹ η(s - Y + 2j)` for a smooth unit bump `η` supported in `(0, 1)`. -/
theorem right_impossible (k : ℤ) (Y : ℝ) {η : ℝ → ℝ} (h1 : ContDiff ℝ ∞ η) (h2 : tsupport η ⊆ Ioo 0 1) (h3 : ∫ x, η x ^ 2 = 1) :
    ∃ h : Rad (Iio Y), h =ᵐ[volume.restrict (Iio Y)] (fun s => ∑' j : ℕ, 1 / (j + 1 : ℝ) * η (s - Y + 2 * (j + 1))) ∧
      h ∉ means (rightGraph (2 * k)) (Iio Y) :=
  Right.right_impossible k Y h1 h2 h3

/-- The costs at the right end grow at least like `e^{-S / 2}` as `S → -∞`. -/
theorem right_cost (k : ℤ) (Y : ℝ) : ∃ c > 0, ∃ S₀ < Y, ∀ S ≤ S₀, ENNReal.ofReal (c * Real.exp (-S / 2)) ≤ cost (rightGraph (2 * k)) (Ioo S Y) ∧
    ENNReal.ofReal (c * Real.exp (-S / 2)) ≤ cost (rightGraph (2 * k)) (Ioi S) :=
  Right.right_cost k Y

/-- The means on the whole right end are not everything either. -/
theorem right_not_onto (k : ℤ) : means (rightGraph (2 * k)) univ ≠ univ :=
  Right.right_not_onto k

end PrescribedMean
