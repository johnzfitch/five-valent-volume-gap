/-
Facts on the strip operator and on the finite operators that the limit theorems use: closability, infinite rank, and the levels of the finite
operators.
-/
import HalfStrip.FiniteGraph
import HalfStrip.Abstract
import SquareRootGrowth.Main
import HalfStrip.OperatorInfinite
import HalfStrip.OperatorTransport
import HalfStrip.OperatorScale

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology

variable {m dn : ℕ} {lam : ℤ} {S o₂ o₃ o₄ o₅ : ℕ}

/-! ### FROZEN statements: the strip operator -/

/-- The operator on the test functions is closable. -/
theorem stripGraph_closable (m n lam c : ℝ) (closed : Prop) {g : H} (hg : ((0 : H), g) ∈ stripGraph m n lam c closed) : g = 0 := by
  exact Op.stripGraph_closable' m n lam c closed hg

/-- The operator has infinite rank once its graph domain is compact. -/
theorem stripGraph_infinite {m n lam c : ℝ} {closed : Prop} (hc : CompactDomain (stripGraph m n lam c closed)) :
    ¬ FiniteDimensional ℝ ((stripGraph m n lam c closed).map (LinearMap.snd ℝ H H)) := by
  exact Op.stripGraph_infinite' hc

/-! ### FROZEN statements: the finite operators -/

instance finiteGraph_finiteDimensional : FiniteDimensional ℝ (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅)) := by
  rw [(Op.finite_isImage S o₂ o₃ o₄ o₅).range]
  infer_instance

theorem finiteGraph_closable {g : H} (hg : ((0 : H), g) ∈ Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅)) : g = 0 := by
  exact (Op.finite_isImage S o₂ o₃ o₄ o₅).closable hg

/-- The finite operator in the cell embedding has the levels of `8T` divided by `2a` as its positive singular values. -/
theorem minMaxValue_finite (h : IsFamily m dn lam S o₂ o₃ o₄ o₅) (i : ℕ)
    (hi : ∃ x, i < SquareRootGrowth.levelCount (gridMatrix 2 2 S o₂ o₃ o₄ o₅) x) :
    minMaxValue (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅))
        (Module.finrank ℝ (graphKer (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅))) + i) =
      level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) := by
  exact (Op.finite_isImage S o₂ o₃ o₄ o₅).minMaxValue_eq (mul_pos two_pos (Op.pairSum_pos o₂ o₃)) gridMatrix_isHermitian Op.grid_colour i

/-- The rank of the finite operator is the number of the positive levels. -/
theorem exists_levelCount (h : IsFamily m dn lam S o₂ o₃ o₄ o₅) (i : ℕ)
    (hi : ∃ W ≤ Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅),
      Module.finrank ℝ W = Module.finrank ℝ (graphKer (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅))) + i + 1) :
    ∃ x, i < SquareRootGrowth.levelCount (gridMatrix 2 2 S o₂ o₃ o₄ o₅) x := by
  exact (Op.finite_isImage S o₂ o₃ o₄ o₅).exists_level (mul_pos two_pos (Op.pairSum_pos o₂ o₃)) gridMatrix_isHermitian Op.grid_colour hi

/-- The gap of the finite operators and the number of their levels, from `SquareRootGrowth.diameter_gap` and `diameter_levels`. -/
theorem finite_gap (m dn : ℕ) (lam : ℤ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (N : ℕ) : ∃ κ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ,
    IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → ratio S o₂ o₃ ∈ Icc c₀ c₁ →
      (∃ x, N ≤ SquareRootGrowth.levelCount (gridMatrix 2 2 S o₂ o₃ o₄ o₅) x) ∧
        ∀ i, (∃ x, i < SquareRootGrowth.levelCount (gridMatrix 2 2 S o₂ o₃ o₄ o₅) x) →
          κ ≤ level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) := by
  exact Op.finite_gap' m dn lam h0 N

/-- The two scales: `2a / (J √B) → 2√2 / c`, uniformly for `c_a` in a compact positive interval. -/
theorem scale_limit (m dn : ℕ) (lam : ℤ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) {ε : ℝ} (hε : 0 < ε) : ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ,
    IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → ratio S o₂ o₃ ∈ Icc c₀ c₁ →
      |2 * pairSum o₂ o₃ / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) - 2 * √2 / ratio S o₂ o₃| ≤ ε := by
  exact Op.scale_limit' m dn lam h0 hε

end HalfStrip
