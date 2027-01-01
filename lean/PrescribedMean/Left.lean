/-
The left end: the theorems in the form of `PrescribedMean/Main.lean`.
-/
import PrescribedMean.LeftWhole
import PrescribedMean.LeftLong
import PrescribedMean.LeftLog

namespace PrescribedMean.Left

open MeasureTheory Set

/-- For half-odd common spin there are no zero modes at the left end. -/
theorem no_zeroModes {m dn : ℕ} (hn : Odd dn) : zeroModes (leftGraph m dn) = ⊥ := LeftDense.no_zeroModes hn

/-- The mean on the whole left end determines the zero mode. -/
theorem left_injective {m n : ℕ} (hmn : m ≤ n) : ∀ Z ∈ zeroModes (leftGraph m (2 * n)), IsMean (Ioi 0) Z 0 → Z = 0 := by
  suffices h : ∀ Z : HalfStrip.H, Z ∈ (LeftRange.rng m (2 * n))ᗮ → IsMean (Ioi 0) Z 0 → Z = 0 from
    fun Z hZ h0 => h Z (LeftDense.mem_zeroModes.1 hZ) h0
  intro Z hZ h0
  refine LeftDense.injective hZ (Lp.ext ?_)
  filter_upwards [LeftMean.tm_ae Z, h0] with s a1 a2
  exact a1.trans a2.symm

/-- The means on the whole left end are a closed subspace of codimension `n`. -/
theorem left_codimension {m n : ℕ} (hmn : m ≤ n) :
    ∃ W : Submodule ℝ (Rad (Ioi 0)), means (leftGraph m (2 * n)) (Ioi 0) = W ∧ IsClosed (W : Set (Rad (Ioi 0))) ∧ Module.rank ℝ Wᗮ = n :=
  LeftWhole.codimension hmn

/-- For `n = 0` the costs are bounded, even on the whole end. -/
theorem left_zero : cost (leftGraph 0 0) (Ioi 0) < ⊤ ∧ ∀ Y > 0, cost (leftGraph 0 0) (Ioo 0 Y) ≤ cost (leftGraph 0 0) (Ioi 0) := LeftWhole.zero

/-- Every function on a bounded interval away from the edge is a mean, at finite cost. -/
theorem left_interior {m n : ℕ} (hmn : m ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    means (leftGraph m (2 * n)) (Icc a b) = univ ∧ cost (leftGraph m (2 * n)) (Icc a b) < ⊤ := LeftObs.interior hmn ha hab

/-- The functions orthogonal to all means are analytic, and at infinity they are analytic in `exp (-s)` and vanish. -/
theorem left_obstruction {m n : ℕ} (hmn : m ≤ n) {h : Rad (Ioi 0)} (hh : ∀ f ∈ means (leftGraph m (2 * n)) (Ioi 0), inner ℝ f h = 0) :
    ∃ g, IsObstruction h g := LeftObs.obstruction hmn hh

/-- Every function on a bounded interval that begins at the edge is a mean, at finite cost. -/
theorem left_bounded {m n : ℕ} (hmn : m ≤ n) {Y : ℝ} (hY : 0 < Y) :
    means (leftGraph m (2 * n)) (Ioo 0 Y) = univ ∧ cost (leftGraph m (2 * n)) (Ioo 0 Y) < ⊤ := LeftObs.bounded hmn hY

/-- The cost on long intervals for `n > 0`: it is of the order `e^{D Y}`, where `D ≥ n` is the largest order of vanishing in `z` of an obstruction. -/
theorem left_long {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) : ∃ D : ℕ, n ≤ D ∧
    IsGreatest {d : ℕ | ∃ h g, h ≠ 0 ∧ (∀ f ∈ means (leftGraph m (2 * n)) (Ioi 0), inner ℝ f h = 0) ∧ IsObstruction h g ∧ analyticOrderAt g 0 = d} D ∧
    ∃ a b Y₀ : ℝ, 0 < a ∧ 0 < b ∧ ∀ Y ≥ Y₀, ENNReal.ofReal (a * Real.exp (D * Y)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) ∧
      cost (leftGraph m (2 * n)) (Ioo 0 Y) ≤ ENNReal.ofReal (b * Real.exp (D * Y)) := LeftLong.long hmn hn

/-- The cost on short intervals: `C - 1` is of the order `Y` for `n = 0` and `Y |log Y|` for `n > 0`. -/
theorem left_short {m n : ℕ} (hmn : m ≤ n) : ∃ a b Y₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < Y₀ ∧ ∀ Y ∈ Ioo 0 Y₀,
    ENNReal.ofReal (1 + a * (if n = 0 then Y else Y * |Real.log Y|)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) ∧
      cost (leftGraph m (2 * n)) (Ioo 0 Y) ≤ ENNReal.ofReal (1 + b * (if n = 0 then Y else Y * |Real.log Y|)) := LeftLog.short hmn

end PrescribedMean.Left
