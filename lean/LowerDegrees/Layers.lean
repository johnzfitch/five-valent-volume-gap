/-
"The Cost of Lower Degrees in the Five-Spin Problem", Theorem 1.2, Proposition 5.1 and Theorem 5.2.
-/
import LowerDegrees.FirstMain
import LowerDegrees.FirstLayer
import LowerDegrees.DiskCheck
import LowerDegrees.LimitMain
import LowerDegrees.Defs

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope Filter Topology

/-! ### FROZEN statements -/

/-- **Theorem 1.2**, the uniform formula `E_L(r) = m²/(2L) log(1 + N) + O_m(1)`. -/
theorem layer_cost {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, ∀ b a r L : ℕ, Admissible b a r → 1 ≤ L →
    |layerMin b m a r L - (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r)| ≤ K := by
  exact layer_cost' hm

/-- **Theorem 1.2**: the transfer is feasible on the first layer and costs at most `E_1(r) + O_m(1)`. -/
theorem transfer_excess {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, ∀ b a r : ℕ, Admissible b a r →
    LayerFeasible b m a r 1 (fun i _ => transfer b m a r m i) ∧
      shellCost m r (transfer b m a r m) ≤ layerMin b m a r 1 + K := by
  exact transfer_excess' hm

/-- **Proposition 5.1**: the disk problem has a unique minimiser. -/
theorem disk_minimiser {m : ℕ} (hm : 1 ≤ m) :
    ∃! f : ℕ → ℕ → ℝ, DiskFeasible m f ∧ HasSum (fun p : ℕ × ℕ => f p.1 p.2 ^ 2) (diskMin m) := by
  exact disk_minimiser' hm

/-- **Proposition 5.1**: `ℰ_m > 2m`. -/
theorem two_mul_lt_diskMin {m : ℕ} (hm : 1 ≤ m) : 2 * (m : ℝ) < diskMin m := by
  exact two_mul_lt_diskMin' hm

/-- **Proposition 5.1**: `E_∞(r) → ℰ_m` as `N → ∞`, and the minimising arrays, weighted by `√ω_i` and
extended by zero, converge in `ℓ²` to the minimiser on the disk. -/
theorem all_layers_limit {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℕ → ℝ} (hf : DiskFeasible m f)
    (hf' : HasSum (fun p : ℕ × ℕ => f p.1 p.2 ^ 2) (diskMin m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ b a r : ℕ, Admissible b a r → N₀ ≤ layerScale b m a r →
      |layerMin b m a r (r + 1) - diskMin m| ≤ ε ∧
      ∀ x : ℕ → ℕ → ℝ, LayerFeasible b m a r (r + 1) x → layerCost m r (r + 1) x = layerMin b m a r (r + 1) →
        ∑' p : ℕ × ℕ, ((if p.1 + 2 * p.2 ≤ r then √(omega m p.1) * x p.1 p.2 else 0) - f p.1 p.2) ^ 2 ≤
          ε := by
  exact all_layers_limit' hm hf hf' hε

/-- **Theorem 5.2 (the transition)**, which contains the last two sentences of Theorem 1.2:
`E_L(r) = ℰ_m + m²/(2L) log(1 + N) + o(1)` as `N → ∞` and `L → ∞` at arbitrary relative speeds. -/
theorem transition {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ L₀ : ℝ, ∀ b a r L : ℕ, Admissible b a r → N₀ ≤ layerScale b m a r → L₀ ≤ L →
      |layerMin b m a r L - (diskMin m + (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r))| ≤
        ε := by
  exact transition' hm hε

end LowerDegrees
