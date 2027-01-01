/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`): Theorem 1.1. The definitions are in `FreeEnd/Defs.lean`.
-/
import FreeEnd.FormLimit
import FreeEnd.Nullity

namespace FreeEnd

open HalfStrip Set Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-! ### FROZEN statements

For an integral common spin (`dn` even) the first pair has the smaller difference, `m ≤ n`. -/

/-- **Theorem 1.1**, the nullity: the kernel of `ℒ` has the dimension `|𝒜 ∩ ℬ|`, for every `c > 0`. -/
theorem nullity (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {c : ℝ} (hc : 0 < c) :
    Module.finrank ℝ (graphKer (stripGraph m (dn / 2) lam c (Even dn))) = {R | leftFree m dn R ∧ rightFree lam R}.ncard := by
  exact Nullity.nullity hpar hmn hc

/-- **Theorem 1.1**: `L σ_i(c)` tends to the number `i` of the list (3). -/
theorem low_levels (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    Tendsto (fun c => len c * sigma m (dn / 2) lam (Even dn) c i) (𝓝[>] 0) (𝓝 (endLevel m dn lam i)) := by
  exact Nullity.low_levels hpar hmn i

end FreeEnd
