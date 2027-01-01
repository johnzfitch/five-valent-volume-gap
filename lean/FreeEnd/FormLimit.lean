/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 4: the limit of the min-max values, with the zeros.
-/
import FreeEnd.Bounds

namespace FreeEnd

open HalfStrip Filter Topology

/-- `L` times the min-max value number `i`, with the zeros of the kernel, tends to the number `i` of the list with the constant modes. -/
theorem form_limit {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    Tendsto (fun c => len c * minMaxValue (stripGraph m (dn / 2) lam c (Even dn)) i) (𝓝[>] 0) (𝓝 (formLevel m dn lam i)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [form_upper hpar hmn i (half_pos hε), form_lower hpar hmn i (half_pos hε)] with c h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end FreeEnd
