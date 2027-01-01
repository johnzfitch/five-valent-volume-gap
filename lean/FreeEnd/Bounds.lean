/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 4: the two bounds for the min-max values. The plan is in
`FreeEnd/ENDS.md`, Section 3.
-/
import FreeEnd.LowerMain
import FreeEnd.Upper
import FreeEnd.Parts
import HalfStrip.Levels

namespace FreeEnd

open HalfStrip Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-! ### FROZEN statements -/

/-- The upper bound, by trial functions. -/
theorem form_upper (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[>] 0, len c * minMaxValue (stripGraph m (dn / 2) lam c (Even dn)) i ≤ formLevel m dn lam i + ε :=
  Upper.form_upper hpar hmn i hε

/-- The lower bound, by the uniform limit on the long rectangle. -/
theorem form_lower (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[>] 0, formLevel m dn lam i - ε ≤ len c * minMaxValue (stripGraph m (dn / 2) lam c (Even dn)) i :=
  Lower.form_lower hpar hmn i hε

end FreeEnd
