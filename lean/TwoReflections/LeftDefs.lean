/-
"Two Reflections at Fixed Common Spin", Lemma 3.1 (the low end): the definitions of the pieces in `Left.lean`.

The common spin is `S / 2`. The charges `m` and `n = dn / 2` are signed; the sites are `(i, β + k)` with `β = 0` or `1 / 2`. The functions are those of
the rational gauge of `LeftGrid.lean`.
-/
import TwoReflections.LeftAmplitude

namespace TwoReflections.Left

open Complex Polynomial

/-- The offset of the second label. -/
noncomputable def off (S : ℕ) : ℂ := ((S % 2 : ℕ) : ℂ) / 2

/-- The sites of the left problem: `|m| ≤ ℓ`, `|n| ≤ t`, and `ℓ`, `t`, `S / 2` satisfy the triangle inequalities. -/
def OnGrid (S : ℕ) (m dn i k : ℤ) : Prop :=
  |m| ≤ i ∧ |dn| ≤ 2 * k + S % 2 ∧ |2 * i - (2 * k + S % 2)| ≤ S ∧ (S : ℤ) ≤ 2 * i + (2 * k + S % 2)

/-- A joint eigenfunction of the left problem, with the frequency `r = R / 2` and `x = i p`. -/
structure IsLeft (S : ℕ) (m dn : ℤ) (R : ℕ) (x : ℂ) (g : Fun) : Prop where
  support : ∀ i k, ¬OnGrid S m dn i k → g i k = 0
  eqM : ∀ i k, OnGrid S m dn i k → opM (off S) (S / 2) m (dn / 2) g i k = R * x * g i k
  eqC : ∀ i k, OnGrid S m dn i k → opC (off S) (S / 2) m (dn / 2) g i k = ((R / 2) ^ 2 + x ^ 2) * g i k

open Classical in
/-- The restriction to a grid. -/
noncomputable def cut (S : ℕ) (m dn : ℤ) (g : Fun) : Fun := fun i k => if OnGrid S m dn i k then g i k else 0

/-- `H_l(p) = Γ((1 + l + ip) / 2) / Γ((1 + l - ip) / 2)`. -/
noncomputable def gammaH (l p : ℝ) : ℂ := Gamma ((1 + l + p * I) / 2) / Gamma ((1 + l - p * I) / 2)

/-- `W_J(p) V_r(p)`. -/
noncomputable def gammaWV (J r p : ℝ) : ℂ := Gamma (J + 1 - p * I) / Gamma (J + 1 + p * I) *
  (Gamma (r + p * I) * Gamma (1 + r + p * I) / (Gamma (r - p * I) * Gamma (1 + r - p * I)))

/-- The reflection coefficient `R_L = -W_J V_r / (P_{n-a} P_{n+a})`, `P_d = H_{d-r} H_{d+r}`. -/
noncomputable def reflLeft (S a dn R : ℕ) (p : ℝ) : ℂ := -gammaWV (S / 2) (R / 2) p /
  (gammaH (dn / 2 - a - R / 2) p * gammaH (dn / 2 - a + R / 2) p * (gammaH (dn / 2 + a - R / 2) p * gammaH (dn / 2 + a + R / 2) p))

/-- The profile of the wave: the coefficient of `X^j`, `j = S / 2 + ℓ - t`, in `(1 + X)^(J + r) (1 - X)^(J - r)`. -/
noncomputable def profile (S R : ℕ) (j : ℕ) : ℤ := ((1 + X : ℤ[X]) ^ ((S + R) / 2) * (1 - X) ^ ((S - R) / 2)).coeff j

/-- The row variable `N = (ℓ + t + 1) / 2`. -/
noncomputable def rowN (S : ℕ) (i k : ℤ) : ℝ := (i + k + ((S % 2 : ℕ) : ℝ) / 2 + 1) / 2

/-- The number `j = S / 2 + ℓ - t` of the diagonal. -/
def diag (S : ℕ) (i k : ℤ) : ℕ := (i - k + S / 2).toNat

end TwoReflections.Left
