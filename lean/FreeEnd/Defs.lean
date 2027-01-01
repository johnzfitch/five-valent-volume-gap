/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 1: the two lists of frequencies and the list of the limits.
The pattern is `m = |j₂ - j₃|`, `n = dn / 2 = |j₄ - j₅|`, `λ = 2(a - b)`. All frequencies `r` are doubled: `R = 2r` has the parity of `dn`.
-/
import HalfStrip.Cells

namespace FreeEnd

open Set

/-! ### FROZEN definitions -/

/-- The list `𝒜` of display (1), doubled: `|n - m + 1 + 2j|` for `0 ≤ j < m`. -/
def leftFree (m dn R : ℕ) : Prop := ∃ j < m, (R : ℤ) = |(dn : ℤ) - 2 * m + 2 + 4 * j|

/-- The list `ℬ` of display (2), doubled. For `λ = 2k + 1` it is `ℓ + 1/2` with `ℓ < k`, or `ℓ ≥ |k|` and `ℓ - k` even; for `λ = 2k` it is
`|k| + 1 + 2j` with `j ≥ 0`. -/
def rightFree (lam : ℤ) (R : ℕ) : Prop :=
  if lam % 2 = 1 then ∃ l : ℕ, R = 2 * l + 1 ∧ ((l : ℤ) < (lam - 1) / 2 ∨ (|(lam - 1) / 2| ≤ (l : ℤ) ∧ ((l : ℤ) - (lam - 1) / 2) % 2 = 0))
  else ∃ j : ℕ, (R : ℤ) = |lam| + 2 + 4 * j

open Classical in
/-- The first member of the list of the frequency `r = R / 2`, divided by `2πr`, with the constant modes: zero if the frequency is free at
both ends, a half if it is free at one end, one if it is free at no end. -/
noncomputable def offset (m dn : ℕ) (lam : ℤ) (R : ℕ) : ℝ :=
  if leftFree m dn R ∧ rightFree lam R then 0 else if leftFree m dn R ∨ rightFree lam R then 1 / 2 else 1

/-- The records `(R, j)`: `R > 0` has the parity of `dn`, and `j ≥ 0`. -/
def IsRecord (dn : ℕ) (q : ℕ × ℕ) : Prop := 0 < q.1 ∧ q.1 % 2 = dn % 2

/-- The value `2πr (j + x)` of a record, with the constant modes. -/
noncomputable def recordValue (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) : ℝ := Real.pi * q.1 * (q.2 + offset m dn lam q.1)

/-- The number `i` in increasing order with multiplicity among all values, with the zeros; the index starts at `0`. -/
noncomputable def formLevel (m dn : ℕ) (lam : ℤ) (i : ℕ) : ℝ :=
  sInf {x | (i : ℕ∞) < {q | IsRecord dn q ∧ recordValue m dn lam q ≤ x}.encard}

/-- The number `i` in increasing order with multiplicity among the positive values, display (3); the index starts at `0`. -/
noncomputable def endLevel (m dn : ℕ) (lam : ℤ) (i : ℕ) : ℝ :=
  sInf {x | (i : ℕ∞) < {q | IsRecord dn q ∧ 0 < recordValue m dn lam q ∧ recordValue m dn lam q ≤ x}.encard}

/-- `L = log (1 / c²)`. -/
noncomputable def len (c : ℝ) : ℝ := Real.log (1 / c ^ 2)

end FreeEnd
