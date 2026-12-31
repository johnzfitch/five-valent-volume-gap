/-
"Square-root growth for four outer spins of bounded diameter" (`uniform_gap/growth/diameter.tex`), Sections 2 to 6:
the four estimates for arrays from which the gap and the count follow, as propositions. This file contains only
definitions; the assembly is in `DiamAssembly.lean`.

**Dictionary.** Everything is written in the coordinates of `DiamGrid.lean`, for spins `c : UniformGap.Spins` with
`c.S = 2J` and the doubled outer spins `(c.a₂, c.a₃ | c.a₄, c.a₅)`, where `a₄ + a₅` is even (`Fit c`).

| paper                                              | here                                                       |
|----------------------------------------------------|------------------------------------------------------------|
| first pair `(j₂, j₃)`, label `ℓ`, integral          | the pair `(a₄, a₅)`, label `k = i + l - 1` of a source      |
| `a`, `m`, `x_ℓ`                                     | `c.b`, `c.n` (`2 q = |a₄ - a₅|`, `q : ℕ`), `xk c`           |
| second pair `(j₄, j₅)`, label `k`                   | the pair `(a₂, a₃)`, label `J + i - l` of a source          |
| `b`, `n`, `y_k`                                     | `c.a`, `c.m`, `yl c`                                       |
| source with the indices `(i, l)`                   | `w (i + 1) (l + 1)`; `w` vanishes for `i = 0` or `l = 0`    |
| output with the indices `(i, l)`                   | `czZ c w i l`                                              |
| `K = J + 1/2`                                      | `kap c`                                                    |
| `q = k - J` at a source                            | `i - l`                                                    |
| `U = u + 1`                                        | `J + 2 i`, so `U ≤ C₀ K` is `i ≤ R K` up to the constant    |
| `‖v‖_in ^ 2`                                       | `massD c w`                                                |
| `η = ‖D Z v / a‖`                                  | `et c w = √(forceD c w) / c.b`                             |

In every statement the constants may depend on `D` (the diameter of the outer spins, which bounds `c.m`, `c.n` and
`|c.a - c.b|`), on `Γ` (the window `K² ≍ B`), on `q` and on the cut-offs, not on the spins. Every statement is for
`K ≥ K₀`, so nothing is claimed for small spins.
-/
import SquareRootGrowth.DiamReduceMain

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- `K = J + 1/2`. -/
noncomputable def kap (c : Spins) : ℝ := ((c.S : ℝ) + 1) / 2

/-- The window: `K² ≍ B` with the constant `Γ`, and the differences of the outer spins are bounded by `D`. -/
structure InWin (D : ℕ) (Γ : ℝ) (c : Spins) : Prop where
  fit : Fit c
  up : c.b ≤ Γ * kap c ^ 2
  lo : kap c ^ 2 ≤ Γ * c.b
  ab : |c.a - c.b| ≤ D
  m_le : c.m ≤ D
  n_le : c.n ≤ D

/-- `η = ‖D Z w‖ / b`, the size of the force. -/
noncomputable def et (c : Spins) (w : ℕ → ℕ → ℝ) : ℝ := √(forceD c w) / c.b

/-- The profile `ζ` of the localized moments: a tent on `(1/2, 1)`. -/
noncomputable def bump (x : ℝ) : ℝ := max 0 (1 - |4 * x - 3|)

/-- The localized moment `M_j` at the scale `T = δ K`:
`T⁻² ∑ ζ(k / T) ((i - l) / T) ^ j w(i, l)` over the sources, `k = i + l - 1`. -/
noncomputable def mom (c : Spins) (δ : ℝ) (w : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ p ∈ nds c, bump (((p.1 : ℝ) + p.2 - 1) / (δ * kap c)) * (((p.1 : ℝ) - p.2) / (δ * kap c)) ^ j * w p.1 p.2) /
    (δ * kap c) ^ 2

/-- Smallness at the first corner, equation (small): `|w| ≤ E (k / T) ^ (3/8)` on the rows `k ≤ T = δ K`. -/
def CornerB (c : Spins) (w : ℕ → ℕ → ℝ) (δ E : ℝ) : Prop :=
  ∀ i l : ℕ, (i, l) ∈ nds c → (i : ℝ) + l - 1 ≤ δ * kap c →
    |w i l| ≤ E * (((i : ℝ) + l - 1) / (δ * kap c)) ^ (3 / 8 : ℝ)

/-- The bound on the bounded band, Lemma (base): `|w| ≤ E (i / K) ^ (1/8)` for `i ≤ R K`. At the second corner
`i ≤ J + i - l + 1/2`, so this contains the decay `((1 + label) / K) ^ (1/8)` which the correction of the second
link needs, and which makes the inverse square of either label summable against `w`. -/
def BandB (c : Spins) (w : ℕ → ℕ → ℝ) (R E : ℝ) : Prop :=
  ∀ i l : ℕ, (i : ℝ) ≤ R * kap c → |w i l| ≤ E * ((i : ℝ) / kap c) ^ (1 / 8 : ℝ)

/-- The squared input norm on `i > R K`. -/
noncomputable def tailM (c : Spins) (w : ℕ → ℕ → ℝ) (R : ℝ) : ℝ :=
  ∑ p ∈ (nds c).filter (fun p => R * kap c < p.1), w p.1 p.2 ^ 2 / Ds c.S p.1 p.2

/-- **(I) The first corner** (Sections 2 and 4, estimates (cost), (detect), (hom)). For every sufficiently small
`δ`, an array with force at most `E` and with its `q` localized moments at most `E` satisfies
`|w| ≤ C E (k / T) ^ (3/8)` for `k ≤ T = δ K`. For `q = 0` (the pair `(a₄, a₅)` is a repeated spin) there are no
moments. No condition on the other pair and none on the kernel. -/
def FirstCorner (q D : ℕ) (Γ : ℝ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ) (E : ℝ),
    InWin D Γ c → 2 * (q : ℤ) = |(c.a₄ : ℤ) - c.a₅| → K₀ ≤ kap c → OnNds c w → et c w ≤ E →
      (∀ j < q, |mom c δ w j| ≤ E) → CornerB c w δ (C * E)

/-- **(II) The bounded band through the second corner** (Section 5, Lemma (base)). From the smallness at the first
corner, for every cut-off `R`: `|w| ≤ C E (i / K) ^ (1/8)` for `i ≤ R K`. The labels `c.n`, `c.m` are arbitrary
(at most `D`); both parities of `S` occur. -/
def BaseBand (D : ℕ) (Γ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ) (E : ℝ),
    InWin D Γ c → K₀ ≤ kap c → OnNds c w → et c w ≤ E → CornerB c w δ E → BandB c w R (C * E)

/-- **(III) The tail** (Section 6). For every `ε` there is a first cut-off `R₀` such that the smallness at the first corner and
the bound on the band `i ≤ R₀ K`, with any constant `A`, make the squared input norm beyond `R₁ K` at most `ε E²`.
`R₀` may depend on `δ` and `ε` but not on `A`, because `A` is the constant of (II) at
`R₀`; `R₁` may depend on all of them. -/
def TailBound (D : ℕ) (Γ : ℝ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ R₀ : ℝ, ∀ A : ℝ, ∃ R₁ K₀ : ℝ, ∀ (c : Spins) (w : ℕ → ℕ → ℝ) (E : ℝ),
    InWin D Γ c → K₀ ≤ kap c → OnNds c w → et c w ≤ E → CornerB c w δ (A * E) → BandB c w R₀ (A * E) →
      tailM c w R₁ ≤ ε * E ^ 2

/-- **(IV) The moments for two residues** (Section 3). `J` is integral, `a₄, a₅` are even and `a₂, a₃` are odd.
Then each localized moment is at most `ε ‖w‖_in + C(ε) η`. Of the argument of the paper this is the quantitative
form: the test function is within `ε` of some `W Q` in the dual of the input norm, and `Z (W P) = W Q`. That the
kernel is trivial is not claimed here; it follows from (I) to (IV) for large `K`. The restriction `δ ≤ 1/2` keeps
the support of the test function in a compact subset of the open quadrant of the labels. -/
def MixedMoments (q D : ℕ) (Γ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε → ∃ C K₀ : ℝ, ∀ (c : Spins) (w : ℕ → ℕ → ℝ),
    InWin D Γ c → 2 * (q : ℤ) = |(c.a₄ : ℤ) - c.a₅| → K₀ ≤ kap c → OnNds c w →
      c.S % 2 = 0 → c.a₄ % 2 = 0 → c.a₂ % 2 = 1 →
        ∀ j < q, |mom c δ w j| ≤ ε * √(massD c w) + C * et c w

end SquareRootGrowth.Diam
