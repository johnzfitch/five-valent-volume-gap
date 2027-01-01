/-
The finite operator `A_a` of the recoupling grid embedded in `L²` of the half-strip: the cells of "Four Outer Spins at Fixed Differences"
(`patterns.tex`, Section 2) and "The Spectrum on the Half-Strip" (`strip.tex`, Section 2), and the resolvents of a closed operator that is
given by its graph.
-/
import HalfStrip.Defs

namespace HalfStrip

open MeasureTheory Set VolumeGap

/-! ### FROZEN definitions: resolvents -/

section Graph

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `R = (1 + L* L)⁻¹` for the closed operator `L` with the graph `G`: for each `h` the vector `R h` is in the domain, and
`⟪L x, L R h⟫ + ⟪x, R h⟫ = ⟪x, h⟫` for all `x` in the domain. -/
def IsResolvent (G : Submodule ℝ (E × F)) (R : E →L[ℝ] E) : Prop :=
  ∀ h, ∃ g, (R h, g) ∈ G ∧ ∀ p ∈ G, inner ℝ p.2 g + inner ℝ p.1 (R h) = inner ℝ p.1 h

/-- `R = (L* L)⁻¹` for the closed operator `L` with the graph `G`: `⟪L x, L R h⟫ = ⟪x, h⟫` for all `x` in the domain. If the domain is not
dense, `R` vanishes on its orthogonal complement. -/
def IsGramInverse (G : Submodule ℝ (E × F)) (R : E →L[ℝ] E) : Prop :=
  ∀ h, ∃ g, (R h, g) ∈ G ∧ ∀ p ∈ G, inner ℝ p.2 g = inner ℝ p.1 h

/-- The kernel of the operator with the graph `G`. -/
def graphKer (G : Submodule ℝ (E × F)) : Submodule ℝ E := G.comap (LinearMap.inl ℝ E F)

end Graph

/-! ### FROZEN definitions: the families of spins

All spins are doubled: `S = 2J`, and `o₂, …, o₅` are the outer spins. -/

/-- Positive spins with an integral sum whose outer spins have the pattern `(m, n, λ)`, `dn = 2n`. -/
def IsFamily (m dn : ℕ) (lam : ℤ) (S o₂ o₃ o₄ o₅ : ℕ) : Prop :=
  (1 ≤ S ∧ 1 ≤ o₂ ∧ 1 ≤ o₃ ∧ 1 ≤ o₄ ∧ 1 ≤ o₅) ∧ (S + o₂ + o₃ + o₄ + o₅) % 2 = 0 ∧ HasPattern m dn lam o₂ o₃ o₄ o₅

/-- `a = j₂ + j₃ + 1`. -/
noncomputable def pairSum (o₂ o₃ : ℕ) : ℝ := ((o₂ : ℝ) + o₃) / 2 + 1

/-- `c_a = K / √a` with `K = J + 1/2`. -/
noncomputable def ratio (S o₂ o₃ : ℕ) : ℝ := (((S : ℝ) + 1) / 2) / √(pairSum o₂ o₃)

/-! ### FROZEN definitions: the cells

A site `p = (2ℓ, 2k)` of the grid has `ℓ + k - J = 2i + ε` and `ℓ - k + J = 2l + ε`, where `ε = 1` on the sources and `ε = 0` on the
outputs. -/

/-- The colour of a site: `true` for the sources, where `ℓ + k - J` is odd. -/
def isSource (S : ℕ) (p : ℤ × ℤ) : Bool := decide ((p.1 + p.2 - S) / 2 % 2 = 1)

/-- The index `i` of a site. -/
def rowIndex (S : ℕ) (p : ℤ × ℤ) : ℕ := ((p.1 + p.2 - S) / 2 / 2).toNat

/-- The index `l` of a site. -/
def colIndex (S : ℕ) (p : ℤ × ℤ) : ℕ := ((p.1 - p.2 + S) / 2 / 2).toNat

/-- The mesh in `s`: `cosh s_{i-1} = 1 + 2i/K`, `K = J + 1/2`. So the cell `i` is the interval from `meshS S i` to `meshS S (i + 1)`. -/
noncomputable def meshS (S i : ℕ) : ℝ := Real.arcosh (1 + 2 * i / (((S : ℝ) + 1) / 2))

/-- The mesh in `t`: `cos t_{l-1} = 1 - 2l/M`, `M = ⌊J⌋ + 1`. -/
noncomputable def meshT (S l : ℕ) : ℝ := Real.arccos (1 - 2 * l / ((S / 2 + 1 : ℕ) : ℝ))

/-- The cell of a site. -/
noncomputable def cell (S : ℕ) (p : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ioo (meshS S (rowIndex S p)) (meshS S (rowIndex S p + 1)) ×ˢ Ioo (meshT S (colIndex S p)) (meshT S (colIndex S p + 1))

/-- The area `d_{il}` of a cell. -/
noncomputable def cellArea (S : ℕ) (p : ℤ × ℤ) : ℝ :=
  (meshS S (rowIndex S p + 1) - meshS S (rowIndex S p)) * (meshT S (colIndex S p + 1) - meshT S (colIndex S p))

/-- The step function on the strip with the value `ξ_p / √(d_p)` on the cell of `p`, for the sites of one colour. -/
noncomputable def stepFun (S : ℕ) (A : Finset (ℤ × ℤ)) (src : Bool) (ξ : ℤ × ℤ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ p ∈ A with isSource S p = src, (cell S p).indicator (fun _ => ξ p / √(cellArea S p)) x

/-- The operator `A_a` on arrays: `(A_a ξ)_p = ∑_q ± (8T)_{pq} ξ_q / (2a)`, with the sign `+` on the links that change `ℓ` and `-` on those
that change `k`, summed over the sources `q`. -/
noncomputable def finiteOp (S o₂ o₃ o₄ o₅ : ℕ) (ξ : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  ∑ q ∈ gridSite S o₂ o₃ o₄ o₅ with isSource S q = true,
    (if p.2 = q.2 then 1 else -1) * gridEntry 2 2 S o₂ o₃ o₄ o₅ p q / (2 * pairSum o₂ o₃) * ξ q

/-- The graph of `A_a` in `H × H`: the pairs `(P_a ξ, Q_a A_a ξ)`. -/
def finiteGraph (S o₂ o₃ o₄ o₅ : ℕ) : Set (H × H) :=
  {q | ∃ ξ : ℤ × ℤ → ℝ,
    q.1 =ᵐ[volume.restrict strip] stepFun S (gridSite S o₂ o₃ o₄ o₅) true ξ ∧
      q.2 =ᵐ[volume.restrict strip] stepFun S (gridSite S o₂ o₃ o₄ o₅) false (finiteOp S o₂ o₃ o₄ o₅ ξ)}

end HalfStrip
