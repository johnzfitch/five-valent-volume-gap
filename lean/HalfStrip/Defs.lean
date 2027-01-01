/-
The operator on the half-strip `(0, ∞) × (0, π)`: the definitions shared by "The Spectrum on the Half-Strip"
(`uniform_gap/growth/strip/strip.tex`), "Four Outer Spins at Fixed Differences" (`uniform_gap/growth/patterns/patterns.tex`) and the
papers after them.

The parameters of a strip are `m = |j₂ - j₃|` (an integer), `n = |j₄ - j₅|`, the shift `λ = 2(a - b)` and `c > 0`; `closed` says that the
common spin is integral, and then the wall `t = π` carries the condition `F = 0` too. A closed operator is given by its graph, a closed
subspace of `H × H`. Levels and singular values are numbered from `0`: the paper's `q₁`, `σ₁` have the index `0` here.
-/
import SquareRootGrowth.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace HalfStrip

open MeasureTheory Set VolumeGap
open scoped ContDiff

/-! ### FROZEN definitions: closed operators given by their graph, and their singular values -/

section Graph

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `σ` lists the positive singular values of the operator with the graph `G`, in increasing order and with multiplicity: there are
orthonormal vectors `f i` in the source and `g i` in the target with `L f_i = σ_i g_i`, `L* g_i = σ_i f_i`, and a vector of the domain that
is orthogonal to all `f i` is in the kernel. (`L* g = σ f` means `⟪y, g⟫ = σ ⟪x, f⟫` for all `(x, y)` in the graph.) -/
def IsSingularList (G : Submodule ℝ (E × F)) (σ : ℕ → ℝ) : Prop :=
  Monotone σ ∧ (∀ i, 0 < σ i) ∧ Filter.Tendsto σ Filter.atTop Filter.atTop ∧
    ∃ (f : ℕ → E) (g : ℕ → F), Orthonormal ℝ f ∧ Orthonormal ℝ g ∧
      (∀ i, (f i, σ i • g i) ∈ G) ∧ (∀ i, ∀ p ∈ G, inner ℝ p.2 (g i) = σ i * inner ℝ p.1 (f i)) ∧
      ∀ p ∈ G, (∀ i, inner ℝ p.1 (f i) = 0) → p.2 = 0

open Classical in
/-- The list of the positive singular values. It is unique if it exists (`IsSingularList.unique`). -/
noncomputable def singularValue (G : Submodule ℝ (E × F)) : ℕ → ℝ :=
  if h : ∃ σ, IsSingularList G σ then h.choose else 0

/-- The graph domain embeds compactly: the vectors of the domain with graph norm at most one have a compact closure. -/
def CompactDomain (G : Submodule ℝ (E × F)) : Prop :=
  IsCompact (closure {x : E | ∃ y, (x, y) ∈ G ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1})

end Graph

/-! ### FROZEN definitions: the strip -/

/-- The open half-strip `(0, ∞) × (0, π)`. -/
def strip : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 Real.pi

/-- The closed half-strip. -/
def closedStrip : Set (ℝ × ℝ) := Ici 0 ×ˢ Icc 0 Real.pi

/-- `H = L²((0, ∞) × (0, π), ds dt)`, with real functions. -/
abbrev H : Type := Lp ℝ 2 (volume.restrict strip)

/-- The potential
`V = (sinh s sin t / 2) (λ c² + c⁴ X Y + (1 - 4m²)/(X - Y)² + (4n² - 1)/(X + Y)²)`, `X = cosh s`, `Y = cos t`. -/
noncomputable def potential (m n lam c : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sinh p.1 * Real.sin p.2 / 2 *
    (lam * c ^ 2 + c ^ 4 * (Real.cosh p.1 * Real.cos p.2) + (1 - 4 * m ^ 2) / (Real.cosh p.1 - Real.cos p.2) ^ 2 +
      (4 * n ^ 2 - 1) / (Real.cosh p.1 + Real.cos p.2) ^ 2)

/-- `ℒ F = 2 F_{st} + V F`. -/
noncomputable def stripL (m n lam c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * deriv (fun s => deriv (fun t => F (s, t)) p.2) p.1 + potential m n lam c p * F p

/-- The space `𝒞` of the paper on fixed differences: smooth on the closed strip, supported in bounded `s`, zero near the two corners
`(0, 0)` and `(0, π)`, with `F(0, t) = F(s, 0) = 0`, and with `F(s, π) = 0` if the common spin is integral. A smooth function on the closed
strip is the restriction of a smooth function on the plane. -/
def IsCore (closed : Prop) (F : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ (∃ s₀, ∀ p ∈ closedStrip, s₀ ≤ p.1 → F p = 0) ∧
    (∃ r > 0, ∀ p ∈ closedStrip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → F p = 0) ∧
    (∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) ∧ (∀ s, 0 ≤ s → F (s, 0) = 0) ∧ (closed → ∀ s, 0 ≤ s → F (s, Real.pi) = 0)

/-- The space `𝒞` of the paper on the half-step family (`m = 0`, `n = 1/2`, the wall `t = π` free): smooth on the closed strip, supported in
bounded `s`, with `F(0, t) = F(s, 0) = 0`. The functions need not vanish near the corners. -/
def IsWideCore (F : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ (∃ s₀, ∀ p ∈ closedStrip, s₀ ≤ p.1 → F p = 0) ∧
    (∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) ∧ (∀ s, 0 ≤ s → F (s, 0) = 0)

/-- The graph of `ℒ` on a set of test functions: the pairs of classes of `F` and `ℒ F`. -/
def testGraph (m n lam c : ℝ) (P : (ℝ × ℝ → ℝ) → Prop) : Set (H × H) :=
  {q | ∃ F, P F ∧ q.1 =ᵐ[volume.restrict strip] F ∧ q.2 =ᵐ[volume.restrict strip] stripL m n lam c F}

/-- The graph of the closed operator `ℒ`: the closure of the graph on `𝒞`. -/
noncomputable def stripGraph (m n lam c : ℝ) (closed : Prop) : Submodule ℝ (H × H) :=
  (Submodule.span ℝ (testGraph m n lam c (IsCore closed))).topologicalClosure

/-- The graph of `ℒ_{c,λ}` of the half-step family, closed from the larger space of test functions. -/
noncomputable def familyGraph (lam c : ℝ) : Submodule ℝ (H × H) :=
  (Submodule.span ℝ (testGraph 0 (1 / 2) lam c IsWideCore)).topologicalClosure

/-- The positive singular values `σ₁(c) ≤ σ₂(c) ≤ …` of the strip operator; the index starts at `0`. -/
noncomputable def sigma (m n lam : ℝ) (closed : Prop) (c : ℝ) (i : ℕ) : ℝ := singularValue (stripGraph m n lam c closed) i

/-! ### FROZEN definitions: the finite levels -/

/-- The positive levels `q₁ ≤ q₂ ≤ …` of a Hermitian matrix with multiplicity; the index starts at `0`. If there are at most `i`
positive eigenvalues the value is `0`. -/
noncomputable def level {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (i : ℕ) : ℝ :=
  sInf {x | i < SquareRootGrowth.levelCount M x}

/-- The doubled outer spins `o₂, …, o₅` have the pair data `m`, `n`, `λ`, all doubled: `|o₂ - o₃| = 2m`, `|o₄ - o₅| = 2n`,
`(o₂ + o₃) - (o₄ + o₅) = λ`. The first pair has equal residues modulo one, so `m` is an integer. -/
def HasPattern (m dn : ℕ) (lam : ℤ) (o₂ o₃ o₄ o₅ : ℕ) : Prop :=
  |(o₂ : ℤ) - o₃| = 2 * m ∧ |(o₄ : ℤ) - o₅| = dn ∧ (o₂ : ℤ) + o₃ - (o₄ + o₅) = lam

/-- The second smallest of four numbers. -/
def secondSmallest (o₂ o₃ o₄ o₅ : ℕ) : ℕ := ([o₂, o₃, o₄, o₅].mergeSort (· ≤ ·)).getD 1 0

end HalfStrip
