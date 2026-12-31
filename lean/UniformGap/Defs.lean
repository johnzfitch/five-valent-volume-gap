/-
"A Uniform Volume Gap at Equal Weights": the definitions of Sections 2 to 8. This file is the shared
vocabulary of the library `UniformGap`; it contains no theorem.

The spins are doubled natural numbers, `c : Spins` with `c.S = 2J`, `c.a₂ = 2j₂`, …, and the sites
are the points `p = (2ℓ, 2k) : ℤ × ℤ` of `VolumeGap.gridSite`. Everything else is a real number in
the units of the paper.
-/
import VolumeGap.Grid
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace UniformGap

open VolumeGap Finset

/-! ### FROZEN definitions -/

/-- The doubled spins `S = 2J` and `a₂, …, a₅ = 2j₂, …, 2j₅`. -/
structure Spins where
  S : ℕ
  a₂ : ℕ
  a₃ : ℕ
  a₄ : ℕ
  a₅ : ℕ

/-! #### Section 2: labels, links and the diagonal -/

/-- `γ(t) = Γ(t + 1) / Γ(t + 1/2)`. -/
noncomputable def gam (t : ℝ) : ℝ := Real.Gamma (t + 1) / Real.Gamma (t + 1 / 2)

/-- The squared link (1): `(a² - ℓ²)(ℓ² - m²) / (4ℓ² - 1)`. It is `0` at `ℓ = m` and `ℓ = a`, also at
the removable singularity `ℓ = 1/2`. -/
noncomputable def linkSq (a m l : ℝ) : ℝ := (a ^ 2 - l ^ 2) * (l ^ 2 - m ^ 2) / (4 * l ^ 2 - 1)

/-- `ℓ` at the site `p = (2ℓ, 2k)`. -/
noncomputable def el (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) / 2
/-- `k` at the site `p = (2ℓ, 2k)`. -/
noncomputable def ek (p : ℤ × ℤ) : ℝ := (p.2 : ℝ) / 2
/-- `u = ℓ + k`. -/
noncomputable def eu (p : ℤ × ℤ) : ℝ := el p + ek p
/-- `d = ℓ - k`. -/
noncomputable def ed (p : ℤ × ℤ) : ℝ := el p - ek p
/-- `z = ℓ + 1/2`. -/
noncomputable def ez (p : ℤ × ℤ) : ℝ := el p + 1 / 2
/-- `x = ℓ + 1`. -/
noncomputable def ex (p : ℤ × ℤ) : ℝ := el p + 1
/-- `w = k + 1/2`. -/
noncomputable def ew (p : ℤ × ℤ) : ℝ := ek p + 1 / 2

namespace Spins

variable (c : Spins)

/-- The common spin `J`. -/
noncomputable def J : ℝ := (c.S : ℝ) / 2
/-- `H = J + 1`. -/
noncomputable def H : ℝ := c.J + 1
/-- `h = J + 1/2`. -/
noncomputable def h : ℝ := c.J + 1 / 2
/-- `a = j₂ + j₃ + 1`. -/
noncomputable def a : ℝ := ((c.a₂ : ℝ) + c.a₃) / 2 + 1
/-- `m = |j₂ - j₃|`. -/
noncomputable def m : ℝ := |(c.a₂ : ℝ) - c.a₃| / 2
/-- `b = j₄ + j₅ + 1`. -/
noncomputable def b : ℝ := ((c.a₄ : ℝ) + c.a₅) / 2 + 1
/-- `n = |j₄ - j₅|`. -/
noncomputable def n : ℝ := |(c.a₄ : ℝ) - c.a₅| / 2

/-- The retained sites `|d| ≤ J ≤ u` of the rectangle. -/
def sites : Finset (ℤ × ℤ) := gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅

/-- The colour `S`: the sources, `u - J` odd. -/
def src : Finset (ℤ × ℤ) := c.sites.filter fun p => gridColour c.S p = false

/-- The colour `𝒫`: `u - J` even. -/
def tgt : Finset (ℤ × ℤ) := c.sites.filter fun p => gridColour c.S p = true

/-- `f(u) = 2 γ((u - J)/2) γ((u + J + 1)/2)`. -/
noncomputable def fU (u : ℝ) : ℝ := 2 * gam ((u - c.J) / 2) * gam ((u + c.J + 1) / 2)

/-- `g₀(d) = 2 γ((J + d)/2) γ((J - d)/2)`. -/
noncomputable def gD (d : ℝ) : ℝ := 2 * gam ((c.J + d) / 2) * gam ((c.J - d) / 2)

/-- `D² = f(u) g₀(d)`. -/
noncomputable def Dsq (p : ℤ × ℤ) : ℝ := c.fU (eu p) * c.gD (ed p)

/-- `ρ = √((x + w - h)(x + w + h)(x - w + h)(w + h - x + 1))`. -/
noncomputable def rho (p : ℤ × ℤ) : ℝ :=
  √((ex p + ew p - c.h) * (ex p + ew p + c.h) * (ex p - ew p + c.h) * (ew p + c.h - ex p + 1))

/-- The link `x_ℓ` between `(ℓ - 1, k)` and `(ℓ, k)`. -/
noncomputable def linkX (p : ℤ × ℤ) : ℝ := √(linkSq c.a c.m (el p))
/-- The link `y_k` between `(ℓ, k - 1)` and `(ℓ, k)`. -/
noncomputable def linkY (p : ℤ × ℤ) : ℝ := √(linkSq c.b c.n (ek p))

/-- `Z = L_x ⊗ 1 + 1 ⊗ L_y` on functions on the lattice. For a function that vanishes outside the
retained sites this is the operator on the rectangle, extended by zero. -/
noncomputable def Z (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ := linkOp c.linkX c.linkY v p

/-- The weight `W` of the multiplier `(α, β)`, equation (6). -/
noncomputable def W (α β : ℝ → ℝ) (p : ℤ × ℤ) : ℝ :=
  linkSq c.a c.m (el p) * (α (eu p - 1) + β (ed p - 1))
    - linkSq c.a c.m (el p + 1) * (α (eu p + 1) + β (ed p + 1))
    + linkSq c.b c.n (ek p) * (β (ed p + 1) - α (eu p - 1))
    + linkSq c.b c.n (ek p + 1) * (α (eu p + 1) - β (ed p - 1))

/-- The signs at the exterior that make the source multiplier admissible in (7): for half-odd `J`,
`β(J + 1) = 0` and `α ≥ 0`. For integral `J` a source has no exterior output. -/
def SrcSigns (α β : ℝ → ℝ) : Prop := Odd c.S → β (c.J + 1) = 0 ∧ ∀ u, c.J ≤ u → 0 ≤ α u

/-- The signs at the exterior that make a multiplier on `𝒫`, `d ≤ J - 1`, admissible in (7):
`α(J - 1) = β(-J - 1) = 0` and both coefficients nonpositive. -/
def TgtSigns (α β : ℝ → ℝ) : Prop :=
  α (c.J - 1) = 0 ∧ β (-c.J - 1) = 0 ∧ (∀ u, c.J - 1 ≤ u → α u ≤ 0) ∧
    ∀ d, -c.J - 1 ≤ d → d ≤ c.J → β d ≤ 0

/-! #### Section 3: the pairing -/

/-- The pairing (15) for five positive spins with distinct outer spins and spread less than `8H`:
the pairs are `(p, p + m)` and `(p₁, p₀)`. For half-odd `J` the spins `p₁ < p < p + m` are in one
residue class modulo one and `p₀` is in the other; for integral `J` all four are in one class and
`p₁ < p < p + m < p₀`. -/
structure Pairing : Prop where
  S_pos : 1 ≤ c.S
  p₁_pos : 1 ≤ c.a₄
  p₀_pos : 1 ≤ c.a₅
  lt₁ : c.a₄ < c.a₂
  lt₂ : c.a₂ < c.a₃
  mod₁ : c.a₄ % 2 = c.a₂ % 2
  mod₂ : c.a₂ % 2 = c.a₃ % 2
  half_odd : Odd c.S → c.a₅ % 2 ≠ c.a₂ % 2
  integral : Even c.S → c.a₅ % 2 = c.a₂ % 2 ∧ c.a₃ < c.a₅
  spread₁ : c.a₃ < c.a₄ + 8 * (c.S + 2)
  spread₂ : c.a₅ < c.a₄ + 8 * (c.S + 2)
  spread₃ : c.a₃ < c.a₅ + 8 * (c.S + 2)

/-! #### Section 4: the scales, the cut and the profiles -/

/-- The root `U ≥ 1` of `U⁴ - U² = (a² - 1/4)(m² - 1/4)`. -/
noncomputable def root (a m : ℝ) : ℝ :=
  √((1 + √(1 + 4 * ((a ^ 2 - 1 / 4) * (m ^ 2 - 1 / 4)))) / 2)

noncomputable def P : ℝ := root c.a c.m
noncomputable def Q : ℝ := root c.b c.n
/-- `B = 2p + 1 = a - m`. -/
noncomputable def B : ℝ := c.a - c.m
/-- `A = P + 1/2`. -/
noncomputable def A : ℝ := c.P + 1 / 2
/-- `K = H + P + Q`. -/
noncomputable def K : ℝ := c.H + c.P + c.Q
/-- `Δ = a² + m² - b² - n²`. -/
noncomputable def Del : ℝ := c.a ^ 2 + c.m ^ 2 - c.b ^ 2 - c.n ^ 2
/-- `M = Δ - 2P² + 2Q²`. -/
noncomputable def M : ℝ := c.Del - 2 * c.P ^ 2 + 2 * c.Q ^ 2

/-- The lower inputs `𝒯 = {i ∈ 𝒫 : z ≤ P, d ≤ J - 1}`. -/
noncomputable def low : Finset (ℤ × ℤ) :=
  open Classical in c.tgt.filter fun p => ez p ≤ c.P ∧ ed p ≤ c.J - 1

/-- `X = 2(x_{ℓ+1}² - x_ℓ²)`. -/
noncomputable def X (p : ℤ × ℤ) : ℝ := 2 * (linkSq c.a c.m (el p + 1) - linkSq c.a c.m (el p))
/-- `Y = 2(y_{k+1}² - y_k²)`. -/
noncomputable def Y (p : ℤ × ℤ) : ℝ := 2 * (linkSq c.b c.n (ek p + 1) - linkSq c.b c.n (ek p))
/-- `𝒟 = 2(x_ℓ² + x_{ℓ+1}² - y_k² - y_{k+1}²)`. -/
noncomputable def DD (p : ℤ × ℤ) : ℝ :=
  2 * (linkSq c.a c.m (el p) + linkSq c.a c.m (el p + 1)
    - linkSq c.b c.n (ek p) - linkSq c.b c.n (ek p + 1))
/-- `δ = A - x = P - z`. -/
noncomputable def del (p : ℤ × ℤ) : ℝ := c.P - ez p
/-- `X₂ = X - 4δ`. -/
noncomputable def X₂ (p : ℤ × ℤ) : ℝ := c.X p - 4 * c.del p
/-- `Y₂ = Y - 4(Q - w)`. -/
noncomputable def Y₂ (p : ℤ × ℤ) : ℝ := c.Y p - 4 * (c.Q - ew p)

/-! #### Section 5: the source multiplier -/

/-- `Σ = P + Q`. -/
noncomputable def Sig : ℝ := c.P + c.Q
/-- `D₀ = H + Q - P`. -/
noncomputable def D₀ : ℝ := c.H + c.Q - c.P

/-- The slope `τ` of the initial line: `1/2` if `D₀ < 0`, else `1 - ε = 15/16`. -/
noncomputable def tau : ℝ := open Classical in if c.D₀ < 0 then 1 / 2 else 15 / 16

/-- The initial line `L(S') = τ S' + H - (1 + τ) P + (1 - τ) Q`. -/
noncomputable def line (s : ℝ) : ℝ := c.tau * s + c.H - (1 + c.tau) * c.P + (1 - c.tau) * c.Q

/-- The bend `s₀`, the point of `J + 1 + 2ℤ` nearest to `2Σ`. -/
noncomputable def bend : ℝ := c.J + 1 + 2 * (round ((2 * c.Sig - c.J - 1) / 2) : ℤ)

/-- `R = ε sign Δ`. -/
noncomputable def bendR : ℝ := 1 / 16 * (SignType.sign c.Del : ℝ)

/-- The line with the bend: for `Q > P + 2H` it continues from `s₀` on with slope `1 - R`. -/
noncomputable def bentLine (s : ℝ) : ℝ :=
  open Classical in
  if c.P + 2 * c.H < c.Q ∧ c.bend ≤ s then c.line c.bend + (1 - c.bendR) * (s - c.bend)
  else c.line s

/-- The slope `τ_∞` of the last segment. -/
noncomputable def tauInf : ℝ :=
  open Classical in if c.P + 2 * c.H < c.Q then 1 - c.bendR else c.tau

/-- The base coefficient `α(u) = [L(u + 1)]₊`. -/
noncomputable def alpha₀ (u : ℝ) : ℝ := max 0 (c.bentLine (u + 1))
/-- The base coefficient `β(d) = H - d`. -/
noncomputable def beta₀ (d : ℝ) : ℝ := c.H - d

/-- The condition (24) for the simultaneous addition of `B/Q`. -/
def ShiftCond : Prop := c.a = c.b ∧ c.P + 2 * c.H < c.Q ∧ c.h * c.Q ≤ c.B / 128

/-- The addition `B/Q`, or `0`. -/
noncomputable def shift : ℝ := open Classical in if c.ShiftCond then c.B / c.Q else 0

/-- The source coefficient `α₊`. -/
noncomputable def alphaP (u : ℝ) : ℝ := c.alpha₀ u + c.shift
/-- The source coefficient `β₊`. -/
noncomputable def betaP (d : ℝ) : ℝ := c.beta₀ d + c.shift

/-- The base weight, before the addition. -/
noncomputable def W₀ (p : ℤ × ℤ) : ℝ := c.W c.alpha₀ c.beta₀ p
/-- The source weight `W₊`. -/
noncomputable def WP (p : ℤ × ℤ) : ℝ := c.W c.alphaP c.betaP p

/-- `B₊ = (BK/192) √(min{A, h, max(1, n + 1/2, A - h)})`, equation (26). -/
noncomputable def BP : ℝ :=
  c.B * c.K / 192 * √(min c.A (min c.h (max 1 (max (c.n + 1 / 2) (c.A - c.h)))))

/-! #### Sections 4, 6 to 8: the lower side -/

/-- `max_{j ∼ i, j ∈ S} [-w(j)]₊`, zero if `i` has no neighbour in `S`. -/
noncomputable def nbrCost (w : ℤ × ℤ → ℝ) (i : ℤ × ℤ) : ℝ :=
  let t : ℤ × ℤ → ℝ := fun j => if j ∈ c.src then max 0 (-w j) else 0
  max (max (t (i.1 + 2, i.2)) (t (i.1 - 2, i.2))) (max (t (i.1, i.2 + 2)) (t (i.1, i.2 - 2)))

/-- `N_i`, with the addition where it applies. -/
noncomputable def N (i : ℤ × ℤ) : ℝ := c.nbrCost c.WP i
/-- `N_i⁰`, the neighbour cost of the base coefficients. -/
noncomputable def N₀ (i : ℤ × ℤ) : ℝ := c.nbrCost c.W₀ i

end Spins

/-- `b` bounds the sum of the absolute values of the two coefficients at each of the four potential
outputs of `i`. -/
def CoeffBound (α β : ℝ → ℝ) (i : ℤ × ℤ) (b : ℝ) : Prop :=
  |α (eu i + 1)| + |β (ed i + 1)| ≤ b ∧ |α (eu i + 1)| + |β (ed i - 1)| ≤ b ∧
    |α (eu i - 1)| + |β (ed i + 1)| ≤ b ∧ |α (eu i - 1)| + |β (ed i - 1)| ≤ b

namespace Spins

variable (c : Spins)

/-- The test (20) of the lemma on joining the two colours, with the source side `B₊` fixed: there
are a lower multiplier with the exterior signs, coefficient bounds `b_i` and a lower bound `B₋`
of `ρ W₋` on `𝒯` for which both comparisons hold with the constant `C`. -/
def LowerTest (C : ℝ) : Prop :=
  ∃ (α β : ℝ → ℝ) (b : ℤ × ℤ → ℝ) (Bm : ℝ), c.TgtSigns α β ∧ 0 < Bm ∧
    ∀ i ∈ c.low, CoeffBound α β i (b i) ∧ 0 < c.W α β i ∧ Bm ≤ c.rho i * c.W α β i ∧
      c.B ^ 2 * b i ^ 2 / c.rho i ≤ C * Bm * c.W α β i ∧
      c.B ^ 2 * b i ^ 2 * c.N i ≤ C * Bm * c.BP * c.W α β i

/-- `χ = min(A^{1/3}, A/m)`. -/
noncomputable def chi : ℝ := min (c.A ^ (1 / 3 : ℝ)) (c.A / c.m)
/-- `U = min(h, w)`. -/
noncomputable def U (p : ℤ × ℤ) : ℝ := min c.h (ew p)
/-- `V = ((Q - w)²/w)(1 + Q²/w²)`. -/
noncomputable def V (p : ℤ × ℤ) : ℝ := (c.Q - ew p) ^ 2 / ew p * (1 + c.Q ^ 2 / ew p ^ 2)

/-- The hypotheses (30) of the corner lemma on a lower multiplier `(α, β)` with coefficient
bounds `b`. -/
def CornerHyp (α β : ℝ → ℝ) (b : ℤ × ℤ → ℝ) : Prop :=
  c.TgtSigns α β ∧ ∀ i ∈ c.low, CoeffBound α β i (b i) ∧ 6 / 10 ^ 7 * c.B ≤ c.W α β i ∧
    b i ≤ 5 * ex i ∧
    b i ^ 2 * c.N i / (c.K ^ 2 * c.W α β i) ≤ 10 ^ 10 * (1 + c.chi + min c.A c.Q / c.B) ∧
    (ex i ≤ c.A / 2 → c.B / 10 ^ 4 ≤ c.W α β i) ∧
    (ex i ≤ c.A / 8 → c.A ^ 4 / (512 * ex i ^ 3) ≤ c.W α β i)

end Spins

end UniformGap
