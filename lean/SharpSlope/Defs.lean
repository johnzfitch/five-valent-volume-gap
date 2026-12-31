/-
"The Sharp Slope on Every Fixed-Difference Ray": definitions.

Doubled labels as in `ThreeSpin/Defs.lean`: `a = 2A`, `b = 2B`, `m = C - B`. The grids of nodes are
doubled, so a monic polynomial of degree `i` is `2^i` times the paper's; the ratios used here do not
change when they are divided by the doubled argument.
-/
import ThreeSpin.Defs
import Mathlib.Algebra.Polynomial.Taylor

namespace SharpSlope

open Finset VolumeGap ThreeSpin

/-! ### FROZEN definitions: the vertical ratios of Section 2 and the transfer of Section 3 -/

/-- `R_i^ω(s)/s = M_{i+1}(s) / (s M_i(s))` for the monic orthogonal polynomials of the weight `W` on the
nodes `N`, at the doubled argument `s`. -/
noncomputable def ratioOP (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) (s : ℤ) : ℝ :=
  ((monicOP N W (i + 1) s / (s * monicOP N W i s) : ℚ) : ℝ)

/-- The weight `ν_s` on the smaller grid at the step `k`, `s = B + k`: the binomial weight times the
quadratic factors `(b + 2j)² - y²` with `k < j ≤ m` that are still to be moved. -/
def restWeight (b m a k : ℕ) (y : ℤ) : ℚ :=
  rayZ a y * ∏ j ∈ Ioc k m, (((b : ℚ) + 2 * j) ^ 2 - (y : ℚ) ^ 2)

/-- `a_i = R_i^μ(s)/s` at the step `k`, `s = B + k`, `μ = μ_{s-1}`. -/
noncomputable def stepA (b k i : ℕ) : ℝ := ratioOP (nodes b) (rayW b (k - 1)) i (b + 2 * k)

/-- `b_j = R_j^ν(s)/s` at the step `k`, `ν = ν_s`. -/
noncomputable def stepB (b m a k j : ℕ) : ℝ := ratioOP (nodes a) (restWeight b m a k) j (b + 2 * k)

/-- `p_j(s)/s = 2 R_j(s)/s - 1`, the quantity `Z` of Section 3 at the vertical degree `j`. -/
noncomputable def stepP (b m a k j : ℕ) : ℝ := 2 * stepB b m a k j - 1

noncomputable def stepD (b m a r k i : ℕ) : ℝ := √(stepA b k i * stepB b m a k (r + 1 - i))
noncomputable def stepE (b m a r k i : ℕ) : ℝ :=
  √((1 - stepA b k i) * (1 - stepB b m a k (r + 1 - i)))

/-- The solution `z_i` of `o_i = D_i z_i - E_i z_{i-1}` in (3.2), `z_{-1} = 0`. -/
noncomputable def stepZ (D E o : ℕ → ℝ) : ℕ → ℝ
  | 0 => o 0 / D 0
  | i + 1 => (o (i + 1) + E (i + 1) * stepZ D E o i) / D (i + 1)

/-- The normalised coefficients after `k` transfers: `transfer 0 = (1, 0, 0, …)` and
`n_{i-1} = D_i z_{i-1} - E_i z_i`, `1 ≤ i ≤ r + 1`, `z_{r+1} = 0`. The paper's `e_i` is `√(2B + 1)` times
`transfer … m i`. -/
noncomputable def transfer (b m a r : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i = 0 then 1 else 0
  | k + 1 => fun i =>
      if i ≤ r then
        stepD b m a r (k + 1) (i + 1) *
            stepZ (stepD b m a r (k + 1)) (stepE b m a r (k + 1)) (transfer b m a r k) i -
          if i + 1 ≤ r then stepE b m a r (k + 1) (i + 1) *
            stepZ (stepD b m a r (k + 1)) (stepE b m a r (k + 1)) (transfer b m a r k) (i + 1) else 0
      else 0

/-- `𝒞(b) = ∑_{i ≤ r} (m + i)(m + i + 1) b_i²`. -/
noncomputable def shellCost (m r : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (r + 1), ((m : ℝ) + i) * (m + i + 1) * x i ^ 2

/-- `F_r = ∑_{i ≤ r} e_i P_i Q_{r-i}` on the smaller grid, in orthonormal polynomials, `e_i = √(b + 1) x_i`.
-/
def Represents (b m a r : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ y ∈ nodes a, ((monicOP (nodes a) (fun x => rayW b m x * rayZ a x) r y : ℚ) : ℝ) /
      √((normOP (nodes a) (fun x => rayW b m x * rayZ a x) r : ℚ) : ℝ) =
    ∑ i ∈ range (r + 1), √((b : ℝ) + 1) * x i *
      (((monicOP (nodes b) (rayW b m) i y : ℚ) : ℝ) / √((normOP (nodes b) (rayW b m) i : ℚ) : ℝ)) *
      (((monicOP (nodes a) (rayZ a) (r - i) y : ℚ) : ℝ) / √((normOP (nodes a) (rayZ a) (r - i) : ℚ) : ℝ))

/-! ### FROZEN definitions: the two interval checks of Section 6 -/

/-- `U₈` of Section 4 as a function of `τ = s^{-1/4}`, with `c₀ = 3/20`. -/
noncomputable def firstU (τ : ℝ) : ℝ :=
  let h := τ ^ 4
  let Q := √(3 - 9 * h / 4)
  let d := τ ^ 2 * Q
  let ρ := (1 - d) / (1 + d)
  let R : ℕ → ℝ := fun i => (2 - (i + 1) * h) / (2 + i * h)
  let Pb : ℕ → ℝ := fun i => ∏ j ∈ Icc 1 i, ρ * R j
  let bb : ℕ → ℝ := fun i => 2 * (i + 1) / ((2 * i + 1) * (2 * i + 3)) +
    (i + 1) * h * (3 / 2 - 1 / (2 * (2 * i + 1) * (2 * i + 3))) + (i + 2) * h
  let L : ℕ → ℝ := fun i => 3 / 20 / ((i + 1) * (√(i + 2) + √(i + 1))) + τ / 2 * bb i
  let T := 3 / 20 / 3 + (1 - d) / (8 * √(8 * Q)) +
    τ / 2 * (1 - d) * (1 + (56 * d + 3 * (1 + d)) / (4 * Q ^ 2))
  3 / 20 * √2 + τ * ((1 + 2 * h) / 3 + (d + h)) + ∑ i ∈ Icc 1 8, Pb i * (L i + τ * d) + Pb 8 * T

/-- **The first interval check** of Section 6 (35 intervals in `certificate.py`), as a proposition. -/
def FirstStepCheck : Prop := ∀ τ : ℝ, 0 ≤ τ → τ ≤ 59 / 128 →
  (1 - τ ^ 4 / 2) * firstU τ / (1 + τ ^ 2 * √(3 - 9 * τ ^ 4 / 4)) < 579 / 1000

/-- The scalars of Section 5.1 for the parameters `n = 1/k`, `x = k/u`, `z`. -/
structure LaterScalars where
  (α d J₀ F C₀ K W G g Q L n x v₀ Ai : ℝ)

noncomputable def laterScalars (n x z : ℝ) : LaterScalars :=
  let w := x ^ 2 * z ^ 4
  let α := n * x
  let h := 1 + α
  let d := (1 - n * w / 2) / (2 + α)
  let d' := (1 - n * w / 2) / (2 - α)
  let l := √((1 - n * w) / (1 - n))
  let q := (1 - n) ^ (-(7 : ℝ) / 4) * (1 - n * w) ^ (-(3 : ℝ) / 4)
  let L := (l - 1) / n
  let Q := (q - 1) / n
  let J₀ := l * d / (1 - α * d)
  let C₀ := z / (3 / 20 * √h)
  let A := (z ^ 4 * h + 2 - n - w * (1 - n)) / (2 + α)
  { α := α, d := d, J₀ := J₀, F := L + x * J₀, C₀ := C₀, K := Q * h, W := C₀ * (Q * h)
    G := l / ((1 - α * d) * √h) * (1 / (1 + √h) - (d' - d) / (1 - α * d'))
    g := ((3 - α ^ 2 / 2) * z ^ 4 - 2 + n + w * (1 - n)) / (4 - α ^ 2)
    Q := Q, L := L, n := n, x := x
    v₀ := 1 / 2 * (A + z ^ 2 * √(2 + n - (1 + n / 2) ^ 2 * w)), Ai := x * A }

namespace LaterScalars

open Polynomial

variable (c : LaterScalars)

/-- `R(v) = C₀ P(v) - G`. -/
noncomputable def R : ℝ[X] :=
  C c.C₀ * (X * (C c.Q * (X - C c.n) - 2) - C ((1 - c.α) * c.g) *
    (1 + C (c.n * c.Q / 2) * (1 + C (2 * c.x) * X - C (c.α * c.x * c.g)))) - C c.G
/-- `δ₀(v) = W v² - R(v)`. -/
noncomputable def δ₀ : ℝ[X] := C c.W * X ^ 2 - c.R
noncomputable def D : ℝ[X] := (1 + C c.x * X) ^ 2 * C c.J₀ +
  (1 - C c.x * X) * (X - C (c.n * c.d)) * C c.F + C c.W * (1 + C c.x * X) * X * (X - C (c.n * c.d))
noncomputable def I : ℝ[X] := (X - C (c.n * c.d)) * C c.F + (1 - C c.x * X) * C c.J₀
noncomputable def N : ℝ[X] :=
  c.R * c.D + 4 * X * C (c.F * c.J₀) + C c.W * (X ^ 2 * (1 + C c.x * X)) * c.I
noncomputable def M : ℝ[X] := c.δ₀ * (c.I + C c.W * X * (X - C (c.n * c.d)))
/-- The coefficient `N_j` in increasing powers of `v - v₀`. -/
noncomputable def coef (j : ℕ) : ℝ := (taylor c.v₀ c.N).coeff j

end LaterScalars

/-- **The second interval check** of Section 6 (405 443 boxes in `certificate.py`), as a proposition:
`N₁, …, N₅ ≥ 0`, and `N₀ > 0` or the four inequalities (5.8), for `n = 1/k`, `k ≥ 2`, `0 < x ≤ 1`,
`0 < z ≤ 5/2`, `3w < 2`, `(2 + 43n)w ≤ 2`, `w = x² z⁴`. -/
def LaterStepsCheck : Prop := ∀ (k : ℕ) (x z : ℝ), 2 ≤ k → 0 < x → x ≤ 1 → 0 < z → z ≤ 5 / 2 →
  3 * (x ^ 2 * z ^ 4) < 2 → (2 + 43 * (1 / (k : ℝ))) * (x ^ 2 * z ^ 4) ≤ 2 →
    let c := laterScalars (1 / k) x z
    (∀ j, 1 ≤ j → j ≤ 5 → 0 ≤ c.coef j) ∧
      (0 < c.coef 0 ∨ (0 < c.δ₀.eval c.v₀ ∧ 0 < c.M.eval c.v₀ ∧
        0 < c.coef 0 + c.M.eval c.v₀ * (20 * c.Ai - 19 * c.x * c.v₀ - 1) / 100 ∧
        19 * c.x * c.M.eval c.v₀ / 100 < c.coef 1))

/-- Section 7.3 (the program `small.py`): the finite calculation for the finite-spin region. For the
11 270 triples with `2 ≤ m < 2B`, `B ≤ 21`, `A < B` in one residue class: the first-row test
`(R + 1/4)/(2m + 1) < 16/25` or the polynomial test holds. -/
def SmallTriples : Prop :=
  ∀ a b m : ℕ, 1 ≤ a → a < b → b ≤ 42 → b % 2 = a % 2 → 2 ≤ m → m < b →
    RowTest a b m ∨ 3 ≤ m ∧ ∀ r ≤ a, ∃ t : ℕ → ℚ, ShellTest b m a r fun i => (t i : ℝ)

end SharpSlope
