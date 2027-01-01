/-
"Which Wave at Zero?" (`masses.tex`): the source solutions at zero energy at the free left end, as in Lemma 2.1 of
"Which End Is Free?" (`ends.tex`).

Conventions: `n` is given by the natural number `dn = 2n`, an angular frequency `r` by `R = 2r`.
-/
import HalfStrip.Defs

namespace ZeroWaves

open Polynomial

/-- Start with `f` at the index `d₀` and apply the raising steps `u_d = (-∂ + (d - 1/2) tanh) u_{d-1}` for `d = d₀ + 1, …, d₀ + k`. -/
noncomputable def raised (f : ℝ → ℝ) (d₀ : ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k + 1 => fun x => -deriv (raised f d₀ k) x + (d₀ + k + 1 / 2) * Real.tanh x * raised f d₀ k x

/-- `sech^{j + 1/2}`. -/
noncomputable def sechPow (j : ℕ) (x : ℝ) : ℝ := (1 / Real.cosh x) ^ ((j : ℝ) + 1 / 2)

/-- The first factor, `u_m`, for the separation constant `κ = j + 1/2`. -/
noncomputable def uFactor (m j : ℕ) : ℝ → ℝ := raised (sechPow j) (j + 1) (m - 1 - j)

/-- The second factor, `v_n`: from the bound state for integral `n`, from `e^{-κ y}` at the index `1/2` for half-odd `n`. -/
noncomputable def vFactor (dn j : ℕ) : ℝ → ℝ :=
  if Even dn then raised (sechPow j) (j + 1) (dn / 2 - 1 - j) else raised (fun y => Real.exp (-((j : ℝ) + 1 / 2) * y)) (1 / 2) (dn / 2)

/-- `α = -log tanh (s / 2)`. -/
noncomputable def alpha (s : ℝ) : ℝ := -Real.log (Real.tanh (s / 2))

/-- `β = log tan (t / 2)`. -/
noncomputable def beta (t : ℝ) : ℝ := Real.log (Real.tan (t / 2))

/-- The doubled free frequencies at the left end, `𝒜 = {|n - m + 1 + 2 j| : 0 ≤ j < m}`. -/
def freeFreq (m dn : ℕ) : Finset ℕ := (Finset.range m).image fun j : ℕ => ((dn : ℤ) - 2 * m + 2 + 4 * j).natAbs

/-- `P` is the pure source at zero energy with limiting value `e_r = √(2/π) sin (r t)`, `R = 2r`: a combination of the separated products
with this trace at `s = ∞`. -/
def IsSource (m dn R : ℕ) (P : ℝ → ℝ → ℝ) : Prop :=
  (∃ c : ℕ → ℝ, ∀ s t, P s t = ∑ j ∈ Finset.range m, c j * (uFactor m j (alpha s + beta t) * vFactor dn j (alpha s - beta t))) ∧
    ∀ t ∈ Set.Ioo 0 Real.pi, Filter.Tendsto (fun s => P s t) Filter.atTop (nhds (√(2 / Real.pi) * Real.sin (R / 2 * t)))

/-- The exponent `d` of `1 + q²`: `a + b - 1` with `a = 2m - 1`, `b = 2n - 1` for `b > 0`, and `0` for `b = 0`. -/
def expD (m dn : ℕ) : ℕ := if dn = 1 then 0 else 2 * m + dn - 3

/-- The exponent `e` of `1 + q`: `0` for integral `n`, `2a - 1` otherwise. -/
def expE (m dn : ℕ) : ℕ := if Even dn then 0 else 4 * m - 3

/-- The denominator `(1 + q²)^d (1 + q)^e`. -/
noncomputable def den (m dn : ℕ) : ℚ[X] := (1 + X ^ 2) ^ expD m dn * (1 + X) ^ expE m dn

end ZeroWaves
