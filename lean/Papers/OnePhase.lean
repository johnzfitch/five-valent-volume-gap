/-
"One Phase for the Low Levels" (`uniform_gap/one_phase/one_phase.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
-/
import AngularModes.Main
import FreeEnd.Main
import HarmonicGap.Main
import LevelCrossing.Main
import PhaseRule.Equation
import PhaseRule.Integral
import PhaseRule.Main
import Separation.Branches
import Separation.Main
import ThreeHarmonic.Cubic
import ThreeHarmonic.Main

namespace Papers.OnePhase

section

open PhaseRule
open HalfStrip FreeEnd Set Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-- **Theorem 1.1** (The phase rule): `σ_i(c) = y_i + O(L^N e^{-L})`, `L = log (1 / c²)`. -/
theorem theorem_1_1_phase_rule (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∃ (N : ℕ) (C c₀ : ℝ), 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀,
      |sigma m (dn / 2) lam (Even dn) c i - approxLevel m dn lam (len c) i| ≤ C * len c ^ N * Real.exp (-len c) :=
  PhaseRule.phase_rule hpar hmn i

/-- **Theorem 1.1**: For long strips each record has one approximate level, and different records have different ones. -/
theorem theorem_1_1_approx_unique (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (x : ℝ) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀,
    (∀ q, IsRecord dn q → beta m dn lam q ≤ x → ∃! y, IsApprox m dn lam L q y) ∧
      ∀ q q' y, IsRecord dn q → IsRecord dn q' → beta m dn lam q ≤ x → beta m dn lam q' ≤ x → IsApprox m dn lam L q y →
        IsApprox m dn lam L q' y → q = q' :=
  PhaseRule.approx_unique hpar hmn x

/-- **Theorem 1.1**: the records have a numbering in the order of `β` such that for each `i` the level `σ_i` belongs to the record number `i` for all
small `c`. -/
theorem theorem_1_1_labelled (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ q : ℕ → ℕ × ℕ, Function.Injective q ∧
    range q = {x | IsRecord dn x} ∧ (∀ i, beta m dn lam (q i) = endLevel m dn lam i) ∧ ∀ i, ∃ (N : ℕ) (C c₀ : ℝ), 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀,
      ∃ y, IsApprox m dn lam (len c) (q i) y ∧ |sigma m (dn / 2) lam (Even dn) c i - y| ≤ C * len c ^ N * Real.exp (-len c) :=
  PhaseRule.labelled hpar hmn

/-- **Theorem 1.1**: for long strips the levels up to a fixed index are simple. -/
theorem theorem_1_1_levels_simple (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioo 0 c₀, sigma m (dn / 2) lam (Even dn) c i < sigma m (dn / 2) lam (Even dn) c (i + 1) :=
  PhaseRule.levels_simple hpar hmn i

end

section

open PhaseRule
open Complex Filter Topology HalfStrip

/-- **Theorem 1.1**: two solutions with the multipliers `μ = e^{πiκ}` and `μ⁻¹`, `κ = r + ip`, with the same singular coefficient at the corner
`w = 0` and with growing coefficients whose ratio is real, give the singular value `4 Im E`. -/
theorem theorem_1_1_linear_test {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) {c : ℝ} (hc : 0 < c) {R : ℕ} (hR0 : 0 < R) (hR : R % 2 = dn % 2) {p : ℝ}
    (hp : 0 < p) {E : ℂ} (hE : 0 < E.im) {f g : ℂ → ℂ} (hf : IsSol m (dn / 2) lam (c ^ 2) E f) (hg : IsSol m (dn / 2) lam (c ^ 2) E g)
    (hf1 : HasMultiplier (exp (Real.pi * I * (R / 2 + p * I))) f) (hg1 : HasMultiplier (exp (-(Real.pi * I * (R / 2 + p * I)))) g)
    (hf2 : SingularAt m f 1) (hg2 : SingularAt m g 1) {B B' : ℂ} (hf3 : GrowsLike lam (c ^ 2) f B) (hg3 : GrowsLike lam (c ^ 2) g B')
    (hB : (B * (starRingEnd ℂ) B').im = 0) :
    IsSingular (stripGraph m (dn / 2) lam c (Even dn)) (4 * E.im) :=
  PhaseRule.linear_test hpar hc hR0 hR hp hE hf hg hf1 hg1 hf2 hg2 hf3 hg3 hB

/-- **Theorem 1.1**: for `κ = r + ip`, `x₀ ≤ pL ≤ x₁`, there are such solutions with `E = κ² / 4 + O(ρ L^N)`, continuous in `p`, and the ratio of the
growing coefficients is `e^{κL} Q(κ) (1 + O(ρ L^N))`. The factor `1 + η` is given as `1 + η(p)`. -/
theorem theorem_1_1_connection {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {R : ℕ} (hR0 : 0 < R) (hR : R % 2 = dn % 2)
    {x₀ x₁ : ℝ} (hx : 0 < x₀) :
    ∃ (N : ℕ) (C c₀ : ℝ), 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀, ∃ E η : ℝ → ℂ, ContinuousOn E (Set.Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c)) ∧
      ContinuousOn η (Set.Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c)) ∧
      ∀ p ∈ Set.Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c),
        ‖E p - ((R : ℂ) / 2 + p * I) ^ 2 / 4‖ ≤ C * c ^ 2 * FreeEnd.len c ^ N ∧ ‖η p‖ ≤ C * c ^ 2 * FreeEnd.len c ^ N ∧
        ∃ f g : ℂ → ℂ, IsSol m (dn / 2) lam (c ^ 2) (E p) f ∧ IsSol m (dn / 2) lam (c ^ 2) (E p) g ∧
          HasMultiplier (exp (Real.pi * I * (R / 2 + p * I))) f ∧ HasMultiplier (exp (-(Real.pi * I * (R / 2 + p * I)))) g ∧
          SingularAt m f 1 ∧ SingularAt m g 1 ∧ ∃ B B' : ℂ, B' ≠ 0 ∧ GrowsLike lam (c ^ 2) f B ∧ GrowsLike lam (c ^ 2) g B' ∧
            B / B' = exp (((R : ℂ) / 2 + p * I) * FreeEnd.len c) * bigQ (triple m dn lam) ((R : ℂ) / 2 + p * I) * (1 + η p) :=
  PhaseRule.connection hpar hmn hR0 hR hx

end

section

open Separation
open HalfStrip PhaseRule FreeEnd Complex Filter Topology MeasureTheory

variable {m dn : ℕ} {lam : ℤ}

/-- **Theorem 1.1**: for every `c > 0` the singular space of `σ > 0` is spanned by the pairs that the linear test gives for the ordinary parameters
`E` with `4 Im E = σ`. -/
theorem theorem_1_1_every_wave_separates (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    singularSpace (stripGraph m (dn / 2) lam c (Even dn)) σ = Submodule.span ℝ {q | ∃ E : ℂ, 4 * E.im = σ ∧ IsProductPair m dn lam (c ^ 2) E q} :=
  Separation.every_wave_separates hpar hmn hc hσ

end

section

open ThreeHarmonic
open HalfStrip VolumeGap FreeEnd FixedDifferences Filter Topology

/-- **Corollary 1.2** (All patterns with half-odd common spin): `σ₁(c) = β₁ / L + (β₁ / L²) (5 log 2 - 4 + γ + ∑ H_{d_i}) + O(L⁻³)` for every pattern
with half-odd common spin, where `β₁ = π / 2` if an odd number of the three shifts are nonnegative and `β₁ = π` otherwise. -/
theorem corollary_1_2 {p : Fin 3 → ℕ} {p₀ : ℕ} (hp : IsOdd p p₀) :
    ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀,
    |spinSigma (quad p p₀) c 0 - (lead p p₀ / len c +
      lead p p₀ / len c ^ 2 * (5 * Real.log 2 - 4 + Real.eulerMascheroniConstant + cost p p₀))| ≤ C / len c ^ 3 :=
  ThreeHarmonic.second_term_cubic hp

/-- **Theorem 1.3** (The whole positive spectrum): the same as Theorem 1.1. -/
alias theorem_1_3_every_wave_separates := theorem_1_1_every_wave_separates

end

section

open Separation
open HalfStrip PhaseRule FreeEnd Complex Filter Topology MeasureTheory

variable {m dn : ℕ} {lam : ℤ}

/-- **Theorem 1.3**: the pairs for different `E` are independent. -/
theorem theorem_1_3_products_independent (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) (s : Finset ℂ) (hs : ∀ E ∈ s, 4 * E.im = σ)
    (q : ℂ → H × H) (hq : ∀ E ∈ s, IsProductPair m dn lam (c ^ 2) E (q E)) (h0 : ∑ E ∈ s, q E = 0) :
    ∀ E ∈ s, q E = 0 :=
  Separation.products_independent hpar hmn hc hσ s hs q hq h0

end

section

open Separation
open HalfStrip PhaseRule FreeEnd

variable {m dn : ℕ} {lam : ℤ}

/-- **Theorem 1.3**: second part: the positive levels have global real analytic branches in `L = log (1 / c²)`, one for each record of the phase rule,
with the multiplicities of the singular spaces, and each branch has the phase expansion of its record as `L → ∞`. -/
theorem theorem_1_3_global_branches (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ e : ℕ × ℕ → ℝ → ℝ, (∀ q, IsRecord dn q → AnalyticOnNhd ℝ (e q) Set.univ ∧ ∀ L, 0 < e q L) ∧
      (∀ L σ : ℝ, 0 < σ → {q | IsRecord dn q ∧ e q L = σ}.Finite ∧
        Module.finrank ℝ (singularSpace (stripGraph m (dn / 2) lam (Real.exp (-L / 2)) (Even dn)) σ) = {q | IsRecord dn q ∧ e q L = σ}.ncard) ∧
      ∀ q, IsRecord dn q → ∃ (N : ℕ) (C L₀ : ℝ), ∀ L ≥ L₀, ∃ y, IsApprox m dn lam L q y ∧ |e q L - y| ≤ C * L ^ N * Real.exp (-L) :=
  Separation.global_branches hpar hmn

end

section

open LevelCrossing
open HalfStrip Set Filter Topology

/-- **Theorem 1.4** (The two lowest levels cross): the two lowest levels cross at a length `L*`. The branch `f` (frequency `1/2`) is lowest on the
longer side, the branch `g` (frequency `3/2`) on the shorter side. -/
theorem theorem_1_4 :
    ∃ L ∈ Ioo (11.35253539877367 : ℝ) 11.35253539877368,
    lev 0 L = lev 1 L ∧ lev 0 L ∈ Ioo (0.32192678339705 : ℝ) 0.32192678339706 ∧ 0.479 < lev 2 L ∧
      ∃ (f g : ℝ → ℝ) (f' g' : ℝ), HasDerivAt f f' L ∧ HasDerivAt g g' L ∧ f' ∈ Ioo (-0.036 : ℝ) (-0.029) ∧ g' ∈ Ioo (-0.026 : ℝ) (-0.019) ∧
        (∀ᶠ x in 𝓝[<] L, lev 0 x = g x ∧ lev 1 x = f x ∧ g x < f x) ∧ ∀ᶠ x in 𝓝[>] L, lev 0 x = f x ∧ lev 1 x = g x ∧ f x < g x :=
  LevelCrossing.lowest_levels_cross

end

section

open FreeEnd
open HalfStrip Set Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-- **Theorem 2.1** (The low levels at the logarithmic end): `L σ_i(c)` tends to the number `i` of the list in the theorem. -/
theorem theorem_2_1_low_levels (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    Tendsto (fun c => len c * sigma m (dn / 2) lam (Even dn) c i) (𝓝[>] 0) (𝓝 (endLevel m dn lam i)) :=
  FreeEnd.low_levels hpar hmn i

/-- **Theorem 2.1**: the nullity: the kernel of `ℒ` has the dimension `|𝒜 ∩ ℬ|`, for every `c > 0`. -/
theorem theorem_2_1_nullity (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {c : ℝ} (hc : 0 < c) :
    Module.finrank ℝ (graphKer (stripGraph m (dn / 2) lam c (Even dn))) = {R | leftFree m dn R ∧ rightFree lam R}.ncard :=
  FreeEnd.nullity hpar hmn hc

end

section

open AngularModes
open HalfStrip VolumeGap FreeEnd Filter Topology

/-- **Corollary 2.2**: `L σ_i(c, λ)`, `λ = 2k + 1`, tends to the number `i` of the list. -/
theorem corollary_2_2_low_spectrum (k : ℤ) (i : ℕ) :
    Tendsto (fun c => len c * familySigma ((2 * k + 1 : ℤ) : ℝ) c i) (𝓝[>] 0) (𝓝 (modeLevel k i)) :=
  AngularModes.low_spectrum k i

/-- **Corollary 2.2**: The first limit is `π / 2` for `λ > 0` and `π` for `λ < 0`. -/
theorem corollary_2_2_modeLevel_zero (k : ℤ) :
    modeLevel k 0 = if 0 < 2 * k + 1 then Real.pi / 2 else Real.pi :=
  AngularModes.modeLevel_zero k

end

section

open ThreeHarmonic
open HalfStrip VolumeGap FreeEnd FixedDifferences Filter Topology

/-- **Corollary 11.1**: `(B - 1/2, B, B, B)` has a strictly smaller level than any other pattern, for all small `c`. -/
theorem corollary_11_1_winner {o : Fin 4 → ℕ} (ho : ¬SameShape o ![0, 1, 1, 1]) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, spinSigma ![0, 1, 1, 1] c 0 < spinSigma o c 0 :=
  ThreeHarmonic.winner ho

/-- **Corollary 11.1**: for the finite levels: at equal second smallest spin and equal common spin, on all large grids near such a `c`. The spins are
given in an order with the pattern `(m, n, λ)`. -/
theorem corollary_11_1_winner_grids {m dn : ℕ} {lam : ℤ} (ho : ¬(∃ o : Fin 4 → ℕ, HasPattern m dn lam (o 0) (o 1) (o 2) (o 3) ∧ SameShape o ![0, 1, 1, 1])) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, ∃ δ > (0 : ℝ), ∃ B₀ : ℕ, ∀ S B o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ →
      IsFamily 0 1 1 S B B B (B - 1) → secondSmallest o₂ o₃ o₄ o₅ = B → B₀ ≤ B → |ratio S B B - c| ≤ δ →
        level (gridMatrix 2 2 S B B B (B - 1)) 0 < level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) 0 :=
  ThreeHarmonic.winner_grids ho

end

section

open HarmonicGap
open HalfStrip FreeEnd Filter Topology

/-- **Corollary 11.2**: `L² (σ^(k)(c) - σ^(0)(c)) → (π / 2) H_k`, where `σ^(k)` is the first singular value for `λ = 2k + 1`. -/
theorem corollary_11_2 (k : ℕ) :
    Tendsto (fun c => len c ^ 2 * (familySigma (2 * k + 1) c 0 - familySigma 1 c 0)) (𝓝[>] 0) (𝓝 (Real.pi / 2 * (harmonic k : ℝ))) :=
  HarmonicGap.harmonic_difference k

end

section

open ThreeHarmonic
open HalfStrip VolumeGap FreeEnd FixedDifferences Filter Topology

/-- **Corollary 11.3** (Fixed diameter): for each `D = d / 2 > 0` the pattern `(B - 1/2, B, B + D - 1/2, B + D - 1/2)` has the smallest level among
the patterns with this diameter, with one bound for `c`. -/
theorem corollary_11_3_fixed_diameter {d : ℕ} (hd : 1 ≤ d) :
    diameter ![0, 1, d, d] = d ∧ ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, ∀ o : Fin 4 → ℕ, diameter o = d →
    ¬SameShape o ![0, 1, d, d] → spinSigma ![0, 1, d, d] c 0 < spinSigma o c 0 :=
  ThreeHarmonic.fixed_diameter hd

/-- **Corollary 11.3**: the last sentence: the harmonic cost of this pattern is `H_{2D - 1}`. Its leading number is `π / 2`. -/
theorem corollary_11_3_fixed_diameter_cost {d : ℕ} (hd : 1 ≤ d) :
    ∃ (p : Fin 3 → ℕ) (p₀ : ℕ), IsOdd p p₀ ∧ SameShape (quad p p₀) ![0, 1, d, d] ∧
    lead p p₀ = Real.pi / 2 ∧ cost p p₀ = harmonic (d - 1) :=
  ThreeHarmonic.fixed_diameter_cost hd

/-- **Corollary 11.4** (Reflection): `p ↦ C - p`: the leading terms are `π / 2` and `π`, and the quotient of the larger and the smaller level is
`2 + o(1 / L)`. -/
theorem corollary_11_4 {p p' : Fin 3 → ℕ} {p₀ p₀' : ℕ} (hp : IsOdd p p₀) {C : ℕ} (h : ∀ i, p i + p' i = C) (h0 : p₀ + p₀' = C)
    (h1 : lead p p₀ = Real.pi / 2) :
    lead p' p₀' = Real.pi ∧ cost p' p₀' = cost p p₀ ∧
      Tendsto (fun c => len c * (spinSigma (quad p' p₀') c 0 / spinSigma (quad p p₀) c 0 - 2)) (𝓝[>] 0) (𝓝 0) :=
  ThreeHarmonic.reflection hp h h0 h1

end

section

open PhaseRule
open HalfStrip FreeEnd FixedDifferences Filter Topology

/-- **Corollary 11.5**: the lengths: `π / σ₁ = L + 2 - γ + O(L⁻²)` for `(B, B, B, B)`, and `L + 4 log 2 - γ + O(L⁻²)` for `(B - 1/2, B, B, B + 1/2)`.
-/
theorem corollary_11_5_integral_lengths :
    ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀,
    |Real.pi / spinSigma ![0, 0, 0, 0] c 0 - (len c + 2 - Real.eulerMascheroniConstant)| ≤ C / len c ^ 2 ∧
      |Real.pi / spinSigma ![0, 1, 1, 2] c 0 - (len c + 4 * Real.log 2 - Real.eulerMascheroniConstant)| ≤ C / len c ^ 2 :=
  PhaseRule.integral_lengths

/-- **Corollary 11.5**: among the patterns with integral common spin `(B - 1/2, B, B, B + 1/2)` has the smallest level. -/
theorem corollary_11_5_integral_winner {o : Fin 4 → ℕ} (hJ : ¬HalfOdd o) (ho : ¬SameShape o ![0, 1, 1, 2]) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, spinSigma ![0, 1, 1, 2] c 0 < spinSigma o c 0 :=
  PhaseRule.integral_winner hJ ho

/-- **Corollary 11.5**: at a fixed diameter `W = w / 2 ≥ 1`: the pattern whose two outside gaps are `1/2` has the smallest level. -/
theorem corollary_11_5_integral_diameter {w : ℕ} (hw : 2 ≤ w) :
    diameter ![0, 1, w - 1, w] = w ∧ ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, ∀ o : Fin 4 → ℕ,
    ¬HalfOdd o → diameter o = w → ¬SameShape o ![0, 1, w - 1, w] → spinSigma ![0, 1, w - 1, w] c 0 < spinSigma o c 0 :=
  PhaseRule.integral_diameter hw

/-- **Corollary 11.5**: At a diameter below one no pattern with integral common spin has the first limit `π`, except four equal spins. -/
theorem corollary_11_5_integral_diameter_one {o : Fin 4 → ℕ} (hJ : ¬HalfOdd o) (h : diameter o = 1) :
    Tendsto (fun c => len c * spinSigma o c 0) (𝓝[>] 0) (𝓝 (2 * Real.pi)) :=
  PhaseRule.integral_diameter_one hJ h

end

end Papers.OnePhase
