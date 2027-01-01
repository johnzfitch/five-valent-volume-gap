/-
"Hearing the Spins" (`uniform_gap/hearing/hearing.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
The last sentence of Theorem 1.2, on the expansion in `1/L`, is not stated in Lean.
-/
import HearingSpins.Main
import HearingSpins.Period
import SixCoefficients.Corrections
import SixCoefficients.Main
import SixCoefficients.ZetaThree

namespace Papers.Hearing

section

open HearingSpins
open HalfStrip FixedDifferences FreeEnd PhaseRule Set Filter Topology

/-- **Theorem 1.1** (One level determines the spins): two levels of two patterns are strictly ordered for all small `c`, unless the patterns and the
indices agree. -/
theorem theorem_1_1_strictly_ordered (o o' : Fin 4 → ℕ) (i i' : ℕ) (h : ¬(SameShape o o' ∧ i = i')) :
    ∃ c₀ > (0 : ℝ),
    (∀ c ∈ Ioo 0 c₀, spinSigma o c i < spinSigma o' c i') ∨ ∀ c ∈ Ioo 0 c₀, spinSigma o' c i' < spinSigma o c i :=
  HearingSpins.strictly_ordered o o' i i' h

/-- **Theorem 1.1**: equality along a sequence `c → 0` determines the pattern and the index. -/
theorem theorem_1_1_one_level_determines {o o' : Fin 4 → ℕ} {i i' : ℕ} (h : ∃ᶠ c in 𝓝[>] (0 : ℝ), spinSigma o c i = spinSigma o' c i') :
    SameShape o o' ∧ i = i' :=
  HearingSpins.one_level_determines h

end

section

open SixCoefficients
open HalfStrip FixedDifferences FreeEnd PhaseRule HearingSpins Set Filter Topology
open MainLevel MainShape Asymptotics

/-- **Theorem 1.2** (Six coefficients determine the spins): Each level has such an expansion. -/
theorem theorem_1_2_expansion_exists (o : Fin 4 → ℕ) (i : ℕ) :
    ∃ a d, HasExpansion o i a d :=
  SixCoefficients.expansion_exists o i

/-- **Theorem 1.2**: the leading number and the six coefficients determine the index and the spins up to order, shift and reflection, and for half-odd
common spin also the reflection. The last sentence of the theorem, on the expansion in `1/L`, is not stated in Lean. -/
theorem theorem_1_2_six_coefficients {o o' : Fin 4 → ℕ} {i i' : ℕ} {a : ℝ} {d : Fin 6 → ℝ} (h : HasExpansion o i a d) (h' : HasExpansion o' i' a d) :
    i = i' ∧ (HalfOdd o ↔ HalfOdd o') ∧ (SameShape o o' ∨ ReflectedShape o o') ∧ (HalfOdd o → SameShape o o') :=
  SixCoefficients.six_coefficients h h'

/-- **Theorem 2.1** (The first two corrections): `a / σ = L - C_r + b_r a² / (L - C_r)² + O(L⁻⁴)`, `a = β`, for the record of each level. -/
theorem theorem_2_1_two_corrections {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ q : ℕ → ℕ × ℕ, Function.Injective q ∧ range q = {x | IsRecord dn x} ∧ (∀ i, beta m dn lam (q i) = endLevel m dn lam i) ∧
      ∀ i, ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀,
        |beta m dn lam (q i) / sigma m (dn / 2) lam (Even dn) c i - (len c - firstCorr m dn lam (q i).1 +
          secondCorr m dn lam (q i).1 * beta m dn lam (q i) ^ 2 / (len c - firstCorr m dn lam (q i).1) ^ 2)| ≤ C / len c ^ 4 :=
  SixCoefficients.two_corrections hpar hmn

end

section

open SixCoefficients
open ConservedQuantity PhaseRule Set Filter Topology

variable {m dn : ℕ} {lam : ℤ} {R : ℕ}

/-- **Theorem 2.1**: The Taylor expansion of the phase at zero, in the form `(R / y) φ_r(y / R) = ∑ d_h y^(2h) + O(y^(2N))`. -/
theorem theorem_2_1_phase_expansion (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) (N : ℕ) :
    (fun y : ℝ => R / y * phase (triple m dn lam) (R / 2) (y / R) - ∑ h ∈ Finset.range N, coeffD m dn lam R h * y ^ (2 * h)) =O[𝓝[>] 0]
      fun y => y ^ (2 * N) :=
  SixCoefficients.phase_expansion hpar hR0 hR N

/-- **Theorem 2.1**: The first coefficient is `-C_r`. -/
theorem theorem_2_1_coeffD_zero (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) :
    coeffD m dn lam R 0 = -firstCorr m dn lam R :=
  SixCoefficients.coeffD_zero hpar hR0 hR

/-- **Theorem 2.1**: `24 r² b_r` is a rational number plus `κ ζ(3)`: for integral `r` one has `κ = 13/2 - 3h`, where `h` is the number of `D_i` with
the parity of `r`, and `κ = 50` for half-odd `r`. -/
theorem theorem_2_1_secondCorr_form (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) :
    ∃ q : ℚ, 6 * (R : ℝ) ^ 2 * secondCorr m dn lam R = q +
      (if Even R then 13 / 2 - 3 * (Finset.univ.filter fun i => twoD m dn lam i % 4 = R % 4).card else 50 : ℝ) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 :=
  SixCoefficients.secondCorr_form hpar hR0 hR

/-- **Theorem 2.1**: `b_r` is irrational; in particular it is not zero. -/
theorem theorem_2_1_secondCorr_irrational (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) :
    Irrational (secondCorr m dn lam R) :=
  SixCoefficients.secondCorr_irrational hpar hR0 hR

end

section

open SixCoefficients

/-- **Theorem 2.1**: `ζ(3)` is irrational. This is used for `b_r`, and is proved here as well. -/
theorem theorem_2_1_zeta_three_irrational :
    Irrational (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) :=
  SixCoefficients.zeta_three_irrational

end

section

open SixCoefficients
open ConservedQuantity PhaseRule Set Filter Topology

variable {m dn : ℕ} {lam : ℤ} {R : ℕ}

/-- **Theorem 2.1**: among all patterns, equal numbers `b_r` have equal frequencies. -/
theorem theorem_2_1_frequency_of_secondCorr {m' dn' : ℕ} {lam' : ℤ} {R' : ℕ} (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2)
    (hpar' : (lam' - dn') % 2 = 0) (hR0' : 0 < R') (hR' : R' % 2 = dn' % 2) (h : secondCorr m dn lam R = secondCorr m' dn' lam' R') :
    R = R' :=
  SixCoefficients.frequency_of_secondCorr hpar hR0 hR hpar' hR0' hR' h

end

section

open HearingSpins
open Complex Filter Topology Asymptotics PhaseRule

/-- **Theorem 6.1** (The exact length derivative): `∂_L log R = 2 ∂_κ E` on a branch `E(κ, L)` of `Δ(E, e^(-L)) = 2 cos πκ` with `|exp πiκ| ≠ 1` and
`∂_E Δ ≠ 0`. The ratio exists, is unique and is not zero near the point. -/
theorem theorem_6_1 {m : ℕ} {n lam : ℝ} {κ : ℂ} (hκ : κ.im ≠ 0) {L : ℝ} {E : ℂ → ℝ → ℂ}
    (hE : ContinuousAt (fun q : ℂ × ℝ => E q.1 q.2) (κ, L))
    (htr : ∀ᶠ q : ℂ × ℝ in 𝓝 (κ, L), periodTrace m n lam (Real.exp (-q.2)) (E q.1 q.2) = 2 * cos (Real.pi * q.1))
    (hne : deriv (periodTrace m n lam (Real.exp (-L))) (E κ L) ≠ 0) :
    ∃ (E' : ℂ) (R : ℝ → ℂ), HasDerivAt (fun z => E z L) E' κ ∧ R L ≠ 0 ∧ HasDerivAt R (2 * E' * R L) L ∧
      ∀ᶠ x in 𝓝 L, ∀ y, IsRatio m n lam (Real.exp (-x)) (E κ x) κ y ↔ y = R x :=
  HearingSpins.length_derivative hκ hE htr hne

end

section

open HearingSpins
open HalfStrip FixedDifferences FreeEnd PhaseRule Set Filter Topology

/-- **Theorem 8.1** (The first exponentially small term): the level of a record `q i = (R, j)` is `y + ρ τ [⋯] + O(ρ² L^N)`, with the approximate
level `y = R p` of the phase rule. The numbering of the records is that of `PhaseRule.labelled`. -/
theorem theorem_8_1_first_exponential_term {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ q : ℕ → ℕ × ℕ, Function.Injective q ∧ range q = {x | IsRecord dn x} ∧ (∀ i, beta m dn lam (q i) = endLevel m dn lam i) ∧
      ∀ i, ∃ (N : ℕ) (C c₀ : ℝ), 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀, ∃ p ∈ Ioo (0 : ℝ) 1, IsApprox m dn lam (len c) (q i) ((q i).1 * p) ∧
        |sigma m (dn / 2) lam (Even dn) c i - ((q i).1 * p + c ^ 2 * (tau8 m dn lam / 8) * bracket m dn lam (len c) (q i).1 p)| ≤
          C * c ^ 4 * len c ^ N :=
  HearingSpins.first_exponential_term hpar hmn

/-- **Theorem 8.1**: the bracket is negative at the approximate levels of a record, for all large `L`. -/
theorem theorem_8_1_bracket_neg {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) {q : ℕ × ℕ} (hq : IsRecord dn q) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ p ∈ Ioo (0 : ℝ) 1, IsApprox m dn lam L q (q.1 * p) → bracket m dn lam L q.1 p < 0 :=
  HearingSpins.bracket_neg hpar hq

end

end Papers.Hearing
