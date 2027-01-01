/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Section 6: the slopes `φ_r'(0)` for the first frequency and
the patterns with the smallest level for integral common spin.
-/
import PhaseRule.Main
import FixedDifferences.Spins
import PhaseRule.IntegralWinner
import PhaseRule.Slope

namespace PhaseRule

open HalfStrip FreeEnd FixedDifferences Filter Topology

/-! ### FROZEN definitions -/

/-- `f(0) = 0` and `f(x) = ψ(x / 2) + γ + 1 / x`, display (24). -/
noncomputable def diffCost (x : ℕ) : ℝ := if x = 0 then 0 else (Complex.digamma ((x : ℂ) / 2)).re + Real.eulerMascheroniConstant + 1 / x

/-! ### FROZEN statements -/

/-- Half-odd common spin: `φ'_{1/2}(0) = 4 - 5 log 2 - γ - ∑ H_{D_i - 1/2}`. The differences are `D_i = |d_i|`; twice them are odd. -/
theorem slope_half {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hdn : Odd dn) : slope m dn lam 1 =
    4 - 5 * Real.log 2 - Real.eulerMascheroniConstant - ((harmonic ((2 * m + dn - 1) / 2) : ℝ) + harmonic (((2 * m - dn : ℤ).natAbs - 1) / 2) +
      harmonic ((lam.natAbs - 1) / 2)) :=
  Slope.slope_half hpar hdn

/-- Integral common spin, display (23): `φ'_1(0) = 2 - γ - ∑ f(D_i)`. -/
theorem slope_one {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hdn : Even dn) : slope m dn lam 2 =
    2 - Real.eulerMascheroniConstant - (diffCost (m + dn / 2) + diffCost (m - dn / 2 : ℤ).natAbs + diffCost (lam.natAbs / 2)) :=
  Slope.slope_one hpar hdn

/-- The first values of `f`. -/
theorem diffCost_values : diffCost 1 = 1 - 2 * Real.log 2 ∧ diffCost 2 = 1 / 2 ∧ diffCost 3 = 7 / 3 - 2 * Real.log 2 :=
  Slope.diffCost_values

/-- **Corollary 6.1**, the lengths: `π / σ₁ = L + 2 - γ + O(L⁻²)` for `(B, B, B, B)`, and `L + 4 log 2 - γ + O(L⁻²)` for `(B - 1/2, B, B, B + 1/2)`. -/
theorem integral_lengths : ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀,
    |Real.pi / spinSigma ![0, 0, 0, 0] c 0 - (len c + 2 - Real.eulerMascheroniConstant)| ≤ C / len c ^ 2 ∧
      |Real.pi / spinSigma ![0, 1, 1, 2] c 0 - (len c + 4 * Real.log 2 - Real.eulerMascheroniConstant)| ≤ C / len c ^ 2 := by
  exact IntegralWinner.lengths

/-- **Corollary 6.1**: among the patterns with integral common spin `(B - 1/2, B, B, B + 1/2)` has the smallest level. -/
theorem integral_winner {o : Fin 4 → ℕ} (hJ : ¬HalfOdd o) (ho : ¬SameShape o ![0, 1, 1, 2]) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, spinSigma ![0, 1, 1, 2] c 0 < spinSigma o c 0 := by
  exact IntegralWinner.winner hJ ho

/-- **Corollary 6.1** at a fixed diameter `W = w / 2 ≥ 1`: the pattern whose two outside gaps are `1/2` has the smallest level. -/
theorem integral_diameter {w : ℕ} (hw : 2 ≤ w) : diameter ![0, 1, w - 1, w] = w ∧ ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, ∀ o : Fin 4 → ℕ,
    ¬HalfOdd o → diameter o = w → ¬SameShape o ![0, 1, w - 1, w] → spinSigma ![0, 1, w - 1, w] c 0 < spinSigma o c 0 := by
  exact IntegralWinner.fixed hw

/-- At a diameter below one no pattern with integral common spin has the first limit `π`, except four equal spins. -/
theorem integral_diameter_one {o : Fin 4 → ℕ} (hJ : ¬HalfOdd o) (h : diameter o = 1) :
    Tendsto (fun c => len c * spinSigma o c 0) (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
  exact IntegralWinner.fixed_one hJ h

/-- The remark on `(B - 1/2, B, B, B + 1)`: `φ'_{3/2}(0) - φ'_{1/2}(0) = 16 / 3`. -/
theorem slope_example : slope 0 3 (-1) 3 - slope 0 3 (-1) 1 = 16 / 3 :=
  Slope.slope_example

end PhaseRule
