/-
"The Other Conserved Quantity" (`uniform_gap/growth/patterns/conserved`, `conserved.tex`), Corollary 6.1: the first correction to the mean of the sum of the logarithms.
-/
import PairingMeasurements.Const
import ConservedQuantity.MeanCorr

namespace ConservedQuantity

open Matrix VolumeGap Set Filter Topology PairingMeasurements ThreePairings

/-- FROZEN. **Corollary 6.1**: for four equal outer spins the limits `U(l)²` of `pairShare` exist, and
`L (⟨D⟩ - ψ((1 + r) / 2))` tends to `∑ U(l)² (log (1 + l) - ψ(1 + l))`. -/
theorem mean_correction {S : ℕ} (hS : 0 < S) (hS2 : Even S) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S 0 0 0 0 i r) :
    ∃ U : ℕ → ℝ, (∀ l, ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ → |pairShare S b l ψ - U l| < ε) ∧
      Summable (fun l : ℕ => U l * (Real.log (1 + l) - psi (1 + l))) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ →
        |bigL 0 b * ((inner ℂ ψ (act (opD (spins S 0 b) (bigL 0 b) 0) ψ)).re - psi ((1 + (r.1 / 2 : ℝ)) / 2)) -
          ∑' l : ℕ, U l * (Real.log (1 + l) - psi (1 + l))| < ε :=
  MeanC.mean_correction hS hS2 hr

/-- FROZEN. For `J = 1` the limits are `U(0)² = 1` and `U(l)² = (2l + 1) / (l (l + 1))`. -/
theorem share_one (i l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ → |pairShare 2 b l ψ - if l = 0 then 1 else (2 * (l : ℝ) + 1) / (l * (l + 1))| < ε :=
  Share.share_one i l hε

/-- FROZEN. The constant for `J = 1`, `1.44529…`. The index is `l = k + 1`. -/
theorem mean_constant : Real.eulerMascheroniConstant + ∑' k : ℕ, (2 * k + 3 : ℝ) / ((k + 1) * (k + 2)) * (Real.log (k + 2) - psi (k + 2)) ∈
    Ioo 1.44529 1.4453 := by
  have w : ∀ k : ℕ, (2 * k + 3 : ℝ) / ((k + 1) * (k + 2)) * (Real.log (k + 2) - psi (k + 2)) = ConstNum.wt (k + 2) * ConstNum.lg (k + 2) := fun k => by
    unfold ConstNum.wt ConstNum.lg psi; congr 2 <;> ring
  simp_rw [w]
  rw [ConstNum.sum_lg.tsum_eq, ConstNum.gamma_eq]
  have h := ConstNum.L1
  have hC := ConstNum.sum_C.2
  constructor <;> linarith [h.1, h.2, hC.1, hC.2]

end ConservedQuantity
