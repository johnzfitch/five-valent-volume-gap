/-
"The Sharp Slope on Every Fixed-Difference Ray", the extension theorem, Theorem 1.1, its consequence for
the slope of the gap, and Theorem 1.2, without hypotheses: the two interval checks and the calculation for the 11 270 small triples
are checked by the kernel in `ExtFirstCheck.lean`, `LaterCheck.lean` and `SmallTriples.lean`.
-/
import SharpSlope.Main
import SharpSlope.ExtFirstCheck
import SharpSlope.LaterCheck
import SharpSlope.SmallTriples
import VolumeGap.OperatorGrid

namespace SharpSlope

open Matrix Finset Module.End VolumeGap ThreeSpin

/-- **Theorem 1.3 (weighted extension)**, from the two interval checks: `B ≥ 43/2`, `1 ≤ m < 2B`. -/
theorem weighted_extension' {a b m r : ℕ} (ha : 1 ≤ a)
    (hab : a < b) (hpar : a % 2 = b % 2) (hb : 43 ≤ b) (hm : 1 ≤ m) (hmb : m < b) (hr : r ≤ a) :
    ∃ x : ℕ → ℝ, Represents b m a r x ∧
      ((b : ℝ) + 1) * shellCost m r x ≤ ((m : ℝ) * (b + m + 1)) ^ ((5 : ℝ) / 4) * √m :=
  weighted_extension firstStepCheck laterStepsCheck ha hab hpar hb hm hmb hr

/-- **Theorem 1.1.** -/
theorem sharp_slope' {a : Fin 3 → ℕ} (ha : ∀ i, 1 ≤ a i) {M : ℤ} {μ : ℝ} (hμ : IsUzEigenvalue a M μ)
    (h0 : μ ≠ 0) : SharpLevel a M μ :=
  sharp_slope firstStepCheck laterStepsCheck smallTriples ha hμ h0

/-- The slope of the gap along a ray with nonzero levels is at least `4√(10 - 6√2)`. -/
theorem ray_slope' {b c a : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (ha : 1 ≤ a) (hbc : (b + c) % 2 = 0) (M : ℤ)
    (hne : rayMatrix b c a M ≠ 0) (a₅ : ℕ → ℕ) (h5 : ∀ S : ℕ, M ≤ S → (a₅ S : ℤ) = S - M) :
    ∃ σ : ℝ, 4 * √(10 - 6 * √2) ≤ σ ∧
      Filter.Tendsto (fun S : ℕ => qmin (gridMatrix 2 2 S b c a (a₅ S)) / (S / 2)) Filter.atTop
        (nhds σ) :=
  ray_slope firstStepCheck laterStepsCheck smallTriples hb hc ha hbc M hne a₅ h5

/-- **Theorem 1.2 (a finite-spin region).** -/
theorem finite_region' {S a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hS : 1000 * c ≤ S) (hd : 50 * a ^ 2 ≤ d) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (gridMatrix 2 2 S a b c d)) μ) (h0 : μ ≠ 0) :
    8 * slopeNu * ((S : ℝ) / 2) < |μ| ∧
      (¬(a = 1 ∧ b = 2 ∧ c = 2 ∧ (S = d + 1 ∨ d = S + 1)) → 4.93 * ((S : ℝ) / 2) < |μ|) :=
  finite_region firstStepCheck laterStepsCheck smallTriples ha hab hbc hcd hS hd hμ h0

/-- **Theorem 1.2 (a finite-spin region)** for the four outer spins in any order: `o 0 ≤ o 1 ≤ o 2 ≤ o 3` are the
doubled spins `A ≤ B ≤ C ≤ D`, and `σ` says which of them sits at which edge. -/
theorem finite_region_any_order {S : ℕ} {o : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) (ha : 1 ≤ o 0) (hab : o 0 ≤ o 1)
    (hbc : o 1 ≤ o 2) (hcd : o 2 ≤ o 3) (hS : 1000 * o 2 ≤ S) (hd : 50 * o 0 ^ 2 ≤ o 3) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (gridMatrix 2 2 S (o (σ 0)) (o (σ 1)) (o (σ 2)) (o (σ 3)))) μ) (h0 : μ ≠ 0) :
    8 * slopeNu * ((S : ℝ) / 2) < |μ| ∧
      (¬(o 0 = 1 ∧ o 1 = 2 ∧ o 2 = 2 ∧ (S = o 3 + 1 ∨ o 3 = S + 1)) → 4.93 * ((S : ℝ) / 2) < |μ|) :=
  finite_region' ha hab hbc hcd hS hd ((gridMatrix_perm 2 S o σ μ).1 hμ) h0

end SharpSlope
