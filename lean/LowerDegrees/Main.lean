/-
"The Cost of Lower Degrees in the Five-Spin Problem", Theorem 1.3 (simultaneous extension), Theorem 1.1
(the five-spin bound) and Proposition 8.1 (the constant at gap one).
-/
import LowerDegrees.Layers
import LowerDegrees.SimMain
import LowerDegrees.SpinMain
import VolumeGap.OperatorGrid
import VolumeGap.Permute

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope Polynomial

/-! ### FROZEN statements -/

/-- **Theorem 1.3 (simultaneous extension).** One bounded linear map respects every degree cutoff and the
parity. `g i` is the paper's `g_i`; the identity on the nodes is an identity of polynomials, since both
sides have degree at most `2A`. -/
theorem simultaneous_extension {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, ∀ a b d : ℕ, 1 ≤ a → a < b →
    (b - a) % 2 = 0 → b + 2 * m ≤ d → (d - a) % 2 = 0 → ∀ ν : ℤ → ℚ, VerticalWeight a d ν →
    ∃ g : ℕ → ℝ[X] →ₗ[ℝ] ℝ[X], ∀ f : ℝ[X], f.degree ≤ a →
      (∀ y ∈ nodes a, f.eval (y : ℝ) =
        ∑ i ∈ range (a + 1), orthoOP (nodes b) (rayW b m) i y * (g i f).eval (y : ℝ)) ∧
      (∑ i ∈ range (a + 1), omega m i * ∑ y ∈ nodes a, (ν y : ℝ) * (g i f).eval (y : ℝ) ^ 2 ≤
        K * (b + 1) * ∑ y ∈ nodes a, (rayW b m y * ν y : ℝ) * f.eval (y : ℝ) ^ 2) ∧
      (∀ r i : ℕ, f.degree ≤ r → (i ≤ r → (g i f).degree ≤ (r - i : ℕ)) ∧ (r < i → g i f = 0)) ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → f.comp (-X) = C ε * f → ∀ i, (g i f).comp (-X) = C ((-1) ^ i * ε) * g i f := by
  exact simultaneous_extension' hm

/-- **Theorem 1.1.** `A < B < C ≤ D`, `A ≡ B ≡ C` modulo one, `C - B = m`, and `J` integral or
`J + D ≥ A + B + C`: then `q ≥ c_m J B^{1/4}`. Doubled labels, `S = 2J`. -/
theorem spin_growth {m : ℕ} (hm : 1 ≤ m) : ∃ κ : ℝ, 0 < κ ∧ ∀ S a b d : ℕ, 1 ≤ S → 1 ≤ a → a < b →
    (b - a) % 2 = 0 → b + 2 * m ≤ d → (S % 2 = 0 ∨ a + b + (b + 2 * m) ≤ S + d) →
    GapAtLeast (gridMatrix 2 2 S a b (b + 2 * m) d)
      (κ * ((S : ℝ) / 2) * ((b : ℝ) / 2) ^ ((1 : ℝ) / 4)) := by
  exact spin_growth' hm

/-- **Theorem 1.1** for the four outer spins in any order: `σ` says which of `A, B, C, D` sits at which edge. -/
theorem spin_growth_any_order {m : ℕ} (hm : 1 ≤ m) : ∃ κ : ℝ, 0 < κ ∧ ∀ (S a b d : ℕ) (σ : Equiv.Perm (Fin 4)),
    1 ≤ S → 1 ≤ a → a < b → (b - a) % 2 = 0 → b + 2 * m ≤ d → (S % 2 = 0 ∨ a + b + (b + 2 * m) ≤ S + d) →
    GapAtLeast (gridMatrix 2 2 S (![a, b, b + 2 * m, d] (σ 0)) (![a, b, b + 2 * m, d] (σ 1))
      (![a, b, b + 2 * m, d] (σ 2)) (![a, b, b + 2 * m, d] (σ 3)))
      (κ * ((S : ℝ) / 2) * ((b : ℝ) / 2) ^ ((1 : ℝ) / 4)) := by
  obtain ⟨κ, hκ, h⟩ := spin_growth hm
  exact ⟨κ, hκ, fun S a b d σ h1 h2 h3 h4 h5 h6 =>
    (gap_perm S ![a, b, b + 2 * m, d] σ _).2 (h S a b d h1 h2 h3 h4 h5 h6)⟩

/-- **Proposition 8.1** from the two certificates: `2.471 < ℰ_1 < 2.485`. -/
theorem disk_value (h : DiskCertificates) :
    (2471 / 1000 : ℝ) < diskMin 1 ∧ diskMin 1 < 2485 / 1000 := by
  exact disk_value' h

end LowerDegrees
