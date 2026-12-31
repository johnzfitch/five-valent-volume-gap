/-
"The Volume Gap at Five-Valent Vertices", Lemma G.1 (structural stability, `appF_bounded.tex`): the grid in
the coordinates `(b, γ)`, `c = s + γ`, for three bounded legs `j₂, j₃, j₄` and a fixed `M₀ = j₁ - j₅`.
The final statement is in `Remaining.lean`.

All labels are doubled: `q = (2b, 2γ)`, `S = 2s`, `D = 2 M₀ = S - a₅`.
-/
import VolumeGap.Grid

namespace VolumeGap

open Finset

/-- The sites `(2b, 2γ)` of Lemma G.1: `b ∈ [|j₂ - j₃|, j₂ + j₃]` and `γ ∈ [-M₀ - j₄, j₄ - M₀]` in integer
steps, `|γ| ≤ b`, and `b + γ` an integer. The set does not depend on `s`; `D = 2 M₀`. -/
def stableSite (a₂ a₃ a₄ : ℕ) (D : ℤ) : Finset (ℤ × ℤ) :=
  (Icc (0 : ℤ) (a₂ + a₃) ×ˢ Icc (-D - a₄) (a₄ - D)).filter fun q =>
    ((a₂ : ℤ) - a₃ ≤ q.1 ∧ (a₃ : ℤ) - a₂ ≤ q.1 ∧ (q.1 - a₂ - a₃) % 2 = 0) ∧
      (q.2 + D - a₄) % 2 = 0 ∧ |q.2| ≤ q.1 ∧ (q.1 + q.2) % 2 = 0

/-- `k_D = (j₄ + 1 - M₀ - γ)(γ + M₀ + j₄)(b - γ + 1)(b + γ)`. -/
def stableK (j₄ M₀ b γ : ℝ) : ℝ := (j₄ + 1 - M₀ - γ) * (γ + M₀ + j₄) * (b - γ + 1) * (b + γ)

/-- `𝒩(s) = (2s + j₄ + 1 - M₀ + γ)(2s + γ - M₀ - j₄)(2s + γ - b)(2s + b + γ + 1)`. -/
def stableN (j₄ M₀ b γ s : ℝ) : ℝ :=
  (2 * s + j₄ + 1 - M₀ + γ) * (2 * s + γ - M₀ - j₄) * (2 * s + γ - b) * (2 * s + b + γ + 1)

variable {S a₂ a₃ a₄ a₅ : ℕ} {D : ℤ}

lemma mem_stableSite {q : ℤ × ℤ} : q ∈ stableSite a₂ a₃ a₄ D ↔
    ((a₂ : ℤ) - a₃ ≤ q.1 ∧ (a₃ : ℤ) - a₂ ≤ q.1 ∧ q.1 ≤ a₂ + a₃ ∧ (q.1 - a₂ - a₃) % 2 = 0) ∧
      (-D - a₄ ≤ q.2 ∧ q.2 ≤ a₄ - D ∧ (q.2 + D - a₄) % 2 = 0) ∧
      -q.1 ≤ q.2 ∧ q.2 ≤ q.1 ∧ (q.1 + q.2) % 2 = 0 := by
  unfold stableSite
  rw [mem_filter, mem_product, mem_Icc, mem_Icc, abs_le]
  omega

lemma stable_shift (hD : (S : ℤ) = a₅ + D) (h1 : D + a₄ ≤ S) (h2 : (a₂ : ℤ) + a₃ + D + a₄ ≤ 2 * S)
    {q : ℤ × ℤ} : (q.1, (S : ℤ) + q.2) ∈ gridSite S a₂ a₃ a₄ a₅ ↔ q ∈ stableSite a₂ a₃ a₄ D := by
  rw [mem_gridSite, mem_stableSite]
  dsimp only
  omega

/-- The two links of `T` that arrive at a site `(b, s + γ)`. -/
lemma stable_links (hD : (S : ℤ) = a₅ + D) (h1 : D + a₄ ≤ S) (h2 : (a₂ : ℤ) + a₃ + D + a₄ ≤ 2 * S)
    {B g : ℤ} (hq : (B, g) ∈ stableSite a₂ a₃ a₄ D) (hg : |g| + 2 ≤ S) :
    gridX S a₂ a₃ (B, S + g) = √(pairLinkSq a₂ a₃ (B / 2)) * √(((B : ℝ) / 2) ^ 2 - ((g : ℝ) / 2) ^ 2) *
        √((2 * ((S : ℝ) / 2) + 1 + g / 2) ^ 2 - ((B : ℝ) / 2) ^ 2) ∧
    gridD S a₄ a₅ (B, S + g) = √(stableK (a₄ / 2) (D / 2) (B / 2) (g / 2)) *
        √(stableN (a₄ / 2) (D / 2) (B / 2) (g / 2) (S / 2) / (4 * ((S : ℝ) / 2 + g / 2) ^ 2 - 1)) ∧
    0 < 4 * ((S : ℝ) / 2 + g / 2) ^ 2 - 1 := by
  have hs := (mem_gridSite.1 ((stable_shift hD h1 h2).2 hq))
  have ht := mem_stableSite.1 hq
  dsimp only at hs ht
  have hg' := abs_le.1 (show |g| ≤ S - 2 by omega)
  have r1 : -(B : ℝ) ≤ g := by exact_mod_cast ht.2.2.1
  have r2 : (g : ℝ) ≤ B := by exact_mod_cast ht.2.2.2.1
  have r3 : (2 : ℝ) ≤ S + g := by exact_mod_cast (by omega : (2 : ℤ) ≤ S + g)
  have r4 : (B : ℝ) ≤ 2 * S + g := by exact_mod_cast (by omega : B ≤ 2 * (S : ℤ) + g)
  have r5 : (a₅ : ℝ) = S - D := by
    have : (S : ℝ) = a₅ + D := by exact_mod_cast hD
    linarith
  have r6 : -(D : ℝ) - a₄ ≤ g := by exact_mod_cast ht.2.1.1
  have r7 : (g : ℝ) ≤ a₄ - D := by exact_mod_cast ht.2.1.2.1
  have r8 : (D : ℝ) + a₄ ≤ S := by exact_mod_cast h1
  have r0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have den : 0 < 4 * ((S : ℝ) / 2 + g / 2) ^ 2 - 1 := by nlinarith
  have n1 : 0 ≤ ((B : ℝ) / 2) ^ 2 - ((g : ℝ) / 2) ^ 2 := by nlinarith
  have hS2 : (2 : ℝ) ≤ S := by exact_mod_cast (by have := abs_nonneg g; omega : (2 : ℤ) ≤ S)
  have kD : 0 ≤ stableK (a₄ / 2) (D / 2) (B / 2) (g / 2) := by
    unfold stableK
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  refine ⟨?_, ?_, den⟩
  · unfold gridX
    rw [mul_assoc, ← Real.sqrt_mul n1]
    congr 2
    unfold gridF gridG; push_cast; ring
  · have hP := pairLinkSq_nonneg (a := a₄) (b := a₅) (B := S + g) (by omega) (by omega) (by omega)
    push_cast at hP
    unfold gridD
    rw [← Real.sqrt_mul kD]
    dsimp only
    push_cast
    rw [← Real.sqrt_mul hP]
    congr 1
    have e : 4 * (((S : ℝ) + g) / 2) ^ 2 - 1 = 4 * ((S : ℝ) / 2 + g / 2) ^ 2 - 1 := by ring
    unfold pairLinkSq
    rw [e, r5, div_mul_eq_mul_div, ← mul_div_assoc]
    congr 1
    unfold stableK stableN gridF gridG
    ring

end VolumeGap
