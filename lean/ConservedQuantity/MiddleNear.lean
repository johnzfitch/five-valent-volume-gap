/-
"The Other Conserved Quantity" (`conserved.tex`), Lemma "The quartic operator in the middle": the estimate `act_near` for the normalised operator `𝒬` on the sites with `N₀ ≤ N ≤ const · A`.
-/
import ConservedQuantity.MiddleAct

namespace ConservedQuantity.Middle

open VolumeGap Set

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- `A = (j₂ + j₃ + j₄ + j₅) / 2 + 1`. -/
noncomputable def scA (a₂ a₃ a₄ a₅ : ℕ) : ℝ := ((a₂ : ℝ) + a₃ + a₄ + a₅) / 4 + 1

/-- `N = (l + c + 1) / 2` for the site `(2l, 2c)`. -/
noncomputable def nu (p : ℤ × ℤ) : ℝ := ((p.1 : ℝ) + p.2 + 2) / 4

/-- The matrix of the normalised operator `𝒬`. -/
noncomputable def act (S a₂ a₃ a₄ a₅ : ℕ) (F : ℤ × ℤ → ℂ) (p : gridSite S a₂ a₃ a₄ a₅) : ℂ :=
  (8 / scA a₂ a₃ a₄ a₅ ^ 2 : ℝ) * (∑ q : gridSite S a₂ a₃ a₄ a₅, (linksQ S a₂ a₃ a₄ a₅ p q : ℂ) * F q - ((casR a₂ + casR a₃) * (casR a₄ + casR a₅) / 4 : ℝ) * F p) +
    (casR S + (((a₂ : ℝ) - a₃) / 2) ^ 2 + (((a₄ : ℝ) - a₅) / 2) ^ 2 - 1 : ℝ) * F p

/-- The outer spins with the differences `m, n` in the pairs and `2h` between the pairs. -/
def IsPat (m n h : ℝ) (a₂ a₃ a₄ a₅ : ℕ) : Prop := ((a₂ : ℝ) - a₃) / 2 = m ∧ ((a₄ : ℝ) - a₅) / 2 = n ∧ ((a₂ : ℝ) + a₃ - a₄ - a₅) / 4 = h

theorem err_succ {A N : ℝ} (hA : 0 < A) (hN : 1 ≤ N) : err A (N + 1) ≤ 16 * err A N := by
  have hN0 : 0 < N := by linarith
  have h1 : 1 / (N + 1) ≤ 1 / N := by gcongr; linarith
  have h2 : (N + 1) / A ≤ 2 * (N / A) := by rw [← mul_div_assoc]; gcongr; linarith
  have h3 : (N + 1) ^ 4 / A ^ 2 ≤ 16 * (N ^ 4 / A ^ 2) := by
    rw [← mul_div_assoc]; gcongr
    calc (N + 1) ^ 4 ≤ (2 * N) ^ 4 := by gcongr; linarith
      _ = _ := by ring
  have h4 : 0 ≤ 1 / N := by positivity
  have h5 : 0 ≤ N / A := by positivity
  unfold err; linarith

theorem pairLink_eq (a b : ℕ) (L : ℝ) : pairLinkSq a b L = lk (((a : ℝ) + b) / 2 + 1) (((a : ℝ) - b) / 2) L := rfl

/-- The links in the variables `N`, `d`. -/
theorem links_near (S : ℕ) (m n h : ℝ) : ∃ K N₀ : ℝ, 0 ≤ K ∧ 1 ≤ N₀ ∧ ∀ a₂ a₃ a₄ a₅ : ℕ, IsPat m n h a₂ a₃ a₄ a₅ → ∀ p : ℤ × ℤ, |((p.1 - p.2 : ℤ) : ℝ) / 2| ≤ (S : ℝ) / 2 + 2 → N₀ ≤ nu p →
    2 * (S / 2 + 5) * nu p ≤ scA a₂ a₃ a₄ a₅ →
    |8 / scA a₂ a₃ a₄ a₅ ^ 2 * linkSame S a₂ a₃ a₄ a₅ p - (nu p ^ 2 - nu p + beta m n (casR S))| ≤ K * err (scA a₂ a₃ a₄ a₅) (nu p) ∧
      |8 / scA a₂ a₃ a₄ a₅ ^ 2 * linkOpp S a₂ a₃ a₄ a₅ p - 1 / 4 * jl S (p.1 - p.2)| ≤ K * err (scA a₂ a₃ a₄ a₅) (nu p) ∧
        |8 / scA a₂ a₃ a₄ a₅ ^ 2 * (diagQ a₂ a₃ a₄ a₅ p - (casR a₂ + casR a₃) * (casR a₄ + casR a₅) / 4) + (casR S + m ^ 2 + n ^ 2 - 1) -
          (-2 * nu p ^ 2 + 1 / 2 - 1 / 2 * (((p.1 - p.2 : ℤ) : ℝ) / 2) ^ 2 + casR S + m ^ 2 + n ^ 2 - 1)| ≤ K * err (scA a₂ a₃ a₄ a₅) (nu p) := by
  have hJ : (0 : ℝ) ≤ S / 2 + 2 := by positivity
  obtain ⟨K₁, N₁, hK₁, h1⟩ := radial_near hJ m n (casR S) h
  obtain ⟨K₂, N₂, hK₂, h2⟩ := opposite_near hJ m n h
  obtain ⟨K₃, N₃, hK₃, h3⟩ := diag_near hJ m n (casR S) h
  refine ⟨K₁ + K₂ * (S + 4) ^ 2 + K₃, max 1 (max N₁ (max N₂ N₃)), by positivity, le_max_left _ _, fun a₂ a₃ a₄ a₅ hp p hd hN hA => ?_⟩
  obtain ⟨p1, p2, p3⟩ := hp
  have hN1 : 1 ≤ nu p := (le_max_left _ _).trans hN
  have hN' := (le_max_right _ _).trans hN
  have m1 := (le_max_left _ _).trans hN'
  have m2 := (le_max_left _ _).trans ((le_max_right _ _).trans hN')
  have m3 := (le_max_right _ _).trans ((le_max_right _ _).trans hN')
  set A := scA a₂ a₃ a₄ a₅ with hAd
  set N := nu p with hNd
  set d : ℝ := ((p.1 - p.2 : ℤ) : ℝ) / 2 with hdd
  have hA' : 2 * (3 + (S / 2 + 2)) * N ≤ A := by linarith
  have hA0 : 0 < A := by rw [hAd]; unfold scA; positivity
  have he := err_nonneg hA0 (by linarith : 0 < N)
  have x1 : (p.1 : ℝ) / 2 = N - 1 / 2 + d / 2 := by rw [hNd, hdd]; unfold nu; push_cast; ring
  have y1 : (p.2 : ℝ) / 2 = N - 1 / 2 - d / 2 := by rw [hNd, hdd]; unfold nu; push_cast; ring
  have y2 : (p.2 : ℝ) / 2 + 1 = N + 1 / 2 - d / 2 := by rw [y1]; ring
  have v1 : ((p.1 : ℝ) + p.2) / 2 = 2 * N - 1 := by rw [hNd]; unfold nu; ring
  have d1 : ((p.1 : ℝ) - p.2) / 2 = d := by rw [hdd]; push_cast; ring
  have aa : ((a₂ : ℝ) + a₃) / 2 + 1 = A + h := by rw [hAd, ← p3]; unfold scA; ring
  have bb : ((a₄ : ℝ) + a₅) / 2 + 1 = A - h := by rw [hAd, ← p3]; unfold scA; ring
  have w1 : 0 ≤ K₁ * err A N := by positivity
  have w2 : 0 ≤ K₂ * (S + 4) ^ 2 * err A N := by positivity
  have w3 : 0 ≤ K₃ * err A N := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) ((h1 A N d m1 hA' hd).trans (by linarith))
    congr 2
    unfold linkSame
    rw [pairLink_eq, pairLink_eq, aa, bb, p1, p2, x1, y1, v1]; ring
  · have h4 := h2 A N d m2 hA' hd
    have hj0 : 0 ≤ jl S (p.1 - p.2) := Real.sqrt_nonneg _
    have hj := jl_le (S := S) (D := p.1 - p.2) hd
    have e1 : 8 / A ^ 2 * linkOpp S a₂ a₃ a₄ a₅ p - 1 / 4 * jl S (p.1 - p.2) =
        (√(lk (A + h) m (N - 1 / 2 + d / 2)) * √(lk (A - h) n (N + 1 / 2 - d / 2)) / A ^ 2 - 1 / 4) * jl S (p.1 - p.2) := by
      unfold linkOpp jl gG
      rw [pairLink_eq, pairLink_eq, aa, bb, p1, p2, x1, y2, d1, ← hdd]
      rw [show (casR S - (d - 1) * (d - 2)) = casR S - (d - 1) * (d - 1 - 1) by ring]; ring
    rw [e1, abs_mul, abs_of_nonneg hj0]
    calc _ ≤ K₂ * err A N * (S + 4) ^ 2 := by gcongr
      _ ≤ _ := by linarith
  · have hSa : casR a₂ + casR a₃ = ((A + h) ^ 2 + m ^ 2 - 1) / 2 := by rw [← aa, ← p1]; unfold casR; ring
    have hSb : casR a₄ + casR a₅ = ((A - h) ^ 2 + n ^ 2 - 1) / 2 := by rw [← bb, ← p2]; unfold casR; ring
    have h4 := h3 A N d _ _ m3 hA' hd hSa hSb
    refine le_trans (le_of_eq ?_) (h4.trans (by linarith))
    unfold diagQ
    rw [x1, y1]

end ConservedQuantity.Middle
