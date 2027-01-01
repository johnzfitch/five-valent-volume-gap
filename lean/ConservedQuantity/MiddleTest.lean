/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.3: a joint eigenvector that is close to the wave in the middle has the eigenvalue `r² - p²` of `𝒬`,
up to a small error (`test`).
-/
import ConservedQuantity.MiddlePair

namespace ConservedQuantity.Middle

open Set VolumeGap HalfStrip TwoReflections.Mode Finset

variable {S x y z w : ℕ}

theorem linksQ_comm (p q : gridSite S x y z w) : linksQ S x y z w p q = linksQ S x y z w q p := by
  unfold linksQ
  by_cases h : p = q
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    obtain ⟨⟨a, b⟩, ha⟩ := p
    obtain ⟨⟨c, d⟩, hb⟩ := q
    simp only [Prod.mk.injEq]
    split_ifs <;> first | rfl | omega

/-- The operator is symmetric. -/
theorem act_symm (F G : ℤ × ℤ → ℂ) : ∑ p : gridSite S x y z w, (starRingEnd ℂ) (act S x y z w F p) * G p = ∑ p : gridSite S x y z w, (starRingEnd ℂ) (F p) * act S x y z w G p := by
  have h : ∑ p : gridSite S x y z w, (starRingEnd ℂ) (∑ q : gridSite S x y z w, (linksQ S x y z w p q : ℂ) * F q) * G p =
      ∑ p : gridSite S x y z w, (starRingEnd ℂ) (F p) * ∑ q : gridSite S x y z w, (linksQ S x y z w p q : ℂ) * G q := by
    simp only [map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by rw [linksQ_comm p q]; ring
  have e1 : ∀ p : gridSite S x y z w, (starRingEnd ℂ) (act S x y z w F p) * G p = (8 / scA x y z w ^ 2 : ℝ) * ((starRingEnd ℂ) (∑ q : gridSite S x y z w, (linksQ S x y z w p q : ℂ) * F q) * G p) +
      ((starRingEnd ℂ) (F p) * G p) * (((casR S + (((x : ℝ) - y) / 2) ^ 2 + (((z : ℝ) - w) / 2) ^ 2 - 1 : ℝ) : ℂ) - (8 / scA x y z w ^ 2 : ℝ) * ((casR x + casR y) * (casR z + casR w) / 4 : ℝ)) := fun p => by
    unfold act; simp only [map_add, map_mul, map_sub, Complex.conj_ofReal]; ring
  have e2 : ∀ p : gridSite S x y z w, (starRingEnd ℂ) (F p) * act S x y z w G p = (8 / scA x y z w ^ 2 : ℝ) * ((starRingEnd ℂ) (F p) * ∑ q : gridSite S x y z w, (linksQ S x y z w p q : ℂ) * G q) +
      ((starRingEnd ℂ) (F p) * G p) * (((casR S + (((x : ℝ) - y) / 2) ^ 2 + (((z : ℝ) - w) / 2) ^ 2 - 1 : ℝ) : ℂ) - (8 / scA x y z w ^ 2 : ℝ) * ((casR x + casR y) * (casR z + casR w) / 4 : ℝ)) := fun p => by
    unfold act; ring
  simp only [e1, e2, sum_add_distrib, ← mul_sum, h]

/-- Outside a window the operator does not see a function that vanishes there. -/
theorem act_zero {F : ℤ × ℤ → ℂ} {p : gridSite S x y z w} (h : ∀ q ∈ gridSite S x y z w, |nu q - nu p| ≤ 1 → F q = 0) : act S x y z w F p = 0 := by
  have hx : ∀ q : ℤ × ℤ, |nu q - nu p| ≤ 1 → ext S x y z w F q = 0 := fun q hq => by
    unfold ext; split_ifs with h1
    · exact h q h1 hq
    · rfl
  unfold act
  rw [links_sum, h p p.2 (by simp), hx _ (by unfold nu; push_cast; rw [abs_le]; constructor <;> linarith), hx _ (by unfold nu; push_cast; rw [abs_le]; constructor <;> linarith),
    hx _ (by unfold nu; push_cast; rw [abs_le]; constructor <;> linarith), hx _ (by unfold nu; push_cast; rw [abs_le]; constructor <;> linarith)]
  simp

/-- The estimate for packets, for a pattern of outer spins. -/
theorem packet_pattern (S m dn : ℕ) (lam : ℤ) : ∃ K N₀ : ℝ, 0 ≤ K ∧ 1 ≤ N₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ p : gridSite S x y z w, N₀ ≤ nu p →
    2 * (S / 2 + 5) * (nu p + 1) ≤ scA x y z w → ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (o : ℤ → ℂ) (G W : ℝ),
      (∀ x, HasDerivAt g (g₁ x) x ∧ HasDerivAt g₁ (g₂ x) x ∧ HasDerivAt g₂ (g₃ x) x ∧ ‖g x‖ ≤ G ∧ ‖g₁ x‖ ≤ G ∧ ‖g₂ x‖ ≤ G ∧ ‖g₃ x‖ ≤ G) → (∀ D, ‖o D‖ ≤ W) →
        ‖act S x y z w (pk (lp (1 / 2) g) o) p - (lp (1 / 2) g₂ (nu p) * o (p.1.1 - p.1.2) + lp (1 / 2) g (nu p) * jx2 S o (p.1.1 - p.1.2))‖ ≤
          K * W * G * err (scA x y z w) (nu p) * nu p ^ (-(1 / 2) : ℝ) := by
  obtain ⟨K₁, N₁, k1, n1, h1⟩ := packet_near S m (dn / 2) (lam / 4)
  obtain ⟨K₂, N₂, k2, n2, h2⟩ := packet_near S m (-(dn / 2)) (lam / 4)
  obtain ⟨K₃, N₃, k3, n3, h3⟩ := packet_near S (-m) (dn / 2) (lam / 4)
  obtain ⟨K₄, N₄, k4, n4, h4⟩ := packet_near S (-m) (-(dn / 2)) (lam / 4)
  refine ⟨K₁ + K₂ + K₃ + K₄, N₁ + N₂ + N₃ + N₄, by positivity, by linarith, fun x y z w hp p hN hA g g₁ g₂ g₃ o G W hg ho => ?_⟩
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg 0).2.2.2.1
  have hW : 0 ≤ W := (norm_nonneg _).trans (ho 0)
  have hN0 : 0 < nu p := by linarith
  have hA0 : 0 < scA x y z w := by unfold scA; positivity
  have hE := err_nonneg hA0 hN0
  have hX : 0 ≤ W * G * err (scA x y z w) (nu p) * nu p ^ (-(1 / 2) : ℝ) := by positivity
  obtain ⟨p1, p2, p3⟩ := hp
  have r3 : ((x : ℝ) + y - z - w) / 4 = lam / 4 := by have := congrArg (fun r : ℤ => (r : ℝ)) p3; push_cast at this; linarith
  have fin : ∀ {K T : ℝ}, 0 ≤ K → K ≤ K₁ + K₂ + K₃ + K₄ → T ≤ K * W * G * err (scA x y z w) (nu p) * nu p ^ (-(1 / 2) : ℝ) →
      T ≤ (K₁ + K₂ + K₃ + K₄) * W * G * err (scA x y z w) (nu p) * nu p ^ (-(1 / 2) : ℝ) := fun {K T} h0 h h' => by nlinarith
  rcases (abs_eq (by positivity)).1 p1 with q1 | q1 <;> rcases (abs_eq (by positivity)).1 p2 with q2 | q2
  all_goals
    have r1 := congrArg (fun r : ℤ => (r : ℝ)) q1
    have r2 := congrArg (fun r : ℤ => (r : ℝ)) q2
    push_cast at r1 r2
  · exact fin k1 (by linarith) (h1 x y z w ⟨by linarith, by linarith, r3⟩ p (by linarith) hA g g₁ g₂ g₃ o G W hg ho)
  · exact fin k2 (by linarith) (h2 x y z w ⟨by linarith, by linarith, r3⟩ p (by linarith) hA g g₁ g₂ g₃ o G W hg ho)
  · exact fin k3 (by linarith) (h3 x y z w ⟨by linarith, by linarith, r3⟩ p (by linarith) hA g g₁ g₂ g₃ o G W hg ho)
  · exact fin k4 (by linarith) (h4 x y z w ⟨by linarith, by linarith, r3⟩ p (by linarith) hA g g₁ g₂ g₃ o G W hg ho)

end ConservedQuantity.Middle
