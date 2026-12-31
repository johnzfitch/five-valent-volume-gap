/-
The slices `j₁ = 3/2` and `j₁ = 2`: the gap for one order of the legs, for all sums of the first pair.
-/
import VolumeGap.EqualWeightsTail
import VolumeGap.EqualWeightsMidFar
import VolumeGap.EqualWeightsLamTG
import VolumeGap.EqualWeightsLamTZ
import VolumeGap.EqualWeightsLamDG
import VolumeGap.EqualWeightsLamDZ
import VolumeGap.EqualWeightsBoxKernel

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- A bound for the small second factor with `s = 3/2`. -/
lemma tK1_three_le {M2 c : ℝ} (hc : 2 ≤ c) (hM : 0 ≤ M2) : tK1 (3 / 2) M2 c ≤ (c - 1) ^ 2 := by
  unfold tK1
  rw [tE1_three, show c - 1 + 1 = c by ring]
  have h1 : 0 < c - 1 := by linarith
  have h2 : 0 ≤ c / (c - 1) := by positivity
  refine (mul_le_mul_of_nonneg_right (show _ ≤ (c - 3 / 2) ^ 2 by nlinarith) h2).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ h1]
  nlinarith

/-- The diagonal in the middle range, with the constants of the checker. -/
def LamL (s m2 l₀ M2 L1 L2 : ℝ) : Prop := ∀ c n2 N2, l₀ ≤ c → (c + s) ^ 2 ≤ N2 → N2 ≤ n2 →
  tLam s n2 m2 N2 M2 c ≤ 4 * (n2 - N2) * c + L1 * c ^ 2 + L2 * c

/-- The gap in the middle range, second pair with the smaller sum or one larger by `s - 1`. -/
theorem gap_mid (hS : S = 3 ∨ S = 4) {g l₀ l₁ : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607)
    {G G' L1 L2 s s' : ℤ} (hG3 : S = 3 → G = 1141 ∧ G' = 1141 ∧ s = 2 ∧ s' = 3)
    (hG4 : S = 4 → G = 1299 ∧ G' = 866 ∧ s = 0 ∧ s' = 0) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (F : TailFacts (S / 2) (mSq a₂ a₃) l₀ l₁ (mSq a₄ a₅)) (FL : LamL (S / 2) (mSq a₂ a₃) l₀ (mSq a₄ a₅) L1 L2)
    (cA : ∀ B, ColA S a₂ a₃ a₄ a₅ B → l₀ ≤ (B : ℝ) / 2) (cX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → l₁ ≤ (B : ℝ) / 2)
    (cA' : ∀ B, ColA S a₂ a₃ a₄ a₅ B → 1 ≤ (B : ℝ) / 2)
    (cX' : ∀ B, ColX S a₂ a₃ a₄ a₅ B → 2 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ < ((B : ℝ) / 2) ^ 2)
    (hM : (S : ℝ) / 2 = 2 → nL a₄ a₅ = nL a₂ a₃ + S / 2 - 1 → 1 ≤ mSq a₄ a₅)
    (hK : MidOK S G G' L1 L2 s s' (a₂ + a₃ + 2))
    (h : nL a₄ a₅ ≤ nL a₂ a₃ - (2 - S / 2) ∨ nL a₄ a₅ = nL a₂ a₃ + S / 2 - 1) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  obtain ⟨hs1, hs2⟩ := half_ge hS
  obtain ⟨hρ0, hρ1⟩ := rho_bounds hS
  obtain ⟨hg0, hg1, hg2⟩ := scale_mid hS h3 h4 (G0 := G) (G1 := G')
    (fun h => by obtain ⟨h5, h6, -⟩ := hG3 h; rw [h5, h6]; norm_num)
    (fun h => by obtain ⟨h5, h6, -⟩ := hG4 h; rw [h5, h6]; norm_num)
  have hGs : 0 ≤ G ∧ 0 ≤ G' ∧ 0 ≤ s ∧ s ≤ 3 := by rcases hS with h | h <;> [have := hG3 h; have := hG4 h] <;> omega
  have hss : ∀ x : ℝ, 4 ≤ x → (x - s) ^ 2 ≤ x * (x - s') := by
    intro x hx
    rcases hS with h | h
    · obtain ⟨-, -, h5, h6⟩ := hG3 h; rw [h5, h6]; push_cast; nlinarith
    · obtain ⟨-, -, h5, h6⟩ := hG4 h; rw [h5, h6]; push_cast; nlinarith
  have hK1 : ∀ B, ColX S a₂ a₃ a₄ a₅ B → tK1 (S / 2) (mSq a₄ a₅) (B / 2) ≤ ((B : ℝ) / 2 - s / 2) ^ 2 := by
    intro B hB
    rcases hS with h | h
    · obtain ⟨-, -, h5, h6⟩ := hG3 h
      have := tK1_three_le (M2 := mSq a₄ a₅) (cX' B hB).1 (sq_nonneg _)
      rw [h5, h]; push_cast
      norm_num at this ⊢
      exact this
    · obtain ⟨-, -, h5, h6⟩ := hG4 h
      have := F.hC1 _ (cX B hB)
      rw [h5]; push_cast
      simpa using this
  obtain ⟨V0, V1, z, a, K, a', K', a'', K'', k0, k1, k2, ⟨z0, z1⟩, ⟨r1, r2⟩, ⟨r3, r4⟩, ⟨r5, r6⟩, run1, run2, run3⟩ := hK
  have hn2 := nL_two a₂ a₃
  have hn36 : 36 ≤ nL a₂ a₃ := by
    have : (72 : ℝ) ≤ ((a₂ + a₃ + 2 : ℕ) : ℝ) := by exact_mod_cast k0.trans k1
    linarith
  have hn0 : 0 < nL a₂ a₃ := by linarith
  have ρ : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 ≤ 1 - ε * (((S : ℝ) - 1) / (S / 2)) := fun ε e0 e1 => by
    have := mul_le_mul e1 hρ1 hρ0 (by norm_num); linarith
  rcases h with h | h
  · have hz0 : (0 : ℝ) < z := by exact_mod_cast z0
    have hz1 : (z : ℝ) ≤ 16 := by exact_mod_cast z1
    have e0 : (0 : ℝ) < z / (8 * nL a₂ a₃) := by positivity
    have e1 : (z : ℝ) / (8 * nL a₂ a₃) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    refine gap_of_chains hS hg0 e0 (ρ _ e0 e1)
      (first_far hS hg1 hGs.1 hL1 hL2 z0 z1 r1 r2 (by omega) run1 k1 k2 (by linarith) rfl cA' fun B hB =>
        ⟨F.hA0 _ (cA B hB), F.hB0 _ (cA B hB), F.hC0 _ (cA B hB), FL _ _ _ (cA B hB) ?_ ?_⟩)
      (second_far hS hg2 hGs.2.2.1 hGs.2.2.2 hss hGs.2.1 z0 r3 r4 (by omega) run2 k1 k2 h rfl (fun B hB => (cX' B hB).1)
        fun B hB => ⟨F.hA1 _ (cX B hB), F.hB1 _ (cX B hB), F.hE1 _ (cX B hB), hK1 B hB⟩)
    · obtain ⟨b1, -, -, -, b5⟩ := colA_facts hS hB
      rw [nSq_eq]; exact pow_le_pow_left₀ (by linarith) b5 2
    · obtain ⟨b1, -, -, -, b5⟩ := colA_facts hS hB
      rw [nSq_eq, nSq_eq]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · have hM' := fun h1 => hM h1 h
    have e0 : (0 : ℝ) < 1 / (3 * nL a₂ a₃) := by positivity
    have e1 : 1 / (3 * nL a₂ a₃) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    refine gap_of_chains hS hg0 e0 (ρ _ e0 e1)
      (first_near hS hg1 hGs.1 r5 r6 (by omega) run3 k1 k2 h rfl cA' fun B hB =>
        ⟨F.hA0 _ (cA B hB), F.hB0 _ (cA B hB), F.hC0 _ (cA B hB), ?_⟩)
      (second_near hS h3 h4 hn36 rfl cX' fun B hB => ?_)
    · rw [nSq_eq, nSq_eq, h]
      exact F.lamP _ _ hM' (cA B hB) (colA_facts hS hB).2.2.1
    · rw [nSq_eq, nSq_eq, h]
      exact F.vP _ _ hM' (cX B hB) (colX_facts hS hB).2.2.1

end VolumeGap
