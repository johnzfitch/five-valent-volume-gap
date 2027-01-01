/-
The patterns with the smallest first level, from the sorted spins `0 ≤ y ≤ z ≤ w`: the cost is at least the harmonic number of `w - 1`, with
equality only for `y = 1`, `z = w`.
-/
import PhaseRule.IntegralSorted

namespace ThreeHarmonic.MainSorted

open HalfStrip FreeEnd FixedDifferences PhaseRule PhaseRule.IntegralLength PhaseRule.IntegralSorted Filter Topology

theorem harmonic_nonneg (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact_mod_cast (harmonic_pos h.ne').le

theorem harmonic_pos_real {n : ℕ} (h : 1 ≤ n) : (0 : ℝ) < harmonic n := by
  exact_mod_cast harmonic_pos (show n ≠ 0 by omega)

theorem harmonic_add_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : (harmonic (a + b) : ℝ) < harmonic a + harmonic b := by
  have h0 : (0 : ℝ) < b := by exact_mod_cast hb
  induction a, ha using Nat.le_induction with
  | base =>
    rw [show 1 + b = b + 1 by ring, harmonic_succ, harmonic_succ 0]
    push_cast
    have : ((b : ℝ) + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    simp
    linarith
  | succ a ha ih =>
    rw [show a + 1 + b = a + b + 1 by ring, harmonic_succ, harmonic_succ a]
    push_cast
    have : ((a : ℝ) + b + 1)⁻¹ < ((a : ℝ) + 1)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
    linarith

/-- The cost of the sorted list. -/
noncomputable def sortedCost (y z w : ℕ) : ℝ :=
  (harmonic ((y + z - w - 1) / 2) : ℝ) + harmonic ((y + w - z - 1) / 2) + harmonic ((w + z - y - 1) / 2)

theorem cost_gt {y z w : ℕ} (h1 : y ≤ z) (h2 : z ≤ w) (hJ : (y + z + w) % 2 = 1) (h : w - z < y) (h3 : ¬(y = 1 ∧ z = w)) :
    (harmonic (w - 1) : ℝ) < sortedCost y z w := by
  have h4 := harmonic_add_lt (a := (y + w - z - 1) / 2) (b := (w + z - y - 1) / 2) (by omega) (by omega)
  rw [show (y + w - z - 1) / 2 + (w + z - y - 1) / 2 = w - 1 by omega] at h4
  have h5 := harmonic_nonneg ((y + z - w - 1) / 2)
  rw [sortedCost]
  linarith

theorem cost_min {d : ℕ} (hd : 1 ≤ d) : sortedCost 1 d d = harmonic (d - 1) := by
  rw [sortedCost, show (1 + d - d - 1) / 2 = 0 by omega, show (d + d - 1 - 1) / 2 = d - 1 by omega]
  simp

/-- The pattern `(0, 1, d, d)` against one with a larger cost or a larger first limit. -/
theorem lt_sorted {d y z w : ℕ} (hd : 1 ≤ d) (h1 : y ≤ z) (h2 : z ≤ w)
    (h : (y + z + w) % 2 = 1 → w - z < y → (harmonic (d - 1) : ℝ) < sortedCost y z w) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), spinSigma ![0, 1, d, d] c 0 < spinSigma ![0, y, z, w] c 0 := by
  have h3 := sorted_half (y := 1) hd le_rfl (by omega) (by omega)
  change HasLength _ _ (base - sortedCost 1 d d) at h3
  rw [cost_min hd] at h3
  by_cases h4 : (y + z + w) % 2 = 1 ∧ w - z < y
  · have h5 := sorted_half h1 h2 h4.1 h4.2
    change HasLength _ _ (base - sortedCost y z w) at h5
    exact h3.lt h5 (by linarith [h h4.1 h4.2])
  · obtain ⟨a, ha, h5⟩ := RulesSorted.pi_limit h1 h2 (by omega)
    exact eventually_lt_of_limit h3.limit h5 (by linarith [Real.pi_pos])

theorem winner_eventually {o : Fin 4 → ℕ} (ho : ¬SameShape o ![0, 1, 1, 1]) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), spinSigma ![0, 1, 1, 1] c 0 < spinSigma o c 0 := by
  obtain ⟨y, z, w, h1, h2, h3, -, -⟩ := RulesSorted.exists_sorted o
  have h4 := lt_sorted (d := 1) le_rfl h1 h2 fun hJ h => by
    rw [Nat.sub_self, harmonic_zero, Rat.cast_zero]
    by_cases h5 : y = 1 ∧ z = w
    · obtain ⟨rfl, rfl⟩ := h5
      have h6 : z ≠ 1 := by rintro rfl; exact ho h3
      rw [cost_min (by omega)]
      exact harmonic_pos_real (by omega)
    · exact (harmonic_nonneg _).trans_lt (cost_gt h1 h2 hJ h h5)
  filter_upwards [h4, self_mem_nhdsWithin] with c hc hc0
  rwa [spinSigma_congr h3 hc0]

theorem fixed {d : ℕ} (hd : 1 ≤ d) : diameter ![0, 1, d, d] = d ∧ ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, ∀ o : Fin 4 → ℕ, diameter o = d →
    ¬SameShape o ![0, 1, d, d] → spinSigma ![0, 1, d, d] c 0 < spinSigma o c 0 := by
  refine ⟨RulesSorted.diameter_sorted hd le_rfl, ?_⟩
  obtain ⟨c₀, hc₀, h⟩ := uniform (w := d) (P := fun y z c => y ≤ z → ¬(y = 1 ∧ z = d) →
      spinSigma ![0, 1, d, d] c 0 < spinSigma ![0, y, z, d] c 0) fun y z _ hz => by
    by_cases h : y ≤ z ∧ ¬(y = 1 ∧ z = d)
    · filter_upwards [lt_sorted hd h.1 hz fun hJ h' => cost_gt h.1 hz hJ h' h.2] with c hc _ _
      exact hc
    · exact Eventually.of_forall fun c h1 h2 => absurd ⟨h1, h2⟩ h
  refine ⟨c₀, hc₀, fun c hc o hd' ho => ?_⟩
  obtain ⟨y, z, w, h1, h2, h3, h3', -⟩ := RulesSorted.exists_sorted o
  obtain rfl : w = d := h3'.symm.trans hd'
  rw [spinSigma_congr h3 hc.1]
  refine h c hc y z (h1.trans h2) h2 h1 ?_
  rintro ⟨rfl, rfl⟩
  exact ho h3

end ThreeHarmonic.MainSorted
