/-
The patterns with the smallest first level for integral common spin, from the sorted spins.
-/
import PhaseRule.IntegralSorted

namespace PhaseRule.IntegralWinner

open HalfStrip FreeEnd FixedDifferences IntegralLength IntegralCost IntegralSorted Filter Topology

theorem Est.toLength {f : ℝ → ℝ} {s : ℝ} (h : Est f Real.pi s) : HasLength f Real.pi s := hasLength_of_estimate Real.pi_pos h

/-- A pattern with equal positive outer gaps `x` against one with a larger cost or a larger first limit. -/
theorem lt_sorted {u v y z w : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (h1 : y ≤ z) (h2 : z ≤ w) (hJ : (y + z + w) % 2 ≠ 1)
    (h0 : w = 0 → cost u + cost v < 0) (h3 : 1 ≤ y → y + z = w → cost u + cost v < cost y + cost z) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), spinSigma ![0, u, v, u + v] c 0 < spinSigma ![0, y, z, w] c 0 := by
  have h4 := Est.toLength (sorted_int hu huv)
  by_cases hw : w = 0
  · obtain rfl : y = 0 := by omega
    obtain rfl : z = 0 := by omega
    subst hw
    exact h4.lt (Est.toLength zero_int) (by linarith [h0 rfl])
  · by_cases h5 : 1 ≤ y ∧ y + z = w
    · obtain ⟨h5, rfl⟩ := h5
      exact h4.lt (Est.toLength (sorted_int h5 h1)) (by linarith [h3 h5 rfl])
    · exact eventually_lt_of_limit h4.limit (RulesSorted.two_pi_limit h1 h2 hJ h5 hw) (by linarith [Real.pi_pos])

theorem lengths : ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀,
    |Real.pi / spinSigma ![0, 0, 0, 0] c 0 - (len c + 2 - Real.eulerMascheroniConstant)| ≤ C / len c ^ 2 ∧
      |Real.pi / spinSigma ![0, 1, 1, 2] c 0 - (len c + 4 * Real.log 2 - Real.eulerMascheroniConstant)| ≤ C / len c ^ 2 := by
  obtain ⟨C, c₀, hc₀, h1⟩ := zero_int
  obtain ⟨C', c₁, hc₁, h2⟩ := sorted_int (y := 1) (z := 1) le_rfl le_rfl
  refine ⟨max C C', min c₀ c₁, lt_min hc₀ hc₁, fun c hc => ⟨?_, ?_⟩⟩
  · rw [show len c + 2 - Real.eulerMascheroniConstant = len c + (2 - Real.eulerMascheroniConstant) by ring]
    exact (h1 c ⟨hc.1, hc.2.trans_le (min_le_left _ _)⟩).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [show len c + 4 * Real.log 2 - Real.eulerMascheroniConstant = len c + (2 - Real.eulerMascheroniConstant - (cost 1 + cost 1)) by
      rw [cost_one]; ring]
    exact (h2 c ⟨hc.1, hc.2.trans_le (min_le_right _ _)⟩).trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem winner {o : Fin 4 → ℕ} (hJ : ¬HalfOdd o) (ho : ¬SameShape o ![0, 1, 1, 2]) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, spinSigma ![0, 1, 1, 2] c 0 < spinSigma o c 0 := by
  obtain ⟨y, z, w, h1, h2, h3, -, h4⟩ := RulesSorted.exists_sorted o
  have h5 := lt_sorted (u := 1) (v := 1) le_rfl le_rfl h1 h2 (mt h4.2 hJ) (fun _ => by linarith [cost_one_neg]) fun hy hyz => by
    have h6 : ¬(y = 1 ∧ z = 1) := by
      rintro ⟨rfl, rfl⟩
      obtain rfl : w = 2 := by omega
      exact ho h3
    have h7 : 1 < z := by omega
    have h8 := cost_strictMono le_rfl h7
    rcases hy.eq_or_lt with rfl | hy
    · linarith
    · linarith [cost_strictMono le_rfl hy]
  obtain ⟨c₀, hc₀, h6⟩ := Rule.exists_Ioo h5
  exact ⟨c₀, hc₀, fun c hc => by rw [spinSigma_congr h3 hc.1]; exact h6 c hc⟩

theorem fixed {w : ℕ} (hw : 2 ≤ w) : diameter ![0, 1, w - 1, w] = w ∧ ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, ∀ o : Fin 4 → ℕ,
    ¬HalfOdd o → diameter o = w → ¬SameShape o ![0, 1, w - 1, w] → spinSigma ![0, 1, w - 1, w] c 0 < spinSigma o c 0 := by
  refine ⟨RulesSorted.diameter_sorted (by omega) (by omega), ?_⟩
  obtain ⟨c₀, hc₀, h⟩ := uniform (w := w) (P := fun y z c => y ≤ z → (y + z + w) % 2 ≠ 1 → ¬(y = 1 ∧ z = w - 1) →
      spinSigma ![0, 1, w - 1, w] c 0 < spinSigma ![0, y, z, w] c 0) fun y z _ hz => by
    by_cases h : y ≤ z ∧ (y + z + w) % 2 ≠ 1 ∧ ¬(y = 1 ∧ z = w - 1)
    · have h5 := lt_sorted (u := 1) (v := w - 1) le_rfl (by omega) h.1 hz h.2.1 (fun _ => by omega) fun hy hyz => by
        have h6 := cost_end_lt (a := y) (b := z) (by omega) h.1
        rwa [hyz] at h6
      filter_upwards [h5] with c hc _ _ _
      rwa [show 1 + (w - 1) = w by omega] at hc
    · exact Eventually.of_forall fun c h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  refine ⟨c₀, hc₀, fun c hc o hJ hd ho => ?_⟩
  obtain ⟨y, z, w', h1, h2, h3, h3', h4⟩ := RulesSorted.exists_sorted o
  obtain rfl : w' = w := h3'.symm.trans hd
  rw [spinSigma_congr h3 hc.1]
  refine h c hc y z (h1.trans h2) h2 h1 (mt h4.2 hJ) ?_
  rintro ⟨rfl, rfl⟩
  exact ho h3

theorem fixed_one {o : Fin 4 → ℕ} (hJ : ¬HalfOdd o) (h : diameter o = 1) :
    Tendsto (fun c => len c * spinSigma o c 0) (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
  obtain ⟨y, z, w, h1, h2, h3, h3', h4⟩ := RulesSorted.exists_sorted o
  obtain rfl : w = 1 := h3'.symm.trans h
  refine (RulesSorted.two_pi_limit h1 h2 (mt h4.2 hJ) (by omega) one_ne_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [spinSigma_congr h3 hc]

end PhaseRule.IntegralWinner
