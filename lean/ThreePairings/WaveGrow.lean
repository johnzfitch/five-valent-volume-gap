/-
"The Three Pairings on One State" (`pairings.tex`), the last corollary: the levels with a large index are large on the scale `M / log M` (`levels_grow`).
-/
import ThreePairings.Levels
import TwoReflections.CountMain
import ThreePairings.WordScale

namespace ThreePairings.Wave

open VolumeGap HalfStrip Filter Topology TwoReflections TwoReflections.Count

theorem levels_grow {S : ℕ} (hS : 0 < S) (d : Fin 4 → ℕ) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (C : ℝ) :
    ∃ N, ∀ᶠ b in atTop, C * (bigM d b / Real.log (bigM d b)) < q S d b N := by
  obtain ⟨m, dn, lam, hp⟩ := exists_isPattern hS d hd
  obtain ⟨π, hπ⟩ := hp.eventually
  obtain ⟨e, he, hm, -⟩ := exists_records (m := m) (lam := lam) hS hp.2.2.1 hp.parity
  obtain ⟨N, hN⟩ := ((tendsto_lead he hm).eventually_ge_atTop (|C| + 2)).exists
  obtain ⟨B₀, h⟩ := Glue.fixed_low_levels hS hp.2.2.1 hp.parity hp.2.2.2.1 N 1 one_pos
  refine ⟨N, ?_⟩
  filter_upwards [hπ B₀, (Word.bigM_tendsto d).eventually_gt_atTop 1] with b ⟨h1, h2, h3, h4⟩ h5
  have h6 := h _ _ _ _ h1 h2
  rw [h3, h4, leadingLevel_eq he hm] at h6
  have hL : 0 < Real.log (bigM d b) := Real.log_pos h5
  have hM : 0 < bigM d b := by linarith
  have h7 := (abs_le.1 h6).1
  have h8 := le_abs_self C
  have h9 : |C| < Real.log (bigM d b) * (q S d b N / (2 * bigM d b)) := by linarith
  have h10 : q S d b N = Real.log (bigM d b) * (q S d b N / (2 * bigM d b)) * (2 * (bigM d b / Real.log (bigM d b))) := by field_simp
  have h11 : 0 < bigM d b / Real.log (bigM d b) := by positivity
  rw [h10]
  nlinarith [abs_nonneg C, mul_lt_mul_of_pos_right h9 h11, mul_nonneg (abs_nonneg C) h11.le, mul_le_mul_of_nonneg_right h8 h11.le]

end ThreePairings.Wave
