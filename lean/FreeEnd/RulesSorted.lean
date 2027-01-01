/-
Every four spins have the shape of a sorted list `0 ≤ y ≤ z ≤ w`, where `w` is the diameter; and the first limits for these lists.
-/
import FreeEnd.Rules

namespace FreeEnd.RulesSorted

open HalfStrip FixedDifferences Filter Topology

theorem exists_sorted (o : Fin 4 → ℕ) : ∃ y z w : ℕ, y ≤ z ∧ z ≤ w ∧ SameShape o ![0, y, z, w] ∧ diameter o = w ∧
    (HalfOdd o ↔ (y + z + w) % 2 = 1) := by
  have hm : Monotone (o ∘ Tuple.sort o) := Tuple.monotone_sort o
  set σ := Tuple.sort o
  have h1 : o (σ 0) ≤ o (σ 1) := hm (by decide)
  have h2 : o (σ 1) ≤ o (σ 2) := hm (by decide)
  have h3 : o (σ 2) ≤ o (σ 3) := hm (by decide)
  refine ⟨o (σ 1) - o (σ 0), o (σ 2) - o (σ 0), o (σ 3) - o (σ 0), by omega, by omega, ⟨o (σ 0), σ, fun r => ?_⟩, ?_, ?_⟩
  · fin_cases r <;> simp <;> omega
  · have h4 : Finset.univ.sup' Finset.univ_nonempty o = o (σ 3) := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (Finset.le_sup' o (Finset.mem_univ _))
      have := hm (Fin.le_last (σ.symm i))
      simpa using this
    have h5 : Finset.univ.inf' Finset.univ_nonempty o = o (σ 0) := by
      refine le_antisymm (Finset.inf'_le o (Finset.mem_univ _)) (Finset.le_inf' _ _ fun i _ => ?_)
      have := hm (Fin.zero_le (σ.symm i))
      simpa using this
    rw [diameter, h4, h5]
  · have h6 := Equiv.sum_comp σ o
    rw [HalfOdd, ← h6, Fin.sum_univ_four]
    omega

theorem halfOdd_sorted {y z w : ℕ} : HalfOdd ![0, y, z, w] ↔ (y + z + w) % 2 = 1 := by
  simp [HalfOdd, Fin.sum_univ_four]

theorem diameter_sorted {y z w : ℕ} (h1 : y ≤ z) (h2 : z ≤ w) : diameter ![0, y, z, w] = w := by
  have h4 : Finset.univ.sup' Finset.univ_nonempty ![0, y, z, w] = w := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (Finset.le_sup' ![0, y, z, w] (Finset.mem_univ 3))
    fin_cases i <;> simp <;> omega
  have h5 : Finset.univ.inf' Finset.univ_nonempty ![0, y, z, w] = 0 :=
    Nat.le_zero.1 (Finset.inf'_le ![0, y, z, w] (Finset.mem_univ 0))
  rw [diameter, h4, h5, Nat.sub_zero]

/-- The limit is at least `π`, unless the common spin is half-odd and the lower gap is the larger one. -/
theorem pi_limit {y z w : ℕ} (h1 : y ≤ z) (h2 : z ≤ w) (h : (y + z + w) % 2 = 1 → y < w - z) :
    ∃ a ≥ Real.pi, Tendsto (fun c => len c * spinSigma ![0, y, z, w] c 0) (𝓝[>] 0) (𝓝 a) := by
  have hpi := Real.pi_pos
  by_cases hJ : (y + z + w) % 2 = 1
  · exact ⟨_, le_rfl, (sorted_half_odd (Nat.zero_le _) h1 h2 (halfOdd_sorted.2 hJ)).2.2 (by have := h hJ; omega)⟩
  · refine ⟨_, ?_, equal_sums_integral (mt halfOdd_sorted.1 hJ)⟩
    split_ifs <;> linarith

/-- For integral common spin the limit is `2π`, unless the two outer gaps are equal and positive or all four spins are equal. -/
theorem two_pi_limit {y z w : ℕ} (h1 : y ≤ z) (h2 : z ≤ w) (hJ : (y + z + w) % 2 ≠ 1) (h : ¬(1 ≤ y ∧ y + z = w)) (h0 : w ≠ 0) :
    Tendsto (fun c => len c * spinSigma ![0, y, z, w] c 0) (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
  have h3 := equal_sums_integral (mt halfOdd_sorted.1 hJ)
  rwa [ite_eq_right] at h3
  rw [Nat.odd_iff, equalSplits]
  change ¬((if 0 + y = z + w then 1 else 0) + (if 0 + z = y + w then 1 else 0) + if 0 + w = y + z then 1 else 0) % 2 = 1
  by_cases h5 : y = 0 ∧ z = w
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    decide
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    decide

end FreeEnd.RulesSorted
