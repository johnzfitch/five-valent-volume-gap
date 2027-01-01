/-
The list of the limits for the half-step family: it is the general list for `m = 0`, `n = 1/2`, and its first members are found by counting.
-/
import FreeEnd.RulesFirst
import HalfStrip.Main

namespace AngularModes.MainList

open HalfStrip FreeEnd Filter Topology

/-- The doubled numerators: `modeValue k (n, j) = (π / 2) · num k n j`. -/
def num (k : ℤ) (n j : ℕ) : ℕ := (2 * n + 1) * (2 * j + if (n : ℤ) < k ∨ (|k| ≤ (n : ℤ) ∧ ((n : ℤ) - k) % 2 = 0) then 1 else 2)

/-- The number `i` of the list `(π / 2) · num`. -/
noncomputable def numLevel (k : ℤ) (i : ℕ) : ℝ := sInf {x | (i : ℕ∞) < {q : ℕ × ℕ | Real.pi / 2 * num k q.1 q.2 ≤ x}.encard}

theorem recordValue_eq (k : ℤ) (n j : ℕ) : recordValue 0 1 (2 * k + 1) (2 * n + 1, j) = Real.pi / 2 * num k n j := by
  have h1 : ¬leftFree 0 1 (2 * n + 1) := by rintro ⟨j, hj, -⟩; omega
  have h2 : rightFree (2 * k + 1) (2 * n + 1) ↔ (n : ℤ) < k ∨ (|k| ≤ (n : ℤ) ∧ ((n : ℤ) - k) % 2 = 0) := by
    rw [rightFree, ite_eq_left (by omega), show (2 * k + 1 - 1) / 2 = k by omega]
    constructor
    · rintro ⟨l, h, h'⟩
      obtain rfl : n = l := by omega
      exact h'
    · exact fun h => ⟨n, rfl, h⟩
  rw [recordValue, offset, num]
  simp only [h1, h2, false_and, false_or, ite_false]
  split_ifs <;> push_cast <;> ring

theorem num_pos (k : ℤ) (n j : ℕ) : 0 < num k n j := by
  rw [num]
  split_ifs <;> positivity

theorem endLevel_eq (k : ℤ) (i : ℕ) : endLevel 0 1 (2 * k + 1) i = numLevel k i := by
  rw [endLevel, numLevel]
  congr 1
  ext x
  have hinj : Function.Injective fun q : ℕ × ℕ => (2 * q.1 + 1, q.2) := fun q q' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  suffices h : {q | IsRecord 1 q ∧ 0 < recordValue 0 1 (2 * k + 1) q ∧ recordValue 0 1 (2 * k + 1) q ≤ x} =
      (fun q : ℕ × ℕ => (2 * q.1 + 1, q.2)) '' {q | Real.pi / 2 * num k q.1 q.2 ≤ x} by rw [h, hinj.encard_image]
  ext ⟨R, j⟩
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3⟩
    simp only at h1 h2
    obtain ⟨n, rfl⟩ : ∃ n, R = 2 * n + 1 := ⟨R / 2, by omega⟩
    rw [recordValue_eq] at h3
    exact ⟨(n, j), h3, rfl⟩
  · rintro ⟨⟨n, j'⟩, h, h'⟩
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    refine ⟨⟨by simp only; omega, by simp only; omega⟩, ?_, ?_⟩ <;> rw [recordValue_eq]
    · have h1 : (0 : ℝ) < num k n j' := by exact_mod_cast num_pos k n j'
      have := Real.pi_pos
      positivity
    · exact h

/-- The number `i` of the list from two finite sets: more than `i` values up to `y`, and at most `i` below `y`. -/
theorem numLevel_eq {k : ℤ} {i y : ℕ} (s t : Finset (ℕ × ℕ)) (hs : i < s.card) (h1 : ∀ q ∈ s, num k q.1 q.2 ≤ y) (ht : t.card ≤ i)
    (h2 : ∀ n < y, ∀ j < y, num k n j < y → (n, j) ∈ t) : numLevel k i = Real.pi / 2 * y := by
  have hpi : 0 < Real.pi / 2 := by positivity
  refine IsLeast.csInf_eq ⟨?_, fun x hx => ?_⟩
  · have h3 : (s : Set (ℕ × ℕ)) ⊆ {q | Real.pi / 2 * num k q.1 q.2 ≤ Real.pi / 2 * y} := fun q hq =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast h1 q hq) hpi.le
    refine lt_of_lt_of_le ?_ (Set.encard_le_encard h3)
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hs
  · by_contra! hxy
    have h3 : {q : ℕ × ℕ | Real.pi / 2 * num k q.1 q.2 ≤ x} ⊆ t := fun q hq => by
      have h4 : num k q.1 q.2 < y := by exact_mod_cast lt_of_mul_lt_mul_left (lt_of_le_of_lt hq hxy) hpi.le
      have h5 : q.1 + 1 ≤ num k q.1 q.2 ∧ q.2 + 1 ≤ num k q.1 q.2 := by
        rw [num]
        split_ifs <;> constructor <;> nlinarith
      exact h2 q.1 (by omega) q.2 (by omega) h4
    have h4 := lt_of_lt_of_le hx (Set.encard_le_encard h3)
    rw [Set.encard_coe_eq_coe_finsetCard] at h4
    exact absurd (by exact_mod_cast h4) (not_lt.2 ht)

theorem tendsto_family (k : ℤ) (i : ℕ) :
    Tendsto (fun c => len c * familySigma ((2 * k + 1 : ℤ) : ℝ) c i) (𝓝[>] 0) (𝓝 (endLevel 0 1 (2 * k + 1) i)) := by
  refine (low_levels (m := 0) (dn := 1) (by push_cast; omega) (fun h => absurd h (by decide)) i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [familySigma_eq ⟨k, rfl⟩ hc]

theorem numLevel_zero (k : ℤ) : numLevel k 0 = if 0 < 2 * k + 1 then Real.pi / 2 else Real.pi := by
  classical
  rw [← endLevel_eq, RulesFirst.endLevel_half (by push_cast; omega) odd_one, RulesFirst.beta_one (by push_cast; omega) odd_one]
  refine if_congr ?_ rfl rfl
  simp [Xor]

/-- A property which holds for all small `c > 0`. -/
theorem exists_Ioo {P : ℝ → Prop} (h : ∀ᶠ c in 𝓝[>] (0 : ℝ), P c) : ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, P c :=
  mem_nhdsGT_iff_exists_Ioo_subset.1 h

theorem tendsto_len : Tendsto len (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun c : ℝ => -2 * Real.log c) (𝓝[>] 0) atTop :=
    (Real.tendsto_log_nhdsGT_zero).const_mul_atBot_of_neg (by norm_num)
  refine h1.congr fun c => ?_
  rw [len, one_div, Real.log_inv, Real.log_pow]
  push_cast
  ring

end AngularModes.MainList
