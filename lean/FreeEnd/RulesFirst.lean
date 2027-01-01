/-
The smallest member of the list of the limits, from the lists of free frequencies at the first frequency; and the first limit for the four outer
spins in an order with a pattern.
-/
import FreeEnd.Main
import FixedDifferences.Spins
import PhaseRule.RuleBeta

namespace FreeEnd.RulesFirst

open HalfStrip FixedDifferences PhaseRule Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-! ### The first frequency -/

theorem leftFree_one (hdn : Odd dn) : leftFree m dn 1 ↔ dn < 2 * m := by
  obtain ⟨n, rfl⟩ := hdn
  constructor
  · rintro ⟨j, hj, h⟩
    rcases abs_choice (((2 * n + 1 : ℕ) : ℤ) - 2 * m + 2 + 4 * j) with h' | h' <;> rw [h'] at h <;> omega
  · intro h
    rcases Nat.even_or_odd' (m - n) with ⟨t, ht | ht⟩
    · refine ⟨t - 1, by omega, ?_⟩
      rw [show ((2 * n + 1 : ℕ) : ℤ) - 2 * m + 2 + 4 * ((t - 1 : ℕ) : ℤ) = -1 by omega]
      rfl
    · refine ⟨t, by omega, ?_⟩
      rw [show ((2 * n + 1 : ℕ) : ℤ) - 2 * m + 2 + 4 * (t : ℤ) = 1 by omega]
      rfl

theorem rightFree_one (hl : lam % 2 = 1) : rightFree lam 1 ↔ 0 < lam := by
  rw [rightFree, ite_eq_left hl]
  constructor
  · rintro ⟨l, h1, h2⟩
    have h0 := abs_nonneg ((lam - 1) / 2)
    rcases abs_choice ((lam - 1) / 2) with h' | h' <;> rw [h'] at h0 h2 <;> omega
  · intro h
    refine ⟨0, rfl, ?_⟩
    rw [abs_of_nonneg (by omega : 0 ≤ (lam - 1) / 2)]
    omega

theorem leftFree_two (hdn : Even dn) (hmn : 2 * m ≤ dn) : leftFree m dn 2 ↔ dn = 2 * m ∧ m ≠ 0 := by
  constructor
  · rintro ⟨j, hj, h⟩
    rw [abs_of_nonneg (by omega)] at h
    omega
  · rintro ⟨rfl, h⟩
    refine ⟨0, by omega, ?_⟩
    rw [abs_of_nonneg (by push_cast; omega)]
    push_cast
    ring

theorem rightFree_two (hl : lam % 2 = 0) : rightFree lam 2 ↔ lam = 0 := by
  rw [rightFree, ite_eq_right (by omega)]
  constructor
  · rintro ⟨j, h⟩
    have h0 := abs_nonneg lam
    exact abs_eq_zero.1 (by omega)
  · rintro rfl
    exact ⟨0, by simp⟩

/-! ### The smallest value -/

theorem endLevel_zero {q₀ : ℕ × ℕ} (h0 : IsRecord dn q₀) (h : ∀ q, IsRecord dn q → beta m dn lam q₀ ≤ beta m dn lam q) :
    endLevel m dn lam 0 = beta m dn lam q₀ := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · simp only [Nat.cast_zero, Set.mem_ofPred_eq, Set.encard_pos]
    refine ⟨Rule.shift m dn lam q₀, ?_, ?_, ?_⟩
    · rw [IsRecord, Rule.shift_fst]; exact h0
    · rw [Rule.recordValue_shift]; exact Rule.beta_pos h0
    · rw [Rule.recordValue_shift]
  · intro x hx
    simp only [Nat.cast_zero, Set.mem_ofPred_eq, Set.encard_pos] at hx
    obtain ⟨q, h1, h2, h3⟩ := hx
    obtain ⟨q', h4, rfl⟩ := Rule.exists_shift h2
    rw [Rule.recordValue_shift] at h3
    exact (h q' (by rw [IsRecord, h4]; exact h1)).trans h3

theorem half_le_beta (q : ℕ × ℕ) : Real.pi * q.1 * (q.2 + 1 / 2) ≤ beta m dn lam q := by
  have h1 := Rule.delta_le_one (m := m) (dn := dn) (lam := lam) q.1
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The factor of the first level for half-odd common spin. -/
theorem beta_one (hpar : (lam - dn) % 2 = 0) (hdn : Odd dn) [Decidable (Xor (dn < 2 * m) (0 < lam))] :
    beta m dn lam (1, 0) = if Xor (dn < 2 * m) (0 < lam) then Real.pi / 2 else Real.pi := by
  have hl : lam % 2 = 1 := by obtain ⟨n, rfl⟩ := hdn; push_cast at hpar; omega
  rw [beta, delta]
  simp only [leftFree_one hdn, rightFree_one hl]
  split_ifs <;> push_cast <;> ring

theorem beta_two (hpar : (lam - dn) % 2 = 0) (hdn : Even dn) (hmn : 2 * m ≤ dn) [Decidable (Xor (dn = 2 * m ∧ m ≠ 0) (lam = 0))] :
    beta m dn lam (2, 0) = if Xor (dn = 2 * m ∧ m ≠ 0) (lam = 0) then Real.pi else 2 * Real.pi := by
  have hl : lam % 2 = 0 := by obtain ⟨n, rfl⟩ := hdn; push_cast at hpar; omega
  rw [beta, delta]
  simp only [leftFree_two hdn hmn, rightFree_two hl]
  split_ifs <;> push_cast <;> ring

/-- For half-odd common spin the record `(1, 0)` is alone at the smallest value. -/
theorem beta_one_lt (hpar : (lam - dn) % 2 = 0) (hdn : Odd dn) {q : ℕ × ℕ} (hq : IsRecord dn q) (h : q ≠ (1, 0)) :
    beta m dn lam (1, 0) < beta m dn lam q := by
  classical
  obtain ⟨R, j⟩ := q
  obtain ⟨h1, h2⟩ := hq
  have hpi := Real.pi_pos
  by_cases hR : R = 1
  · subst hR
    have hj : (1 : ℝ) ≤ j := by
      have : j ≠ 0 := fun h' => h (by rw [h'])
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    simp only [beta]
    push_cast
    nlinarith
  · have hR3 : (3 : ℝ) ≤ R := by
      have : 3 ≤ R := by obtain ⟨n, rfl⟩ := hdn; simp only at h1 h2; omega
      exact_mod_cast this
    have h3 := half_le_beta (m := m) (dn := dn) (lam := lam) (R, j)
    have h4 : beta m dn lam (1, 0) ≤ Real.pi := by
      rw [beta_one hpar hdn]; split_ifs <;> linarith
    have h5 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have h6 : (3 : ℝ) * (1 / 2) ≤ R * (j + 1 / 2) := mul_le_mul hR3 (by linarith) (by norm_num) (by linarith)
    simp only at h3
    nlinarith

theorem beta_two_le (hpar : (lam - dn) % 2 = 0) (hdn : Even dn) (hmn : 2 * m ≤ dn) {q : ℕ × ℕ} (hq : IsRecord dn q) (h : q ≠ (2, 0)) :
    beta m dn lam (2, 0) ≤ beta m dn lam q ∧ (beta m dn lam (2, 0) = Real.pi → Real.pi < beta m dn lam q) := by
  classical
  obtain ⟨R, j⟩ := q
  obtain ⟨h1, h2⟩ := hq
  have hpi := Real.pi_pos
  by_cases hR : R = 2
  · subst hR
    have hj : (1 : ℝ) ≤ j := by
      have : j ≠ 0 := fun h' => h (by rw [h'])
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have h3 : beta m dn lam (2, 0) < beta m dn lam (2, j) := by
      simp only [beta]
      push_cast
      nlinarith
    exact ⟨h3.le, fun h' => h' ▸ h3⟩
  · have hR3 : (4 : ℝ) ≤ R := by
      have : 4 ≤ R := by obtain ⟨n, rfl⟩ := hdn; simp only at h1 h2; omega
      exact_mod_cast this
    have h3 := half_le_beta (m := m) (dn := dn) (lam := lam) (R, j)
    have h4 : beta m dn lam (2, 0) ≤ 2 * Real.pi := by
      rw [beta_two hpar hdn hmn]; split_ifs <;> linarith
    have h5 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have h6 : (4 : ℝ) * (1 / 2) ≤ R * (j + 1 / 2) := mul_le_mul hR3 (by linarith) (by norm_num) (by linarith)
    simp only at h3
    constructor
    · nlinarith
    · intro _; nlinarith

theorem endLevel_half (hpar : (lam - dn) % 2 = 0) (hdn : Odd dn) : endLevel m dn lam 0 = beta m dn lam (1, 0) := by
  refine endLevel_zero ⟨one_pos, by obtain ⟨n, rfl⟩ := hdn; simp only; omega⟩ fun q hq => ?_
  by_cases h : q = (1, 0)
  · rw [h]
  · exact (beta_one_lt hpar hdn hq h).le

theorem endLevel_int (hpar : (lam - dn) % 2 = 0) (hdn : Even dn) (hmn : 2 * m ≤ dn) : endLevel m dn lam 0 = beta m dn lam (2, 0) := by
  refine endLevel_zero ⟨two_pos, by obtain ⟨n, rfl⟩ := hdn; simp only; omega⟩ fun q hq => ?_
  by_cases h : q = (2, 0)
  · rw [h]
  · exact (beta_two_le hpar hdn hmn hq h).1

/-! ### The four spins in an order with a pattern -/

/-- The pattern of four spins, if the first two have equal parity. -/
theorem hasPattern_of {a b c d : ℕ} (h : a % 2 = b % 2) :
    HasPattern (((a : ℤ) - b).natAbs / 2) ((c : ℤ) - d).natAbs ((a : ℤ) + b - (c + d)) a b c d :=
  ⟨by rw [Int.abs_eq_natAbs]; omega, by rw [Int.abs_eq_natAbs], rfl⟩

theorem tendsto_pattern {o : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4)) (h : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)))
    (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) : Tendsto (fun c => len c * spinSigma o c i) (𝓝[>] 0) (𝓝 (endLevel m dn lam i)) := by
  refine (low_levels (parity_of_pattern h) hmn i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [spinSigma_eq π h hc]

theorem halfOdd_iff {o : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4)) (h : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3))) :
    HalfOdd o ↔ Odd dn := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := Equiv.sum_comp π o
  rw [HalfOdd, ← h4, Fin.sum_univ_four, Nat.odd_iff]
  rcases abs_choice ((o (π 0) : ℤ) - o (π 1)) with h | h <;> rcases abs_choice ((o (π 2) : ℤ) - o (π 3)) with h' | h' <;> omega

/-- Each four spins have a pattern which satisfies the convention `m ≤ n` for integral common spin. -/
theorem exists_pattern' (o : Fin 4 → ℕ) : ∃ (m dn : ℕ) (lam : ℤ) (π : Equiv.Perm (Fin 4)),
    HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)) ∧ (Even dn → 2 * m ≤ dn) := by
  obtain ⟨m, dn, lam, π, h⟩ := exists_pattern o
  by_cases hmn : Even dn → 2 * m ≤ dn
  · exact ⟨m, dn, lam, π, h, hmn⟩
  · push Not at hmn
    obtain ⟨⟨n, rfl⟩, h1⟩ := hmn
    refine ⟨n, 2 * m, -lam, (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)).trans π, ?_, fun _ => by omega⟩
    obtain ⟨h2, h3, h4⟩ := h
    have e0 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 0 = 2 := by decide
    have e1 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 := by decide
    have e2 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 0 := by decide
    have e3 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 := by decide
    simp only [Equiv.trans_apply, e0, e1, e2, e3]
    exact ⟨by rw [h3]; push_cast; ring, by rw [h2]; push_cast; ring, by rw [← h4]; ring⟩

theorem limit_half {o : Fin 4 → ℕ} (hJ : HalfOdd o) (π : Equiv.Perm (Fin 4)) {a b c d : ℕ} (ha : o (π 0) = a) (hb : o (π 1) = b)
    (hc : o (π 2) = c) (hd : o (π 3) = d) (h : a % 2 = b % 2)
    [Decidable (Xor (((c : ℤ) - d).natAbs < ((a : ℤ) - b).natAbs) (c + d < a + b))] :
    Tendsto (fun c => len c * spinSigma o c 0) (𝓝[>] 0)
      (𝓝 (if Xor (((c : ℤ) - d).natAbs < ((a : ℤ) - b).natAbs) (c + d < a + b) then Real.pi / 2 else Real.pi)) := by
  classical
  have h1 := hasPattern_of (c := c) (d := d) h
  have h1' : HasPattern (((a : ℤ) - b).natAbs / 2) ((c : ℤ) - d).natAbs ((a : ℤ) + b - (c + d)) (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)) := by
    rw [ha, hb, hc, hd]; exact h1
  have hdn := (halfOdd_iff π h1').1 hJ
  have h2 := tendsto_pattern π h1' (fun he => absurd he (Nat.not_even_iff_odd.2 hdn)) 0
  rw [endLevel_half (parity_of_pattern h1) hdn, beta_one (parity_of_pattern h1) hdn] at h2
  convert h2 using 4
  · omega
  · omega

theorem limit_int {o : Fin 4 → ℕ} (hJ : ¬HalfOdd o) (π : Equiv.Perm (Fin 4)) {a b c d : ℕ} (ha : o (π 0) = a) (hb : o (π 1) = b)
    (hc : o (π 2) = c) (hd : o (π 3) = d) (h : a % 2 = b % 2) (hmn : ((a : ℤ) - b).natAbs ≤ ((c : ℤ) - d).natAbs)
    [Decidable (Xor (((c : ℤ) - d).natAbs = ((a : ℤ) - b).natAbs ∧ a ≠ b) (c + d = a + b))] :
    Tendsto (fun c => len c * spinSigma o c 0) (𝓝[>] 0)
      (𝓝 (if Xor (((c : ℤ) - d).natAbs = ((a : ℤ) - b).natAbs ∧ a ≠ b) (c + d = a + b) then Real.pi else 2 * Real.pi)) := by
  classical
  have h1 := hasPattern_of (c := c) (d := d) h
  have h1' : HasPattern (((a : ℤ) - b).natAbs / 2) ((c : ℤ) - d).natAbs ((a : ℤ) + b - (c + d)) (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)) := by
    rw [ha, hb, hc, hd]; exact h1
  have hdn : Even ((c : ℤ) - d).natAbs := Nat.not_odd_iff_even.1 fun h' => hJ ((halfOdd_iff π h1').2 h')
  have hmn' : 2 * (((a : ℤ) - b).natAbs / 2) ≤ ((c : ℤ) - d).natAbs := by omega
  have h2 := tendsto_pattern π h1' (fun _ => hmn') 0
  rw [endLevel_int (parity_of_pattern h1) hdn hmn', beta_two (parity_of_pattern h1) hdn hmn'] at h2
  convert h2 using 4
  · omega
  · omega

end FreeEnd.RulesFirst
