/-
The parity of the order of `Q`: the two lists of frequencies as congruences modulo four.
-/
import PhaseRule.PhaseOrder

namespace PhaseRule.PhaseAux

lemma leftFree_iff (m dn R : ℕ) : FreeEnd.leftFree m dn R ↔
    ((R : ℤ) - (dn - 2 * m + 2)) % 4 = 0 ∧ (dn : ℤ) - 2 * m + 2 ≤ R ∧ (R : ℤ) ≤ dn + 2 * m - 2 ∨
      (-(R : ℤ) - (dn - 2 * m + 2)) % 4 = 0 ∧ (dn : ℤ) - 2 * m + 2 ≤ -R ∧ -(R : ℤ) ≤ dn + 2 * m - 2 := by
  constructor
  · rintro ⟨j, hj, h⟩
    rcases abs_cases ((dn : ℤ) - 2 * m + 2 + 4 * j) with h1 | h1 <;> omega
  · rintro (h | h)
    · refine ⟨(((R : ℤ) - (dn - 2 * m + 2)) / 4).toNat, by omega, ?_⟩
      rcases abs_cases ((dn : ℤ) - 2 * m + 2 + 4 * (((R : ℤ) - (dn - 2 * m + 2)) / 4).toNat) with h1 | h1 <;> omega
    · refine ⟨((-(R : ℤ) - (dn - 2 * m + 2)) / 4).toNat, by omega, ?_⟩
      rcases abs_cases ((dn : ℤ) - 2 * m + 2 + 4 * ((-(R : ℤ) - (dn - 2 * m + 2)) / 4).toNat) with h1 | h1 <;> omega

/-- The terms of the differences `m + n`, `m - n`. -/
lemma left_parity {m dn R : ℕ} (hmn : Even dn → 2 * m ≤ dn) (hR0 : 0 < R) (hR : R % 2 = dn % 2) :
    (hit (2 + (2 * m + dn) + R) + hit (2 + (2 * m + dn) - R) + hit (2 + (2 * m - dn) + R) + hit (2 + (2 * m - dn) - R)) % 2 = dn % 2 ↔
      ¬FreeEnd.leftFree m dn R := by
  rw [leftFree_iff]
  rw [Nat.even_iff] at hmn
  have h1 : hit (2 + (2 * m + dn) + R) = 0 := by unfold hit; split_ifs <;> omega
  rw [h1]
  unfold hit
  rcases Nat.mod_two_eq_zero_or_one dn with h | h
  · have := hmn h
    split_ifs <;> omega
  · split_ifs <;> omega

/-- The term of the difference `k`. -/
lemma right_parity {lam : ℤ} {R : ℕ} (hR0 : 0 < R) (hR : ((R : ℤ) - lam) % 2 = 0) :
    (hit (2 + lam + R) + hit (2 + lam - R)) % 2 = lam % 2 ↔ ¬FreeEnd.rightFree lam R := by
  unfold FreeEnd.rightFree hit
  by_cases h : lam % 2 = 1
  · rw [ite_eq_left h, h]
    have h2 : (∃ l : ℕ, R = 2 * l + 1 ∧ ((l : ℤ) < (lam - 1) / 2 ∨ (|(lam - 1) / 2| ≤ (l : ℤ) ∧ ((l : ℤ) - (lam - 1) / 2) % 2 = 0))) ↔
        (R : ℤ) < lam ∨ (lam ≤ R ∧ 2 - lam ≤ R + 0 ∧ ((R : ℤ) - lam) % 4 = 0) := by
      constructor
      · rintro ⟨l, h3, h4⟩
        rcases abs_cases ((lam - 1) / 2) with h5 | h5 <;> omega
      · intro h3
        refine ⟨R / 2, by omega, ?_⟩
        rcases abs_cases ((lam - 1) / 2) with h5 | h5 <;> omega
    rw [h2]
    split_ifs <;> omega
  · rw [ite_eq_right h]
    have h2 : (∃ j : ℕ, (R : ℤ) = |lam| + 2 + 4 * j) ↔ |lam| + 2 ≤ R ∧ ((R : ℤ) - |lam| - 2) % 4 = 0 := by
      constructor
      · rintro ⟨j, h3⟩
        omega
      · intro h3
        exact ⟨(((R : ℤ) - |lam| - 2) / 4).toNat, by omega⟩
    rw [h2]
    clear h2
    have h5 := abs_cases lam
    generalize |lam| = a at h5 ⊢
    rcases h5 with h5 | h5 <;> split_ifs <;> omega

/-- The order of `Q` at `R / 2` in terms of the indicators. -/
lemma orderQ_triple (m dn : ℕ) (lam : ℤ) (R : ℕ) : ∃ c : ℤ, orderQ (triple m dn lam) ((R : ℂ) / 2) = 2 * c +
    (hit (2 + (2 * m + dn) + R) + hit (2 + (2 * m + dn) - R) + hit (2 + (2 * m - dn) + R) + hit (2 + (2 * m - dn) - R)) +
      (hit (2 + lam + R) + hit (2 + lam - R)) := by
  have t0 : triple m dn lam 0 = (m : ℝ) + dn / 2 := rfl
  have t1 : triple m dn lam 1 = (m : ℝ) - dn / 2 := rfl
  have t2 : triple m dn lam 2 = (lam : ℝ) / 2 := rfl
  have h0 := gammaOrder_quarter (s := (1 + triple m dn lam 0 + (R : ℂ) / 2) / 2) (a := 2 + (2 * m + dn) + R) (by
    rw [t0]; push_cast; ring)
  have h1 := gammaOrder_quarter (s := (1 + triple m dn lam 1 + (R : ℂ) / 2) / 2) (a := 2 + (2 * m - dn) + R) (by
    rw [t1]; push_cast; ring)
  have h2 := gammaOrder_quarter (s := (1 + triple m dn lam 2 + (R : ℂ) / 2) / 2) (a := 2 + lam + R) (by
    rw [t2]; push_cast; ring)
  have h3 := gammaOrder_quarter (s := (1 + triple m dn lam 0 + -((R : ℂ) / 2)) / 2) (a := 2 + (2 * m + dn) - R) (by
    rw [t0]; push_cast; ring)
  have h4 := gammaOrder_quarter (s := (1 + triple m dn lam 1 + -((R : ℂ) / 2)) / 2) (a := 2 + (2 * m - dn) - R) (by
    rw [t1]; push_cast; ring)
  have h5 := gammaOrder_quarter (s := (1 + triple m dn lam 2 + -((R : ℂ) / 2)) / 2) (a := 2 + lam - R) (by
    rw [t2]; push_cast; ring)
  refine ⟨gammaOrder (1 + (R : ℂ) / 2) - gammaOrder (1 + -((R : ℂ) / 2)) - hit (2 + (2 * m + dn) - R) - hit (2 + (2 * m - dn) - R) -
    hit (2 + lam - R), ?_⟩
  rw [orderQ, h0, h1, h2, h3, h4, h5]
  ring

theorem order_parity_aux {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {R : ℕ} (hR0 : 0 < R)
    (hR : R % 2 = dn % 2) : orderQ (triple m dn lam) ((R : ℂ) / 2) % 2 = delta m dn lam R := by
  obtain ⟨c, hc⟩ := orderQ_triple m dn lam R
  have h1 := left_parity hmn hR0 hR
  have h2 := right_parity (lam := lam) hR0 (by omega)
  rw [hc, delta]
  generalize hit (2 + (2 * m + dn) + R) + hit (2 + (2 * m + dn) - R) + hit (2 + (2 * m - dn) + R) + hit (2 + (2 * m - dn) - R) = x at h1 ⊢
  generalize hit (2 + lam + R) + hit (2 + lam - R) = y at h2 ⊢
  by_cases h3 : FreeEnd.leftFree m dn R <;> by_cases h4 : FreeEnd.rightFree lam R <;>
    simp only [Xor, h3, h4, not_true_eq_false, not_false_eq_true, and_true, and_false, or_false, or_true, iff_true, iff_false, ite_true,
      ite_false, Nat.cast_one, Nat.cast_zero] at h1 h2 ⊢ <;> omega

end PhaseRule.PhaseAux
