/-
"Square-root growth for four outer spins of bounded diameter", Section 2, Lemma (green) in the rational gauge: for every
unit force in the output cone a solution of the model equation with entries at most `(k / p) ^ (m - 1/8)`, `p` the row
of the force. It is the forward solution minus the regular solution of `growth_all`.
-/
import SquareRootGrowth.DiamFirstGrowth

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

lemma comb_sol' (m : ℕ) (b : ℕ → ℝ) : Sol m m (comb m b) := by
  rcases m with _ | m
  · intro p _; simp [comb]
  · exact comb_sol (by omega) b

/-- Two consecutive rows of the forward solution from the start `S` at the row `P`. -/
noncomputable def fwp (m P : ℕ) (S : ℝ[X]) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (0, S)
  | n + 1 => ((fwp m P S n).2, C (1 / (2 * (((P + n : ℕ) : ℝ) - m + 1))) *
      (C (2 * ((P + n : ℕ) : ℝ) + 1) * ((1 + X) * (fwp m P S n).2) - C (2 * (((P + n : ℕ) : ℝ) + m)) * (X * (fwp m P S n).1)))

/-- The forward solution. -/
noncomputable def fwd (m P : ℕ) (S : ℝ[X]) (k : ℕ) : ℝ[X] := if k < P then 0 else (fwp m P S (k - P)).2

lemma fwd_lt {m P k : ℕ} (S : ℝ[X]) (h : k < P) : fwd m P S k = 0 := by unfold fwd; rw [ite_eq_left h]
lemma fwd_add (m P n : ℕ) (S : ℝ[X]) : fwd m P S (P + n) = (fwp m P S n).2 := by
  unfold fwd; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
lemma fwd_self (m P : ℕ) (S : ℝ[X]) : fwd m P S P = S := fwd_add m P 0 S

lemma fwd_prev {m P : ℕ} (hP : 1 ≤ P) (n : ℕ) (S : ℝ[X]) : fwd m P S (P + n - 1) = (fwp m P S n).1 := by
  rcases n with _ | n
  · rw [fwd_lt S (by omega)]; rfl
  · rw [show P + (n + 1) - 1 = P + n by omega, fwd_add]; rfl

lemma fwd_sol {m P : ℕ} (hP : 1 ≤ P) (hm : m ≤ P) (S : ℝ[X]) : Sol m P (fwd m P S) := by
  intro p hp
  obtain ⟨n, rfl⟩ : ∃ n, p = P + n := ⟨p - P, by omega⟩
  rw [show P + n + 1 = P + (n + 1) by ring, fwd_add, fwd_add, fwd_prev hP]
  have h0 : (0 : ℝ) < 2 * (((P + n : ℕ) : ℝ) - m + 1) := by
    have : (m : ℝ) ≤ ((P + n : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ P + n)
    linarith
  have e : C (2 * (((P + n : ℕ) : ℝ) - m + 1)) * C (1 / (2 * (((P + n : ℕ) : ℝ) - m + 1))) = 1 := by
    rw [← C_mul, mul_one_div_cancel h0.ne', C_1]
  rw [fwp]
  linear_combination (C (2 * ((P + n : ℕ) : ℝ) + 1) * ((1 + X) * (fwp m P S n).2) -
    C (2 * (((P + n : ℕ) : ℝ) + m)) * (X * (fwp m P S n).1)) * e

lemma fwp_row {m P : ℕ} {S : ℝ[X]} (hS : IsRow P S) (n : ℕ) : IsRow (P + n - 1) (fwp m P S n).1 ∧ IsRow (P + n) (fwp m P S n).2 := by
  induction n with
  | zero => exact ⟨isRow_zero _, hS⟩
  | succ n ih =>
    refine ⟨by rw [show P + (n + 1) - 1 = P + n by omega]; exact ih.2, ?_⟩
    rw [fwp]
    refine IsRow.C_mul (IsRow.sub (IsRow.C_mul ?_ _) (IsRow.C_mul (ih.1.X_mul.mono (by omega)) _)) _
    rw [add_mul, one_mul]
    exact (ih.2.mono (by omega)).add ih.2.X_mul

lemma fwd_row {m P : ℕ} {S : ℝ[X]} (hS : IsRow P S) (k : ℕ) : IsRow k (fwd m P S k) := by
  by_cases h : k < P
  · rw [fwd_lt S h]; exact isRow_zero k
  · obtain ⟨n, rfl⟩ : ∃ n, k = P + n := ⟨k - P, by omega⟩
    rw [fwd_add]; exact (fwp_row hS n).2

lemma fwp_nrm {m P : ℕ} (hP : 1 ≤ P) (hm : m + 1 ≤ P) (S : ℝ[X]) (n : ℕ) :
    nrm (fwp m P S n).1 ≤ (5 * ((m : ℝ) + 1)) ^ n * nrm S ∧ nrm (fwp m P S n).2 ≤ (5 * ((m : ℝ) + 1)) ^ n * nrm S := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  induction n with
  | zero => simp [fwp, nrm_nonneg]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    set Z := (5 * ((m : ℝ) + 1)) ^ n * nrm S with hZ
    have hZ0 : 0 ≤ Z := (nrm_nonneg _).trans h1
    have e : (5 * ((m : ℝ) + 1)) ^ (n + 1) * nrm S = 5 * (m + 1) * Z := by rw [hZ]; ring
    rw [e]
    refine ⟨h2.trans (by nlinarith), ?_⟩
    set p : ℝ := ((P + n : ℕ) : ℝ) with hp
    have hpm : (m : ℝ) + 1 ≤ p := by rw [hp]; exact_mod_cast (by omega : m + 1 ≤ P + n)
    have hp0 : 0 < p := by linarith
    have h0 : 0 < 2 * (p - m + 1) := by linarith
    rw [fwp, nrm_C_mul, ← hp, abs_of_pos (by positivity)]
    have g1 := nrm_sub_le (C (2 * p + 1) * ((1 + X) * (fwp m P S n).2)) (C (2 * (p + m)) * (X * (fwp m P S n).1))
    rw [nrm_C_mul, nrm_C_mul, nrm_X_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at g1
    have g2 := nrm_add_X_le (fwp m P S n).2
    have g3 : (2 * p + 1) * nrm ((1 + X) * (fwp m P S n).2) ≤ 3 * p * (2 * Z) :=
      mul_le_mul (by linarith) (by linarith) (nrm_nonneg _) (by positivity)
    have g4 : 2 * (p + m) * nrm (fwp m P S n).1 ≤ 4 * p * Z := mul_le_mul (by linarith) h1 (nrm_nonneg _) (by positivity)
    rw [one_div, inv_mul_le_iff₀ h0]
    have g5 : p ≤ (m + 1) * (p - m + 1) := by nlinarith
    have g6 := mul_le_mul_of_nonneg_right g5 hZ0
    linarith

/-- **The right inverse of the model equation, one unit force.** -/
theorem kernel_poly (m : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ p₀ i₀ : ℕ, m ≤ p₀ → i₀ ≤ p₀ → ∃ G : ℕ → ℝ[X],
    (∀ k, IsRow k (G k)) ∧ (∀ k < m, G k = 0) ∧
    (∀ p, m ≤ p → C (2 * ((p : ℝ) - m + 1)) * G (p + 1) + C (2 * ((p : ℝ) + m)) * (X * G (p - 1)) =
      C (2 * (p : ℝ) + 1) * ((1 + X) * G p) + if p = p₀ then X ^ (i₀ + 1) else 0) ∧
    ∀ k i : ℕ, 1 ≤ k → |(G k).coeff i| ≤ A * (1 / ((p₀ : ℝ) + 1)) * ((k : ℝ) / (p₀ + 1)) ^ ((m : ℝ) - 1 / 8) := by
  obtain ⟨A, hA, hg⟩ := growth_all m
  obtain ⟨B, hB, hb⟩ := basis_bound' m
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = 2 * (5 * ((m : ℝ) + 1)) ^ (m + 1) * (m + 1) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨A * K + m * (A * K * B), by positivity, fun p₀ i₀ hp₀ hi₀ => ?_⟩
  have hpm : (m : ℝ) ≤ p₀ := by exact_mod_cast hp₀
  have hP0 : (0 : ℝ) < (p₀ : ℝ) + 1 := by positivity
  set ν : ℝ := 1 / (2 * ((p₀ : ℝ) - m + 1)) with hν
  have hd : (0 : ℝ) < 2 * ((p₀ : ℝ) - m + 1) := by linarith
  have hν0 : 0 < ν := by positivity
  set S : ℝ[X] := C ν * X ^ (i₀ + 1) with hS
  have hSn : nrm S = ν := by rw [hS, nrm_C_mul, nrm_X_pow, mul_one, abs_of_pos hν0]
  have hSr : IsRow (p₀ + 1) S := IsRow.C_mul ⟨by simp [coeff_X_pow], by rw [natDegree_X_pow]; omega⟩ _
  set D := fwd m (p₀ + 1) S with hD
  have hDr : ∀ k, IsRow k (D k) := fwd_row hSr
  have hDs : Sol m (p₀ + 1) D := fwd_sol (by omega) (by omega) S
  set N : ℝ := K * (1 / ((p₀ : ℝ) + 1)) with hN
  have hN0 : 0 < N := by positivity
  have hνN : 2 * ((5 * ((m : ℝ) + 1)) ^ (m + 1) * ν) ≤ N := by
    have : ν ≤ (m + 1) * (1 / ((p₀ : ℝ) + 1)) := by
      rw [hν, mul_one_div, div_le_div_iff₀ hd hP0]; nlinarith
    calc _ ≤ 2 * ((5 * ((m : ℝ) + 1)) ^ (m + 1) * ((m + 1) * (1 / ((p₀ : ℝ) + 1)))) := by gcongr
      _ = _ := by rw [hN, hK]; ring
  have hDn : ∀ k, k ≤ p₀ + 1 + (m + 1) → nrm (D k) ≤ N / 2 := by
    intro k hk
    by_cases h : k < p₀ + 1
    · rw [hD, fwd_lt S h, nrm_zero]; positivity
    · obtain ⟨n, rfl⟩ : ∃ n, k = p₀ + 1 + n := ⟨k - (p₀ + 1), by omega⟩
      rw [hD, fwd_add]
      have h1 := (fwp_nrm (m := m) (P := p₀ + 1) (by omega) (by omega) S n).2
      have h2 : (5 * ((m : ℝ) + 1)) ^ n ≤ (5 * ((m : ℝ) + 1)) ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      rw [hSn] at h1
      have := mul_le_mul_of_nonneg_right h2 hν0.le
      linarith
  obtain ⟨b, hb1, hb2⟩ := hg (p₀ + 1) N D (by omega) (by omega) hDr hDs fun k h1 h2 => by
    constructor
    · have := nrm_dif_le (D k); have := hDn k (by omega); linarith
    · have := nrm_sub_le (D (k + 1)) (X * D (k - 1))
      rw [nrm_X_mul] at this
      have := hDn (k + 1) (by omega); have := hDn (k - 1) (by omega); linarith
  have hcP : ((p₀ + 1 : ℕ) : ℝ) = (p₀ : ℝ) + 1 := by push_cast; ring
  rw [hcP] at hb1
  refine ⟨fun k => D k - comb m b k, fun k => (hDr k).sub (comb_row m b k), fun k hk => ?_, fun p hp => ?_, fun k i hk => ?_⟩
  · dsimp only; rw [comb_lt b hk, hD, fwd_lt S (by omega), sub_zero]
  · have h1 := comb_sol' m b p hp
    have h2 : C (2 * ((p : ℝ) - m + 1)) * D (p + 1) + C (2 * ((p : ℝ) + m)) * (X * D (p - 1)) =
        C (2 * (p : ℝ) + 1) * ((1 + X) * D p) + if p = p₀ then X ^ (i₀ + 1) else 0 := by
      rcases lt_trichotomy p p₀ with h | h | h
      · rw [ite_eq_right (by omega), hD, fwd_lt S (by omega), fwd_lt S (by omega), fwd_lt S (by omega)]; ring
      · subst h
        rw [ite_eq_left rfl, hD, fwd_self, fwd_lt S (by omega), fwd_lt S (by omega), hS, ← mul_assoc, ← C_mul, hν,
          mul_one_div_cancel hd.ne', C_1]; ring
      · rw [ite_eq_right (by omega), add_zero]; exact hDs p (by omega)
    linear_combination h2 - h1
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    set y : ℝ := (k : ℝ) / (p₀ + 1) with hy
    have hy0 : 0 < y := by positivity
    have e1 : 0 ≤ m * (A * K * B) * (1 / ((p₀ : ℝ) + 1)) * y ^ ((m : ℝ) - 1 / 8) := by positivity
    have e2 : 0 ≤ A * K * (1 / ((p₀ : ℝ) + 1)) * y ^ ((m : ℝ) - 1 / 8) := by positivity
    refine (coeff_le _ i).trans ?_
    by_cases h : p₀ + 1 ≤ k
    · have h1 := (hb2 k h).1
      rw [hcP] at h1
      have h2 := nrm_nonneg ((1 - X) * (D k - comb m b k))
      have h3 : A * N * y ^ ((m : ℝ) - 1 / 8) = A * K * (1 / ((p₀ : ℝ) + 1)) * y ^ ((m : ℝ) - 1 / 8) := by rw [hN]; ring
      dsimp only
      linarith
    · have h1 : nrm ((1 - X) * (D k - comb m b k)) ≤ m * (A * K * B) * (1 / ((p₀ : ℝ) + 1)) * y ^ ((m : ℝ) - 1 / 8) := by
        rw [hD, fwd_lt S (by omega), zero_sub, mul_neg, nrm_neg]
        by_cases hkm : k < m
        · rw [comb_lt b hkm, mul_zero, nrm_zero]; positivity
        refine (nrm_dif_comb m b k).trans ?_
        have : ∀ r ∈ range m, |b r| * nrm ((1 - X) * Bd r m k) ≤ A * N * B * y ^ ((m : ℝ) - 1 / 8) := fun r hr => by
          rw [mem_range] at hr
          have g1 := (hb r hr k (by omega)).1
          have g2 := hb1 r hr
          have g3 : (k : ℝ) ^ (2 * m - 1 - r) = y ^ (2 * m - 1 - r) * ((p₀ : ℝ) + 1) ^ (2 * m - 1 - r) := by
            rw [← mul_pow, hy, div_mul_cancel₀ _ hP0.ne']
          have hy1 : y ≤ 1 := by
            rw [hy, div_le_one hP0]; have : (k : ℝ) ≤ p₀ := by exact_mod_cast (by omega : k ≤ p₀)
            linarith
          have g4 : y ^ (2 * m - 1 - r) ≤ y ^ ((m : ℝ) - 1 / 8) := by
            rw [← Real.rpow_natCast]
            refine Real.rpow_le_rpow_of_exponent_ge hy0 hy1 ?_
            have : (m : ℝ) ≤ ((2 * m - 1 - r : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * m - 1 - r)
            linarith
          calc _ ≤ |b r| * (B * (k : ℝ) ^ (2 * m - 1 - r)) := by gcongr
            _ = B * y ^ (2 * m - 1 - r) * (|b r| * ((p₀ : ℝ) + 1) ^ (2 * m - 1 - r)) := by rw [g3]; ring
            _ ≤ B * y ^ ((m : ℝ) - 1 / 8) * (A * N) := by gcongr
            _ = _ := by ring
        refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
        rw [card_range, nsmul_eq_mul, hN]; ring
      have h2 := nrm_nonneg ((1 - X) * (D k - comb m b k))
      dsimp only
      linarith

end SquareRootGrowth.Diam.First
