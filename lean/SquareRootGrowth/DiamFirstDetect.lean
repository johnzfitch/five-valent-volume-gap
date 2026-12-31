/-
"Square-root growth for four outer spins of bounded diameter", Section 4, estimate (detect): a homogeneous solution of
the model with `m` small localized moments is small, with the decay `(k / T) ^ (3/8)`.
-/
import SquareRootGrowth.DiamFirstMoment

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

/-- A triangular system with a dominant diagonal. -/
lemma tri_solve {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {m : ℕ} {a : ℕ → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ j < m, c * a j ≤ E + C * ∑ r ∈ range j, a r) : ∀ j < m, a j ≤ 1 / c * (1 + C / c) ^ m * E := by
  have key : ∀ j < m, a j ≤ 1 / c * (1 + C / c) ^ j * E := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have h1 : ∑ r ∈ range j, a r ≤ ∑ r ∈ range j, 1 / c * (1 + C / c) ^ r * E :=
        sum_le_sum fun r hr => ih r (mem_range.1 hr) ((mem_range.1 hr).trans hj)
      have h2 : C * ∑ r ∈ range j, 1 / c * (1 + C / c) ^ r * E = ((1 + C / c) ^ j - 1) * E := by
        have := mul_geom_sum (1 + C / c) j
        rw [← this, ← sum_mul, ← mul_sum]; ring
      have h3 := h j hj
      have h4 := mul_le_mul_of_nonneg_left h1 hC
      rw [h2] at h4
      refine le_of_mul_le_mul_left (a := c) ?_ hc
      rw [show c * (1 / c * (1 + C / c) ^ j * E) = (1 + C / c) ^ j * E by field_simp]
      linarith
  intro j hj
  refine (key j hj).trans ?_
  have h1 : 1 ≤ 1 + C / c := by have : 0 ≤ C / c := by positivity
                                linarith
  have := pow_le_pow_right₀ h1 hj.le
  gcongr

lemma mT_comb (T : ℝ) (R m : ℕ) (b : ℕ → ℝ) (j : ℕ) :
    mT T R (Arr m (comb m b)) j = ∑ r ∈ range m, b r * mT T R (Arr m (Bd r m)) j := by
  unfold mT
  simp only [Arr_comb, mul_sum, mul_div_assoc', ← sum_div]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun i _ => by ring

/-- The matrix of the moments. -/
lemma mT_diag {m : ℕ} (hm : 1 ≤ m) : ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 8 ≤ T → 2 * m ≤ T → ∀ j < m,
    c * T ^ ((m : ℝ) - 1 / 2 - j) ≤ mT T ⌊T⌋₊ (Arr m (Bd j m)) j := by
  obtain ⟨c, hc, h⟩ := row_ge hm
  refine ⟨c / 16, by positivity, fun T hT hmT j hj => ?_⟩
  have hT0 : 0 < T := by linarith
  have hrow : ∀ n : ℕ, ∑ i ∈ range (n + 1), bump (((n : ℝ) - 1) / T) * ((2 * (i : ℝ) - n) / T) ^ j * Arr m (Bd j m) i (n - i) =
      bump (((n : ℝ) - 1) / T) * ((2 / T) ^ j * (j.factorial : ℝ) * (nu m (n - 1) * (Bs m (n - 1)).eval 1)) := by
    intro n
    rw [← (row_mom hj hT0 n j).2 rfl, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have hpos : ∀ k, 0 ≤ nu m k * (Bs m k).eval 1 := fun k => by
    rw [← nrm_of_nonneg (Bs_nonneg m k)]; exact mul_nonneg (nu_nonneg _ _) (nrm_nonneg _)
  unfold mT
  rw [le_div_iff₀ (by positivity)]
  simp only [hrow]
  set f : ℕ → ℝ := fun n => bump (((n : ℝ) - 1) / T) * ((2 / T) ^ j * (j.factorial : ℝ) * (nu m (n - 1) * (Bs m (n - 1)).eval 1))
    with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => mul_nonneg (bump_nn _) (mul_nonneg (by positivity) (hpos _))
  set I := Icc (⌈5 / 8 * T⌉₊ + 1) (⌊7 / 8 * T⌋₊ + 1) with hI
  have hsub : I ⊆ range (⌊T⌋₊ + 2) := by
    intro n hn
    rw [hI, mem_Icc] at hn
    have : ⌊7 / 8 * T⌋₊ ≤ ⌊T⌋₊ := Nat.floor_le_floor (by linarith)
    rw [mem_range]; omega
  set v := 1 / 2 * ((2 / T) ^ j * (j.factorial : ℝ) * (c * T ^ ((m : ℝ) + 1 / 2))) with hv
  have hterm : ∀ n ∈ I, v ≤ f n := by
    intro n hn
    rw [hI, mem_Icc] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : 5 / 8 * T ≤ k := Nat.ceil_le.1 (by omega)
    have h2 : (k : ℝ) ≤ 7 / 8 * T := (Nat.le_floor_iff (by positivity)).1 (by omega)
    have h3 := h T k hT hmT h1 h2
    have h4 := bump_half (x := (k : ℝ) / T) (by rw [le_div_iff₀ hT0]; exact h1) (by rw [div_le_iff₀ hT0]; exact h2)
    simp only [hf, hv, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) (bump_nn _)
  have hcard : T / 8 ≤ (I.card : ℝ) := by
    rw [hI, Nat.card_Icc]
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 5 / 8 * T by positivity)
    have h2 := Nat.lt_floor_add_one (7 / 8 * T)
    have h3 : (⌊7 / 8 * T⌋₊ : ℝ) + 1 + 1 ≤ ((⌊7 / 8 * T⌋₊ + 1 + 1 - (⌈5 / 8 * T⌉₊ + 1) : ℕ) : ℝ) + (⌈5 / 8 * T⌉₊ + 1) := by
      exact_mod_cast (by omega : ⌊7 / 8 * T⌋₊ + 1 + 1 ≤ ⌊7 / 8 * T⌋₊ + 1 + 1 - (⌈5 / 8 * T⌉₊ + 1) + (⌈5 / 8 * T⌉₊ + 1))
    linarith
  have hv0 : 0 ≤ v := by positivity
  have hs : (I.card : ℝ) * v ≤ ∑ n ∈ range (⌊T⌋₊ + 2), f n := by
    rw [← nsmul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ hterm).trans (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hf0 n)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hcard hv0).trans hs)
  have e1 : T ^ ((m : ℝ) - 1 / 2 - j) * T ^ 2 = T * ((1 / T) ^ j * T ^ ((m : ℝ) + 1 / 2)) := by
    have e2 : (1 / T) ^ j = T ^ (-(j : ℝ)) := by rw [Real.rpow_neg hT0.le, Real.rpow_natCast, one_div, inv_pow]
    have e3 : T ^ 2 = T ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    rw [e2, e3, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
    nth_rw 2 [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]; congr 1; ring
  have e4 : (2 / T) ^ j = 2 ^ j * (1 / T) ^ j := by rw [← mul_pow]; congr 1; ring
  have e5 : (1 : ℝ) ≤ 2 ^ j * (j.factorial : ℝ) := by
    have a1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    nlinarith
  rw [mul_assoc, e1, hv, e4]
  have hz : 0 ≤ c / 16 * (T * ((1 / T) ^ j * T ^ ((m : ℝ) + 1 / 2))) := by positivity
  calc _ ≤ c / 16 * (T * ((1 / T) ^ j * T ^ ((m : ℝ) + 1 / 2))) * (2 ^ j * (j.factorial : ℝ)) := le_mul_of_one_le_right hz e5
    _ = _ := by ring

/-- **Estimate (detect).** -/
theorem detect (m : ℕ) : ∃ C T₀ : ℝ, 0 < C ∧ ∀ (T E : ℝ) (b : ℕ → ℝ), T₀ ≤ T → 0 ≤ E →
    (∀ j < m, |mT T ⌊T⌋₊ (Arr m (comb m b)) j| ≤ E) → ∀ i l : ℕ, 2 ≤ i + l → i + l ≤ ⌊T⌋₊ + 1 →
      |Arr m (comb m b) i l| ≤ C * E * (((i + l - 1 : ℕ) : ℝ) / T) ^ (3 / 8 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, 1, one_pos, fun T E b hT hE _ i l _ _ => ?_⟩
    rw [Arr_comb, range_zero, sum_empty, abs_zero]
    have : 0 < T := by linarith
    positivity
  obtain ⟨c, hc, hdiag⟩ := mT_diag hm
  obtain ⟨C, hC, hsize⟩ := Bd_size m
  set Q : ℝ := 1 / c * (1 + 9 * C / c) ^ m with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨m * (Q * C), max 8 (2 * m), by have : (0 : ℝ) < m := by exact_mod_cast hm
                                         positivity, fun T E b hT hE hM i l h1 h2 => ?_⟩
  have hT8 : 8 ≤ T := (le_max_left _ _).trans hT
  have hTm : 2 * (m : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hfl : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT0.le
  have hexp : ∀ r < m, (1 : ℝ) / 2 ≤ (m : ℝ) - 1 / 2 - r := fun r hr => by
    have : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
    linarith
  have hBT : ∀ r < m, ∀ i l : ℕ, i + l ≤ ⌊T⌋₊ + 1 → |Arr m (Bd r m) i l| ≤ C * T ^ ((m : ℝ) - 1 / 2 - r) := by
    intro r hr i l hil
    by_cases h : 2 ≤ i + l
    · refine (hsize r hr i l h).trans ?_
      have h3 : ((i + l - 1 : ℕ) : ℝ) ≤ T := le_trans (by exact_mod_cast (by omega : i + l - 1 ≤ ⌊T⌋₊)) hfl
      have := Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by linarith [hexp r hr] : 0 ≤ (m : ℝ) - 1 / 2 - r)
      gcongr
    · rw [Arr_zero (Bd_row hr) (by omega), abs_zero]; positivity
  have hoff : ∀ r < m, ∀ j, |mT T ⌊T⌋₊ (Arr m (Bd r m)) j| ≤ 9 * C * T ^ ((m : ℝ) - 1 / 2 - r) := by
    intro r hr j
    have := mT_le (T := T) (R := ⌊T⌋₊) (by linarith) hfl (by positivity) (fun i l h => Arr_zero (Bd_row hr) (by omega)) (hBT r hr) j
    linarith
  have hz : ∀ r < m, ∀ j < r, mT T ⌊T⌋₊ (Arr m (Bd r m)) j = 0 := by
    intro r hr j hj
    unfold mT
    rw [sum_eq_zero fun n _ => ?_, zero_div]
    have := (row_mom hr hT0 n j).1 hj
    rw [show ∑ i ∈ range (n + 1), bump (((n : ℝ) - 1) / T) * ((2 * (i : ℝ) - n) / T) ^ j * Arr m (Bd r m) i (n - i) =
      bump (((n : ℝ) - 1) / T) * ∑ i ∈ range (n + 1), ((2 * (i : ℝ) - n) / T) ^ j * Arr m (Bd r m) i (n - i) by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring, this, mul_zero]
  have hb := tri_solve (m := m) (c := c) (C := 9 * C) (a := fun r => |b r| * T ^ ((m : ℝ) - 1 / 2 - r)) hc (by positivity) hE
    fun j hj => by
      have e1 := hM j hj
      rw [mT_comb, ← sum_range_add_sum_Ico _ hj.le, sum_eq_sum_Ico_succ_bot hj,
        sum_eq_zero (s := Ico (j + 1) m) fun r hr => by rw [mem_Ico] at hr; rw [hz r hr.2 j (by omega), mul_zero], add_zero] at e1
      have e2 : |∑ r ∈ range j, b r * mT T ⌊T⌋₊ (Arr m (Bd r m)) j| ≤ 9 * C * ∑ r ∈ range j, |b r| * T ^ ((m : ℝ) - 1 / 2 - r) := by
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
        have := hoff r ((mem_range.1 hr).trans hj) j
        rw [abs_mul]
        calc _ ≤ |b r| * (9 * C * T ^ ((m : ℝ) - 1 / 2 - r)) := by gcongr
          _ = _ := by ring
      have e3 := mul_le_mul_of_nonneg_left (hdiag T hT8 hTm j hj) (abs_nonneg (b j))
      have e4 : |b j| * mT T ⌊T⌋₊ (Arr m (Bd j m)) j ≤ |b j * mT T ⌊T⌋₊ (Arr m (Bd j m)) j| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
      have e5 := abs_sub_abs_le_abs_sub (b j * mT T ⌊T⌋₊ (Arr m (Bd j m)) j) (-∑ r ∈ range j, b r * mT T ⌊T⌋₊ (Arr m (Bd r m)) j)
      rw [abs_neg, sub_neg_eq_add, add_comm (b j * _)] at e5
      linarith
  rw [Arr_comb]
  set k := i + l - 1 with hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < i + l - 1)
  have hkT : (k : ℝ) / T ≤ 1 := by
    rw [div_le_one hT0]; exact le_trans (by exact_mod_cast (by omega : k ≤ ⌊T⌋₊)) hfl
  have : ∀ r ∈ range m, |b r * Arr m (Bd r m) i l| ≤ Q * C * E * ((k : ℝ) / T) ^ (3 / 8 : ℝ) := by
    intro r hr
    rw [mem_range] at hr
    have g1 := hsize r hr i l h1
    have g2 := hb r hr
    have g3 : (k : ℝ) ^ ((m : ℝ) - 1 / 2 - r) = ((k : ℝ) / T) ^ ((m : ℝ) - 1 / 2 - r) * T ^ ((m : ℝ) - 1 / 2 - r) := by
      rw [← Real.mul_rpow (by positivity) hT0.le, div_mul_cancel₀ _ hT0.ne']
    have g4 : ((k : ℝ) / T) ^ ((m : ℝ) - 1 / 2 - r) ≤ ((k : ℝ) / T) ^ (3 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hkT (by linarith [hexp r hr])
    rw [abs_mul]
    calc _ ≤ |b r| * (C * (k : ℝ) ^ ((m : ℝ) - 1 / 2 - r)) := by gcongr
      _ = C * ((k : ℝ) / T) ^ ((m : ℝ) - 1 / 2 - r) * (|b r| * T ^ ((m : ℝ) - 1 / 2 - r)) := by rw [g3]; ring
      _ ≤ C * ((k : ℝ) / T) ^ (3 / 8 : ℝ) * (Q * E) := by gcongr
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_))
  rw [card_range, nsmul_eq_mul]; ring

end SquareRootGrowth.Diam.First
