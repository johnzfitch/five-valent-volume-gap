/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 2.4: `‖F_{P+1}‖ < ‖F_P‖` for `P ≥ 2`,
and the value of `‖F_2‖`.
-/
import SharpHalfGap.Kernel

namespace SharpHalfGap

open Matrix Finset

/-- The harmonic number `H_n`. -/
noncomputable def hh (n : ℕ) : ℝ := ∑ j ∈ range n, 1 / ((j : ℝ) + 1)

lemma hh_ge (n : ℕ) : 3 * ((n : ℝ) + 2) / (n + 6) ≤ hh (n + 1) := by
  induction n with
  | zero => simp [hh]; norm_num
  | succ n ih =>
    rw [hh, sum_range_succ, ← hh]
    have h : 3 * (((n + 1 : ℕ) : ℝ) + 2) / ((n + 1 : ℕ) + 6) ≤
        3 * ((n : ℝ) + 2) / (n + 6) + 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [← sub_nonneg]
      have : 3 * ((n : ℝ) + 2) / (n + 6) + 1 / ((n : ℝ) + 1 + 1) - 3 * ((n : ℝ) + 1 + 2) / (n + 1 + 6) =
          ((n : ℝ) ^ 2 + n + 18) / ((n + 6) * (n + 2) * (n + 7)) := by
        field_simp
        ring
      rw [this]
      positivity
    linarith

/-- The squared norm of the last row of `F_{P+1}`. -/
lemma last_row (P : ℕ) : ∑ j ∈ range (P + 1), kF (P + 1) P j ^ 2 =
    2 * hh (P + 1) / ((P + 1) * (2 * P + 3) * (P + 2)) := by
  have e : ∀ j ∈ range (P + 1), kF (P + 1) P j ^ 2 =
      1 / (((P : ℝ) + 1) * (2 * P + 3) * (P + 2)) *
        (1 / ((j : ℝ) + 1) + 1 / (((P + 1 - 1 - j : ℕ) : ℝ) + 1)) := by
    intro j hj
    have hj' : j ≤ P := by rw [mem_range] at hj; omega
    rw [kF_sq hj' (by omega), uu, vv, Nat.add_sub_cancel, Nat.cast_sub hj']
    have h1 : (j : ℝ) ≤ P := by exact_mod_cast hj'
    have h2 : (P : ℝ) - j + 1 ≠ 0 := by linarith
    have h3 : (P : ℝ) + 1 + 1 - (j + 1) ≠ 0 := by linarith
    have h4 : (P : ℝ) + 1 + 1 + (P + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [sum_congr rfl e, ← mul_sum, sum_add_distrib,
    sum_range_reflect (fun j => 1 / ((j : ℝ) + 1)) (P + 1), hh]
  ring

/-- The first column of `F_P`. -/
lemma column_ge {P : ℕ} (hP : 0 < P) : (hh (P + 1) - 1) / (P * (P + 1)) ≤ nF P ^ 2 := by
  refine le_trans ?_ (first_column_le hP)
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have e : ∀ i ∈ range P, 1 / ((P : ℝ) * (P + 1)) * (1 / ((i : ℝ) + 1) - 1 / (P + 2)) ≤
      kF P i 0 ^ 2 := by
    intro i _
    rw [kF_sq i.zero_le hP, uu, vv]
    have : 1 / (((i : ℝ) + 1) * (P + 1 + (i + 1)) * ((((0 : ℕ) : ℝ) + 1) * (P + 1 - (((0 : ℕ) : ℝ) + 1)))) =
        1 / ((P : ℝ) * (P + 1)) * (1 / ((i : ℝ) + 1) - 1 / (P + 2 + i)) := by
      have h3 : (P : ℝ) + 1 - 1 ≠ 0 := by linarith
      simp only [Nat.cast_zero, zero_add]
      have h4 : (P : ℝ) + 1 + (i + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  refine le_trans ?_ (sum_le_sum e)
  rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hh, sum_range_succ, ← hh,
    div_eq_mul_one_div, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : (P : ℝ) * (1 / (P + 2)) + 1 / (P + 1) ≤ 1 := by
    rw [← sub_nonneg]
    have : 1 - ((P : ℝ) * (1 / (P + 2)) + 1 / (P + 1)) = P / ((P + 2) * (P + 1)) := by
      field_simp
      ring
    rw [this]
    positivity
  linarith

/-- The factor `1 - ε = (1 - 1/(2M)) (1 - 1/M)`, `M = P + 1`. -/
noncomputable def th (P : ℕ) : ℝ := (2 * P + 1) * P / (2 * (P + 1) ^ 2)

lemma th_nonneg (P : ℕ) : 0 ≤ th P := by unfold th; positivity

/-- The old block contracts entrywise. -/
lemma kF_succ_le {P i j : ℕ} (hi : i < P) (hj : j < P) :
    kF (P + 1) i j ≤ √(th P) * kF P i j := by
  by_cases hij : j ≤ i
  · refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (kF_nonneg _ _ _))
    rw [mul_pow, Real.sq_sqrt (th_nonneg P), kF_sq hij hj, kF_sq hij (by omega), th]
    have hi' : (i : ℝ) + 1 ≤ P := by exact_mod_cast hi
    have hj' : (j : ℝ) + 1 ≤ P := by exact_mod_cast hj
    have h1 := uu_pos P i
    have h2 := vv_pos hj
    have h3 := uu_pos (P + 1) i
    have h4 := vv_pos (show j < P + 1 by omega)
    have hP : (0 : ℝ) < P := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [mul_one_div, div_div, div_le_div_iff₀ (mul_pos h3 h4) (by positivity), one_mul]
    have a1 : (2 * P + 2) * uu P i ≤ (2 * P + 1) * uu (P + 1) i := by
      unfold uu; push_cast; nlinarith
    have a2 : (P + 1) * vv P j ≤ P * vv (P + 1) j := by
      unfold vv; push_cast; nlinarith
    calc 2 * ((P : ℝ) + 1) ^ 2 * (uu P i * vv P j)
        = ((2 * P + 2) * uu P i) * ((P + 1) * vv P j) := by ring
      _ ≤ ((2 * P + 1) * uu (P + 1) i) * (P * vv (P + 1) j) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = _ := by ring
  · rw [kF, kF, ite_eq_right hij, ite_eq_right hij, mul_zero]

/-- **Section 2.4.** `‖F_{P+1}‖ < ‖F_P‖` for `P ≥ 1`; the paper needs it for `P ≥ 2`. -/
theorem nF_succ_lt {P : ℕ} (hP : 0 < P) : nF (P + 1) < nF P := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  set τ : ℝ := 2 * hh (P + 1) / ((P + 1) * (2 * P + 3) * (P + 2)) with hτ
  have hh1 := hh_ge P
  have hH : 0 < hh (P + 1) := lt_of_lt_of_le (by positivity) hh1
  have hN := column_ge hP
  have key : τ < (1 - th P) * nF P ^ 2 := by
    have h1 : 0 < 1 - th P := by
      have : 1 - th P = (3 * P + 2) / (2 * (P + 1) ^ 2) := by unfold th; field_simp; ring
      rw [this]; positivity
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hN h1.le)
    rw [hτ, ← sub_pos]
    have : (1 - th P) * ((hh (P + 1) - 1) / (P * (P + 1))) -
        2 * hh (P + 1) / ((P + 1) * (2 * P + 3) * (P + 2)) =
        (hh (P + 1) * (2 * P ^ 3 + 17 * P ^ 2 + 28 * P + 12) -
          (6 * P ^ 3 + 25 * P ^ 2 + 32 * P + 12)) /
          (2 * P * (P + 1) ^ 3 * (2 * P + 3) * (P + 2)) := by
      unfold th; field_simp; ring
    rw [this]
    refine div_pos ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)] at hh1
    have h2 := mul_le_mul_of_nonneg_right hh1
      (show (0 : ℝ) ≤ 2 * P ^ 3 + 17 * P ^ 2 + 28 * P + 12 by positivity)
    have h3 : (0 : ℝ) < 2 * P ^ 3 + 4 * P ^ 2 := by positivity
    refine pos_of_mul_pos_left (b := (P : ℝ) + 6) ?_ (by positivity)
    nlinarith
  have hτ0 : 0 ≤ τ := by positivity
  have hC : 0 ≤ th P * nF P ^ 2 + τ := add_nonneg (mul_nonneg (th_nonneg P) (sq_nonneg _)) hτ0
  have hle : nF (P + 1) ≤ √(th P * nF P ^ 2 + τ) := by
    refine nF_le (Real.sqrt_nonneg _) fun x => ?_
    rw [Real.sq_sqrt hC, sum_range_succ _ P, add_mul]
    refine add_le_add ?_ ?_
    · calc ∑ i ∈ range P, (∑ j ∈ range (P + 1), kF (P + 1) i j * x j) ^ 2
          ≤ ∑ i ∈ range P, th P * (∑ j ∈ range P, kF P i j * |x j|) ^ 2 := by
            refine sum_le_sum fun i hi => ?_
            rw [mem_range] at hi
            rw [sum_range_succ, show kF (P + 1) i P = 0 from ite_eq_right (by omega), zero_mul,
              add_zero, ← sq_abs]
            have : |∑ j ∈ range P, kF (P + 1) i j * x j| ≤
                √(th P) * ∑ j ∈ range P, kF P i j * |x j| := by
              refine (abs_sum_le_sum_abs _ _).trans ?_
              rw [mul_sum]
              refine sum_le_sum fun j hj => ?_
              rw [abs_mul, abs_of_nonneg (kF_nonneg _ _ _), ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (kF_succ_le hi (mem_range.1 hj)) (abs_nonneg _)
            refine (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (le_of_eq ?_)
            rw [mul_pow, Real.sq_sqrt (th_nonneg P)]
        _ ≤ th P * (nF P ^ 2 * ∑ j ∈ range P, x j ^ 2) := by
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (th_nonneg P)
            simpa only [sq_abs] using kF_bound P fun j => |x j|
        _ ≤ _ := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (th_nonneg P) (sq_nonneg _))
            rw [sum_range_succ]
            exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [hτ, ← last_row]
      exact sum_mul_sq_le_sq_mul_sq _ _ _
  refine lt_of_le_of_lt hle ?_
  rw [Real.sqrt_lt' (nF_pos hP)]
  linarith

/-- `‖F_2‖² = (9 + √41) / 80`. -/
theorem nF_two : nF 2 = √((9 + √41) / 80) := by
  have h41 : √41 ^ 2 = (41 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs : 0 < √(41 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have e00 : kF 2 0 0 ^ 2 = 1 / 8 := by rw [kF_sq le_rfl (by norm_num)]; norm_num [uu, vv]
  have e10 : kF 2 1 0 ^ 2 = 1 / 20 := by rw [kF_sq (by norm_num) (by norm_num)]; norm_num [uu, vv]
  have e11 : kF 2 1 1 = kF 2 1 0 := by
    rw [kF, kF, ite_eq_left le_rfl, ite_eq_left (by norm_num)]; norm_num [uu, vv]
  have e01 : kF 2 0 1 = 0 := ite_eq_right (by norm_num)
  have hform : ∀ x : ℕ → ℝ, ∑ i ∈ range 2, (∑ j ∈ range 2, kF 2 i j * x j) ^ 2 =
      1 / 8 * x 0 ^ 2 + 1 / 20 * (x 0 + x 1) ^ 2 := fun x => by
    simp only [sum_range_succ, sum_range_zero, zero_add, e01, e11, zero_mul, add_zero]
    rw [← e00, ← e10]; ring
  refine le_antisymm (nF_le (Real.sqrt_nonneg _) fun x => ?_) ?_
  · rw [hform, Real.sq_sqrt (by positivity)]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    have : (√41 - 5) * ((9 + √41) / 80 * (x 0 ^ 2 + x 1 ^ 2) -
        (1 / 8 * x 0 ^ 2 + 1 / 20 * (x 0 + x 1) ^ 2)) =
        1 / 80 * ((√41 - 5) * x 0 - 4 * x 1) ^ 2 := by
      linear_combination (1 / 80 * x 1 ^ 2) * h41
    have h5 : 0 < √41 - 5 := by nlinarith
    have h6 : 0 ≤ (√41 - 5) * ((9 + √41) / 80 * (x 0 ^ 2 + x 1 ^ 2) -
        (1 / 8 * x 0 ^ 2 + 1 / 20 * (x 0 + x 1) ^ 2)) := by rw [this]; positivity
    linarith [nonneg_of_mul_nonneg_right h6 h5]
  · rw [← Real.sqrt_sq (nF_nonneg 2)]
    refine Real.sqrt_le_sqrt ?_
    have h := kF_bound 2 fun j => if j = 0 then 4 else √41 - 5
    rw [hform] at h
    simp only [sum_range_succ, sum_range_zero, zero_add, ite_true, one_ne_zero, ite_false] at h
    have h7 : 0 < (4 : ℝ) ^ 2 + (√41 - 5) ^ 2 := by positivity
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h) h7
    linear_combination (√41 - 5) / 80 * h41

end SharpHalfGap
