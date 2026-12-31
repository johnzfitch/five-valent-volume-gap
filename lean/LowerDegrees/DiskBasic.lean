/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 5, the disk problem: the first coefficients of
`Θ_i`. Main results: `theta_zero_sq`, `theta_zero_le` (`Θ_i(0)² ≤ (13/20)/((i + s)(i + s + 1))`, `s = 33m/25`),
which replaces the limit of the grid moment identity, and `abs_theta_le`.
-/
import LowerDegrees.Defs

namespace LowerDegrees.Disk

open Finset

/-! ### The number `M` -/

theorem diskM_zero : diskM 0 = 1 := by unfold diskM; norm_num

theorem diskM_succ (m : ℕ) : diskM (m + 1) = diskM m * ((2 * m + 2) / (2 * m + 3)) := by
  have hd : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun y : ℝ => y * (1 - y ^ 2) ^ (m + 1))
      ((2 * (m : ℝ) + 3) * (1 - y ^ 2) ^ (m + 1) - (2 * m + 2) * (1 - y ^ 2) ^ m) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_sub 1
    have h2 := (hasDerivAt_id y).mul (h1.pow (m + 1))
    refine h2.congr_deriv ?_
    simp only [id, Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    ring
  have hi : ∀ k : ℕ, IntervalIntegrable (fun y : ℝ => (1 - y ^ 2) ^ k) MeasureTheory.volume (-1) 1 := fun k =>
    (by fun_prop : Continuous fun y : ℝ => (1 - y ^ 2) ^ k).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((hi (m + 1)).const_mul _).sub ((hi m).const_mul _))
  rw [intervalIntegral.integral_sub ((hi (m + 1)).const_mul _) ((hi m).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  norm_num at h
  unfold diskM
  have h3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  field_simp
  linarith

theorem diskM_pos (m : ℕ) : 0 < diskM m := by
  induction m with
  | zero => rw [diskM_zero]; norm_num
  | succ m ih => rw [diskM_succ]; positivity

/-! ### The products -/

theorem diskD_zero (m : ℕ) : diskD m 0 = 1 := by simp [diskD]
theorem diskD_succ (m j : ℕ) : diskD m (j + 1) = diskD m j * (((m : ℝ) + 1 / 2 + j) / (j + 1)) := by
  unfold diskD
  rw [prod_range_succ, Nat.factorial_succ]
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  push_cast; field_simp
theorem diskD_pos (m j : ℕ) : 0 < diskD m j := by
  unfold diskD
  exact div_pos (prod_pos fun k _ => by positivity) (by positivity)

theorem diskD_mono {m : ℕ} (hm : 1 ≤ m) : Monotone (diskD m) := by
  refine monotone_nat_of_le_succ fun j => ?_
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [diskD_succ]
  refine le_mul_of_one_le_right (diskD_pos m j).le ?_
  rw [le_div_iff₀ (by positivity)]; linarith

/-- `d_j ≤ (j + 1)^m`. -/
theorem diskD_le (m j : ℕ) : diskD m j ≤ ((j : ℝ) + 1) ^ m := by
  induction j with
  | zero => simp [diskD_zero]
  | succ j ih =>
    rw [diskD_succ]
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 : ((m : ℝ) + 1 / 2 + j) / (j + 1) ≤ (1 + 1 / ((j : ℝ) + 1)) ^ m := by
      refine le_trans ?_ (one_add_mul_le_pow (a := 1 / ((j : ℝ) + 1)) (by
        have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        linarith) m)
      rw [div_le_iff₀ hj]; field_simp; linarith
    calc _ ≤ ((j : ℝ) + 1) ^ m * (1 + 1 / ((j : ℝ) + 1)) ^ m := by gcongr
      _ = _ := by rw [← mul_pow]; congr 1; push_cast; field_simp

/-- `Q_i(m) = binom(2m, m) 16^{-m} (λ)_i² / ((2λ)_i i!)`. -/
noncomputable def diskQ (m i : ℕ) : ℝ :=
  (∏ k ∈ range m, ((2 * (k : ℝ) + 1) / (8 * (k + 1)))) *
    ∏ k ∈ range i, (((m : ℝ) + 1 / 2 + k) ^ 2 / ((2 * m + 1 + k) * (k + 1)))

theorem diskQ_pos (m i : ℕ) : 0 < diskQ m i :=
  mul_pos (prod_pos fun k _ => by positivity) (prod_pos fun k _ => by positivity)

theorem diskQ_succ (m i : ℕ) :
    diskQ m (i + 1) = diskQ m i * (((m : ℝ) + 1 / 2 + i) ^ 2 / ((2 * m + 1 + i) * (i + 1))) := by
  unfold diskQ; rw [prod_range_succ]; ring

theorem diskQ_step (m i : ℕ) :
    diskQ (m + 1) i = diskQ m i * (((m : ℝ) + 1 / 2 + i) ^ 2 / ((2 * m + 1 + i) * (2 * m + 2 + i))) := by
  induction i with
  | zero =>
    unfold diskQ; rw [prod_range_succ]; simp only [range_zero, prod_empty, Nat.cast_zero]
    field_simp; ring
  | succ i ih =>
    rw [diskQ_succ, diskQ_succ, ih]; push_cast; field_simp; ring

theorem diskQ_zero_le (i : ℕ) : diskQ 0 i * (i + 1 / 4) ≤ 13 / 40 := by
  have h : ∀ i : ℕ, diskQ 0 (i + 1) * ((i : ℝ) + 1 + 3 / 10) ≤ 13 / 40 := by
    intro i
    induction i with
    | zero => simp [diskQ]; norm_num
    | succ i ih =>
      refine le_trans ?_ ih
      rw [diskQ_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (diskQ_pos _ _).le
      push_cast
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ i := by positivity
      nlinarith [mul_nonneg this this]
  cases i with
  | zero => simp [diskQ]; norm_num
  | succ i =>
    refine le_trans ?_ (h i)
    refine mul_le_mul_of_nonneg_left ?_ (diskQ_pos _ _).le
    push_cast; linarith

/-- `Q_i(m) (i + λ²) ≤ 13/40`; the supremum is `1/π`. -/
theorem diskQ_le (m i : ℕ) : diskQ m i * (i + ((m : ℝ) + 1 / 2) ^ 2) ≤ 13 / 40 := by
  induction m with
  | zero => refine le_trans (le_of_eq ?_) (diskQ_zero_le i); norm_num
  | succ m ih =>
    rcases Nat.eq_zero_or_pos (m + i) with h0 | h0
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ i = 0 := by omega
      simp [diskQ]; norm_num
    refine le_trans ?_ ih
    rw [diskQ_step, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (diskQ_pos _ _).le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hi : (0 : ℝ) ≤ i := by positivity
    have hm : (0 : ℝ) ≤ m := by positivity
    have h1 : (1 : ℝ) ≤ m + i := by exact_mod_cast h0
    push_cast
    have key : ((i : ℝ) + ((m : ℝ) + 1 / 2) ^ 2) * ((2 * m + 1 + i) * (2 * m + 2 + i)) -
        ((m : ℝ) + 1 / 2 + i) ^ 2 * (i + ((m : ℝ) + 1 + 1 / 2) ^ 2) =
        (2 * (m : ℝ) + 1) ^ 2 / 16 * (8 * i * m + 4 * (i + m - 1) + 12 * m ^ 2 + 8 * m + 3) := by ring
    have : 0 ≤ (2 * (m : ℝ) + 1) ^ 2 / 16 * (8 * i * m + 4 * (i + m - 1) + 12 * m ^ 2 + 8 * m + 3) := by
      refine mul_nonneg (by positivity) ?_
      have := mul_nonneg hi hm
      nlinarith [sq_nonneg (m : ℝ)]
    linarith

/-! ### The first coefficients -/

theorem omega_pos {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : 0 < omega m i := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold omega; positivity

theorem diskC_pos (m i : ℕ) : 0 < diskC m i := by
  unfold diskC
  refine Real.sqrt_pos.2 (div_pos (by positivity) (mul_pos (by positivity) (prod_pos fun k _ => by positivity)))

theorem diskC_sq (m i : ℕ) : diskC m i ^ 2 =
    ((i : ℝ) + m + 1 / 2) * i.factorial / (((m : ℝ) + 1 / 2) * ∏ k ∈ range i, (2 * (m : ℝ) + 1 + k)) := by
  unfold diskC
  exact Real.sq_sqrt (div_pos (by positivity) (mul_pos (by positivity) (prod_pos fun k _ => by positivity))).le

theorem theta_zero (m i : ℕ) : diskTheta m i 0 = diskC m i * diskD m i / (2 ^ m * √(diskM m * omega m i)) := by
  simp [diskTheta, diskD_zero]

theorem theta_zero_pos {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : 0 < diskTheta m i 0 := by
  rw [theta_zero]
  exact div_pos (mul_pos (diskC_pos _ _) (diskD_pos _ _))
    (mul_pos (by positivity) (Real.sqrt_pos.2 (mul_pos (diskM_pos m) (omega_pos hm i))))

theorem prod_eq (m : ℕ) :
    2 * (∏ k ∈ range m, ((2 * (k : ℝ) + 1) / (8 * (k + 1)))) * ((m + 1 / 2) * (4 ^ m * diskM m)) = 1 := by
  induction m with
  | zero => simp [diskM_zero]
  | succ m ih =>
    refine Eq.trans ?_ ih; rw [prod_range_succ, diskM_succ]; push_cast; field_simp; ring

theorem theta_zero_sq {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    diskTheta m i 0 ^ 2 = 2 * diskQ m i * (i + (m + 1 / 2)) / omega m i := by
  have hM := diskM_pos m
  have hw := omega_pos hm i
  have hP : (∏ k ∈ range i, (2 * (m : ℝ) + 1 + k)) ≠ 0 := (prod_pos fun k _ => by positivity).ne'
  have hf : (i.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ∏ k ∈ range i, (((m : ℝ) + 1 / 2 + k) ^ 2 / ((2 * m + 1 + k) * (k + 1))) =
      (∏ k ∈ range i, ((m : ℝ) + 1 / 2 + k)) ^ 2 / ((∏ k ∈ range i, (2 * (m : ℝ) + 1 + k)) * i.factorial) := by
    rw [prod_div_distrib, prod_pow, prod_mul_distrib, ← prod_range_add_one_eq_factorial]; push_cast; rfl
  have h1 := prod_eq m
  have h4 : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [theta_zero, div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hM hw).le, h4, diskC_sq, diskQ, h2, diskD]
  set P := ∏ k ∈ range i, (2 * (m : ℝ) + 1 + k)
  set R := ∏ k ∈ range i, ((m : ℝ) + 1 / 2 + k)
  set S := ∏ k ∈ range m, ((2 * (k : ℝ) + 1) / (8 * (k + 1)))
  have hS : S = 1 / (2 * ((m + 1 / 2) * (4 ^ m * diskM m))) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [hS]
  field_simp
  ring

/-- The shift in the majorant. -/
theorem theta_zero_le {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : diskTheta m i 0 ^ 2 ≤
    13 / 20 * (1 / (i + 33 / 25 * m) - 1 / ((i + 1 : ℕ) + 33 / 25 * m)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hi : (0 : ℝ) ≤ i := by positivity
  have hw := omega_pos hm i
  have e : 1 / ((i : ℝ) + 33 / 25 * m) - 1 / ((i + 1 : ℕ) + 33 / 25 * m) =
      1 / ((i + 33 / 25 * m) * (i + 1 + 33 / 25 * m)) := by push_cast; field_simp; ring
  rw [theta_zero_sq hm, e, mul_one_div]
  by_cases h0 : m = 1 ∧ i = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp [diskQ, omega]; norm_num
  have hQ := diskQ_le m i
  have hq : diskQ m i ≤ 13 / 40 / (i + ((m : ℝ) + 1 / 2) ^ 2) := by rwa [le_div_iff₀ (by positivity)]
  have key : ((i : ℝ) + (m + 1 / 2)) * ((i + 33 / 25 * m) * (i + 1 + 33 / 25 * m)) ≤
      omega m i * (i + ((m : ℝ) + 1 / 2) ^ 2) := by
    unfold omega
    rcases Nat.lt_or_ge 1 m with h2 | h2
    · have h2 : (2 : ℝ) ≤ m := by exact_mod_cast h2
      have t := mul_nonneg hi hi
      have u1 : 0 ≤ (m : ℝ) ^ 2 - 16 / 25 * m - 1 / 4 := by nlinarith
      have u2 : 0 ≤ (m : ℝ) * (m + 1) + (2 * m + 1) * (m + 1 / 2) ^ 2 - (m + 1 / 2) * (66 / 25 * m + 1) -
          33 / 25 * m * (33 / 25 * m + 1) := by nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (m : ℝ))]
      have u3 : 0 ≤ (m : ℝ) * (m + 1) * (m + 1 / 2) - 33 / 25 * m * (33 / 25 * m + 1) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (m : ℝ))]
      have v1 := mul_nonneg u1 t
      have v2 := mul_nonneg u2 hi
      have v3 := mul_nonneg u3 (by linarith : (0 : ℝ) ≤ m + 1 / 2)
      nlinarith
    · obtain rfl : m = 1 := by omega
      have h1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
      push_cast; nlinarith [mul_nonneg hi hi]
  calc 2 * diskQ m i * (i + (m + 1 / 2)) / omega m i
      ≤ 2 * (13 / 40 / (i + ((m : ℝ) + 1 / 2) ^ 2)) * (i + (m + 1 / 2)) / omega m i := by gcongr
    _ = 13 / 20 * ((i : ℝ) + (m + 1 / 2)) / (omega m i * (i + ((m : ℝ) + 1 / 2) ^ 2)) := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

theorem sum_theta_zero_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ i ∈ range n, diskTheta m i 0 ^ 2 ≤ 65 / 132 / m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc _ ≤ ∑ i ∈ range n, 13 / 20 * (1 / ((i : ℝ) + 33 / 25 * m) - 1 / ((i + 1 : ℕ) + 33 / 25 * m)) :=
        sum_le_sum fun i _ => theta_zero_le hm i
    _ = 13 / 20 * (1 / (((0 : ℕ) : ℝ) + 33 / 25 * m) - 1 / ((n : ℝ) + 33 / 25 * m)) := by
        rw [← mul_sum, sum_range_sub' (fun i : ℕ => 1 / ((i : ℝ) + 33 / 25 * m))]
    _ ≤ 13 / 20 * (1 / (((0 : ℕ) : ℝ) + 33 / 25 * m)) := by
        have : 0 ≤ 1 / ((n : ℝ) + 33 / 25 * m) := by positivity
        linarith
    _ = _ := by push_cast; field_simp; ring

theorem summable_theta_zero {m : ℕ} (hm : 1 ≤ m) : Summable fun i => diskTheta m i 0 ^ 2 :=
  summable_of_sum_range_le (fun _ => sq_nonneg _) (sum_theta_zero_le hm)

theorem tsum_theta_zero_le {m : ℕ} (hm : 1 ≤ m) : ∑' i, diskTheta m i 0 ^ 2 ≤ 65 / 132 / m :=
  Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) (sum_theta_zero_le hm)

/-- All coefficients are bounded by the first one. -/
theorem abs_theta_le {m : ℕ} (hm : 1 ≤ m) (i n : ℕ) : |diskTheta m i n| ≤
    diskTheta m i 0 * ∑ k ∈ range (n + 1), (m.choose k : ℝ) * diskD m (n - k) := by
  have h0 : 0 < 2 ^ m * √(diskM m * omega m i) :=
    mul_pos (by positivity) (Real.sqrt_pos.2 (mul_pos (diskM_pos m) (omega_pos hm i)))
  rw [theta_zero, diskTheta, abs_div, abs_of_pos h0, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ h0.le
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  have hc := diskC_pos m i
  have h1 := diskD_pos m (n - k)
  split_ifs with h
  · have h2 := diskD_mono hm (Nat.sub_le i (n - k))
    rw [abs_of_pos (mul_pos (mul_pos hc h1) (diskD_pos _ _))]
    calc _ ≤ (m.choose k : ℝ) * (diskC m i * diskD m (n - k) * diskD m i) := by gcongr
      _ = _ := by ring
  · rw [abs_zero, mul_zero]
    have := diskD_pos m i
    positivity

theorem summable_theta {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : Summable fun i => diskTheta m i n ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    ((summable_theta_zero hm).mul_right ((∑ k ∈ range (n + 1), (m.choose k : ℝ) * diskD m (n - k)) ^ 2))
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_theta_le hm i n) 2

end LowerDegrees.Disk
