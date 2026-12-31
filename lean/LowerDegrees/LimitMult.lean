/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 5: `(1 - z)^{2m+1} ℋ_i(z)` has bounded absolute
coefficient sums, uniformly in `i`. With `F(r) = (1 - r)^{-λ} (1 - rz)^{-λ}` one has
`r (1 - z) = (1 - rz) - (1 - r)`, and `2m + 1 = 2λ` factors leave a convolution in which one side is summable.
-/
import LowerDegrees.DiskRef
import LowerDegrees.FirstConst

namespace LowerDegrees

open Finset PowerSeries

/-- The absolute coefficient sums of `f` are at most `C`. -/
def LimitL1 (f : ℝ⟦X⟧) (C : ℝ) : Prop := ∀ M, ∑ n ∈ range M, |coeff n f| ≤ C

theorem LimitL1.nonneg {f : ℝ⟦X⟧} {C : ℝ} (h : LimitL1 f C) : 0 ≤ C := by simpa using h 0

theorem LimitL1.sub {f g : ℝ⟦X⟧} {C D : ℝ} (h : LimitL1 f C) (h' : LimitL1 g D) : LimitL1 (f - g) (C + D) := by
  intro M
  refine le_trans ?_ (add_le_add (h M) (h' M))
  rw [← sum_add_distrib]
  exact sum_le_sum fun n _ => by rw [map_sub]; exact abs_sub _ _

theorem limit_coeff_sub_X (f : ℝ⟦X⟧) (n : ℕ) :
    coeff n ((1 - X) * f) = coeff n f - if n = 0 then 0 else coeff (n - 1) f := by
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul]

theorem LimitL1.mul_sub_X {f : ℝ⟦X⟧} {C : ℝ} (h : LimitL1 f C) : LimitL1 ((1 - X) * f) (2 * C) := by
  intro M
  have h2 : ∑ n ∈ range M, |if n = 0 then 0 else coeff (n - 1) f| ≤ C := by
    cases M with
    | zero => simpa using h.nonneg
    | succ M => rw [sum_range_succ']; simpa using h M
  calc _ ≤ ∑ n ∈ range M, (|coeff n f| + |if n = 0 then 0 else coeff (n - 1) f|) :=
        sum_le_sum fun n _ => by rw [limit_coeff_sub_X]; exact abs_sub _ _
    _ ≤ _ := by rw [sum_add_distrib]; linarith [h M]

/-- `(1 - z)^{-m-1/2}`. -/
noncomputable def limitD (m : ℕ) : ℝ⟦X⟧ := mk (diskD m)

theorem limit_diskD_step (m n : ℕ) : diskD (m + 1) n * (m + 1 / 2) = diskD m n * (m + 1 / 2 + n) := by
  induction n with
  | zero => simp [Disk.diskD_zero]
  | succ n ih =>
    rw [Disk.diskD_succ, Disk.diskD_succ]
    push_cast
    have : diskD (m + 1) n * ((m + 1 + 1 / 2 + n) / (n + 1)) * (m + 1 / 2) =
      (diskD (m + 1) n * (m + 1 / 2)) * ((m + 1 + 1 / 2 + n) / (n + 1)) := by ring
    rw [this, ih]; ring

theorem limitD_succ (m : ℕ) : (1 - X) * limitD (m + 1) = limitD m := by
  ext n
  rw [limit_coeff_sub_X]
  simp only [limitD, coeff_mk]
  have h0 : ((m : ℝ) + 1 / 2) ≠ 0 := by positivity
  cases n with
  | zero => simp [Disk.diskD_zero]
  | succ n =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    have e1 := limit_diskD_step m (n + 1)
    have e2 := limit_diskD_step m n
    have e3 := Disk.diskD_succ m n
    have e4 : diskD m (n + 1) * (n + 1) = diskD m n * (m + 1 / 2 + n) := by rw [e3]; field_simp
    refine mul_right_cancel₀ h0 ?_
    push_cast at e1
    linear_combination e1 - e2 + e4

theorem limitD_pow (m j : ℕ) : (1 - X) ^ j * limitD (m + j) = limitD m := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_assoc, ← add_assoc, limitD_succ, ih]

theorem limit_diskD_le {m m' : ℕ} (h : m ≤ m') (n : ℕ) : diskD m n ≤ diskD m' n := by
  unfold diskD
  have : (m : ℝ) ≤ m' := by exact_mod_cast h
  gcongr

/-- Below the critical exponent the coefficients are at most those of `(1 - z)^{-λ}`. -/
theorem limit_low {m j : ℕ} (h : j ≤ m) (n : ℕ) : |coeff n ((1 - X) ^ j * limitD m)| ≤ diskD m n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [limitD_pow, limitD, coeff_mk, abs_of_pos (Disk.diskD_pos _ _)]
  exact limit_diskD_le (by omega) n

/-- Above it they are summable. -/
theorem limit_high (m k : ℕ) : LimitL1 ((1 - X) ^ (m + 1 + k) * limitD m) (2 ^ k * 2) := by
  induction k with
  | zero =>
    have e : (1 - X) ^ (m + 1 + 0) * limitD m = (1 - X) * limitD 0 := by
      have := limitD_pow 0 m
      rw [zero_add] at this
      rw [add_zero, pow_succ', mul_assoc, this]
    rw [e, pow_zero, one_mul]
    have dec : ∀ n, diskD 0 (n + 1) ≤ diskD 0 n := fun n => by
      rw [Disk.diskD_succ]
      refine mul_le_of_le_one_right (Disk.diskD_pos _ _).le ?_
      rw [div_le_one (by positivity)]; push_cast; linarith
    have S : ∀ M, ∑ n ∈ range (M + 1), |coeff n ((1 - X) * limitD 0)| = 2 - diskD 0 M := by
      intro M
      induction M with
      | zero => simp [limit_coeff_sub_X, limitD, Disk.diskD_zero]; norm_num
      | succ M ih =>
        rw [sum_range_succ, ih, limit_coeff_sub_X, ite_eq_right (by omega), Nat.add_sub_cancel]
        simp only [limitD, coeff_mk]
        rw [abs_of_nonpos (by linarith [dec M])]; ring
    intro M
    cases M with
    | zero => simp
    | succ M => rw [S]; linarith [Disk.diskD_pos 0 M]
  | succ k ih =>
    have := ih.mul_sub_X
    rw [← mul_assoc, ← pow_succ'] at this
    rw [show m + 1 + (k + 1) = m + 1 + k + 1 by ring, show (2 : ℝ) ^ (k + 1) * 2 = 2 * (2 ^ k * 2) by ring]
    exact this

/-- `[r^n] α(r) β(rz)`. -/
noncomputable def limitT (α β : ℝ⟦X⟧) (n : ℕ) : ℝ⟦X⟧ :=
  mk fun b => if b ≤ n then coeff (n - b) α * coeff b β else 0

theorem limitT_step (α β : ℝ⟦X⟧) (n : ℕ) :
    (1 - X) * limitT α β n = limitT α ((1 - X) * β) (n + 1) - limitT ((1 - X) * α) β (n + 1) := by
  ext b
  rw [limit_coeff_sub_X, map_sub]
  simp only [limitT, coeff_mk, limit_coeff_sub_X]
  rcases b with _ | b
  · simp; ring
  · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
    rcases lt_trichotomy b n with h | rfl | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      have i1 : b + 1 ≤ b + k + 1 := by omega
      have i2 : b ≤ b + k + 1 := by omega
      have i3 : b + 1 ≤ b + k + 1 + 1 := by omega
      simp only [i1, i2, i3, ite_true, show b + k + 1 - (b + 1) = k by omega,
        show b + k + 1 - b = k + 1 by omega, show b + k + 1 + 1 - (b + 1) = k + 1 by omega, Nat.add_sub_cancel,
        ite_eq_right (Nat.succ_ne_zero k)]
      ring
    · simp; ring
    · have i1 : ¬ b + 1 ≤ n := by omega
      have i2 : ¬ b ≤ n := by omega
      have i3 : ¬ b + 1 ≤ n + 1 := by omega
      simp [i1, i2, i3]

theorem limitT_L1 {α β : ℝ⟦X⟧} {n : ℕ} {A B : ℝ} (hA : ∀ a ≤ n, |coeff a α| ≤ A) (hA0 : 0 ≤ A)
    (hB : LimitL1 β B) : LimitL1 (limitT α β n) (A * B) := by
  intro M
  calc _ ≤ ∑ b ∈ range M, A * |coeff b β| := sum_le_sum fun b _ => by
        simp only [limitT, coeff_mk]
        split_ifs with h
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA _ (by omega)) (abs_nonneg _)
        · rw [abs_zero]; positivity
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hB M) hA0

theorem limitT_L1' {α β : ℝ⟦X⟧} {n : ℕ} {A B : ℝ} (hA : ∀ a ≤ n, |coeff a β| ≤ A) (hA0 : 0 ≤ A)
    (hB : LimitL1 α B) : LimitL1 (limitT α β n) (A * B) := by
  have h := limitT_L1 hA hA0 hB
  have e : ∀ b, |coeff b (limitT α β n)| ≤ if b ≤ n then A * |coeff (n - b) α| else 0 := fun b => by
    simp only [limitT, coeff_mk]
    split_ifs with h
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hA _ h) (abs_nonneg _)
    · simp
  intro M
  calc _ ≤ ∑ b ∈ range M, (if b ≤ n then A * |coeff (n - b) α| else 0) := sum_le_sum fun b _ => e b
    _ ≤ ∑ b ∈ range (n + 1), A * |coeff (n - b) α| := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun _ _ _ => by positivity
      have := (mem_filter.1 hb).2
      exact mem_range.2 (by omega)
    _ = A * ∑ b ∈ range (n + 1), |coeff b α| := by
      rw [mul_sum, ← sum_range_reflect]
      refine sum_congr rfl fun b hb => ?_
      have := mem_range.1 hb
      rw [show n - (n + 1 - 1 - b) = b by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB _) hA0

theorem limit_mult_aux {m : ℕ} (hm : 1 ≤ m) : ∀ p j k : ℕ, p + j + k = 2 * m + 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    LimitL1 ((1 - X) ^ p * limitT ((1 - X) ^ j * limitD m) ((1 - X) ^ k * limitD m) n) (C * diskD m (n + p)) := by
  intro p
  induction p with
  | zero =>
    intro j k h
    rcases le_total j m with hj | hj
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m + 1 ≤ k)
      refine ⟨2 ^ q * 2, by positivity, fun n => ?_⟩
      rw [pow_zero, one_mul, mul_comm (2 ^ q * 2) (diskD _ _), add_zero]
      exact limitT_L1 (fun a ha => (limit_low hj a).trans (Disk.diskD_mono hm ha)) (Disk.diskD_pos _ _).le (limit_high m q)
    · rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
      · have : j = m := by omega
        subst this
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (by omega : j + 1 ≤ k)
        refine ⟨2 ^ q * 2, by positivity, fun n => ?_⟩
        rw [pow_zero, one_mul, mul_comm (2 ^ q * 2) (diskD _ _), add_zero]
        exact limitT_L1 (fun a ha => (limit_low le_rfl a).trans (Disk.diskD_mono hm ha)) (Disk.diskD_pos _ _).le
          (limit_high j q)
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj'
        refine ⟨2 ^ q * 2, by positivity, fun n => ?_⟩
        rw [pow_zero, one_mul, mul_comm (2 ^ q * 2) (diskD _ _), add_zero]
        exact limitT_L1' (fun a ha => (limit_low (by omega : k ≤ m) a).trans (Disk.diskD_mono hm ha))
          (Disk.diskD_pos _ _).le (limit_high m q)
  | succ p ih =>
    intro j k h
    obtain ⟨C₁, h1, H1⟩ := ih j (k + 1) (by omega)
    obtain ⟨C₂, h2, H2⟩ := ih (j + 1) k (by omega)
    refine ⟨C₁ + C₂, by positivity, fun n => ?_⟩
    have := (H1 (n + 1)).sub (H2 (n + 1))
    rw [← mul_sub, pow_succ' _ k, pow_succ' _ j, mul_assoc, mul_assoc, ← limitT_step, ← mul_assoc, ← pow_succ,
      ← add_mul, show n + 1 + p = n + (p + 1) by ring] at this
    exact this

/-- `[z^j] ℋ_i(z)`. -/
noncomputable def limitH (m i j : ℕ) : ℝ := if j ≤ i then diskC m i * diskD m j * diskD m (i - j) else 0

theorem limit_diskD_fst (m j : ℕ) : diskD m j = fstd m j := by
  induction j with
  | zero => rw [fstd_zero, Disk.diskD_zero]
  | succ j ih =>
    rw [Disk.diskD_succ, ih, mul_div_assoc', div_eq_iff (by positivity), fstd_succ]; ring

theorem limit_diskC_fst {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : diskC m i = fstζ m i / fstd m i := by
  have p1 : 0 < fstζ m i / fstd m i := div_pos (fstζ_pos hm i) (fstd_pos m i)
  refine (sq_eq_sq₀ (Disk.diskC_pos m i).le p1.le).1 ?_
  induction i with
  | zero =>
    have : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [Disk.diskC_sq]; simp only [fstζ, fstd_zero, prod_range_zero, Nat.cast_zero, Nat.factorial_zero, Nat.cast_one]
    field_simp; ring
  | succ i ih =>
    have ih := ih (div_pos (fstζ_pos hm i) (fstd_pos m i))
    rw [Disk.diskC_sq] at ih ⊢
    have z : fstζ m (i + 1) ^ 2 = fstζ m i ^ 2 / fsth m (i + 1) := by
      unfold fstζ
      rw [prod_range_succ, mul_pow, div_pow, Real.sq_sqrt (fsth_pos hm i).le]; ring
    have d : fstd m (i + 1) = fstd m i * (i + m + 1 / 2) / (i + 1) := by
      rw [eq_div_iff (by positivity), fstd_succ]
    have d0 := (fstd_pos m i).ne'
    rw [div_pow] at ih ⊢
    rw [z, d, prod_range_succ, Nat.factorial_succ]
    have P : (0 : ℝ) < ∏ k ∈ range i, (2 * (m : ℝ) + 1 + k) := prod_pos fun k _ => by positivity
    have f0 : (0 : ℝ) < i.factorial := by positivity
    have e : fstζ m i ^ 2 = ((i : ℝ) + m + 1 / 2) * i.factorial /
        ((m + 1 / 2) * ∏ k ∈ range i, (2 * (m : ℝ) + 1 + k)) * fstd m i ^ 2 := by
      rw [ih, div_mul_cancel₀ _ (pow_ne_zero 2 d0)]
    rw [e]
    unfold fsth
    push_cast
    have q : ((i : ℝ) + 1 + m) ^ 2 - 1 / 4 = (i + m + 1 / 2) * (i + 1 + m + 1 / 2) := by ring
    rw [q]
    field_simp
    ring

/-- **The multiplier bound.** -/
theorem limit_mult {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    LimitL1 ((1 - X) ^ (2 * m + 1) * PowerSeries.mk (limitH m i)) C := by
  obtain ⟨C, h0, H⟩ := limit_mult_aux hm (2 * m + 1) 0 0 (by omega)
  have gr : ∀ i p, diskD m (i + p) ≤ diskD m i * (m + 1) ^ p := by
    intro i p
    induction p with
    | zero => simp
    | succ p ih =>
      rw [← add_assoc, Disk.diskD_succ, pow_succ, ← mul_assoc]
      refine mul_le_mul ih ?_ (by positivity) (mul_nonneg (Disk.diskD_pos _ _).le (by positivity))
      rw [div_le_iff₀ (by positivity)]
      push_cast
      have : (0 : ℝ) ≤ (m : ℝ) * (i + p) := by positivity
      nlinarith
  refine ⟨C * (Real.exp (2 * m ^ 2) * (m + 1) ^ (2 * m + 1)), by positivity, fun i M => ?_⟩
  have e : (1 - X) ^ (2 * m + 1) * PowerSeries.mk (limitH m i) =
      PowerSeries.C (diskC m i) * ((1 - X) ^ (2 * m + 1) *
        limitT ((1 - X) ^ 0 * limitD m) ((1 - X) ^ 0 * limitD m) i) := by
    rw [← mul_assoc, mul_comm (PowerSeries.C _), mul_assoc]
    congr 1
    ext n
    rw [coeff_C_mul]
    simp only [pow_zero, one_mul, limitT, limitD, coeff_mk, limitH]
    split_ifs <;> ring
  have c0 := Disk.diskC_pos m i
  have := H i M
  rw [e]
  simp only [coeff_C_mul, abs_mul, abs_of_pos c0]
  rw [← mul_sum]
  have dz : diskC m i * diskD m i ≤ Real.exp (2 * m ^ 2) := by
    rw [limit_diskC_fst hm, limit_diskD_fst, div_mul_cancel₀ _ (fstd_pos m i).ne']; exact fstζ_le hm i
  calc _ ≤ diskC m i * (C * (diskD m i * (m + 1) ^ (2 * m + 1))) :=
        mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left (gr _ _) h0)) c0.le
    _ = C * (diskC m i * diskD m i * (m + 1) ^ (2 * m + 1)) := by ring
    _ ≤ _ := by gcongr

end LowerDegrees
