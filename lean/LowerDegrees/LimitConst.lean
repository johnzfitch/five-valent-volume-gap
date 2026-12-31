/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 5, the limit (5.3) of the target: with the frozen
first layer `b_i°` of Lemma 2.1, `∑_i b_i° ℋ_i(z) = 2^m √M (1 - z)^{-m}`. The paper finds the limit by one step
of the transfer at a time; here the coefficients are summed by telescoping.
-/
import LowerDegrees.LimitMult
import LowerDegrees.FirstTransfer

namespace LowerDegrees

open Finset Filter Topology

/-- `1 / (x (x + 1) ⋯ (x + m))`. -/
noncomputable def limitG (m x : ℕ) : ℝ := (∏ t ∈ range (m + 1), ((x : ℝ) + t))⁻¹

theorem limitG_pos (m : ℕ) {x : ℕ} (hx : 1 ≤ x) : 0 < limitG m x := by
  have : (0 : ℝ) < x := by exact_mod_cast hx
  exact inv_pos.2 (prod_pos fun k _ => by positivity)

theorem limitG_succ (m : ℕ) {x : ℕ} (hx : 1 ≤ x) : limitG m (x + 1) = limitG m x * (x / (x + m + 1)) := by
  have h0 : (0 : ℝ) < x := by exact_mod_cast hx
  unfold limitG
  have h1 : (∏ k ∈ range (m + 1), ((x : ℝ) + k)) * (x + m + 1) =
      x * ∏ k ∈ range (m + 1), (((x + 1 : ℕ) : ℝ) + k) := by
    have e1 := prod_range_succ (fun k : ℕ => (x : ℝ) + k) (m + 1)
    have e2 := prod_range_succ' (fun k : ℕ => (x : ℝ) + k) (m + 1)
    push_cast at e1 e2 ⊢
    rw [add_assoc (x : ℝ) m 1, ← e1, e2, add_zero, mul_comm]
    congr 1
    exact prod_congr rfl fun k _ => by ring
  have p1 : (∏ k ∈ range (m + 1), ((x : ℝ) + k)) ≠ 0 := (prod_pos fun k _ => by positivity).ne'
  have p2 : (∏ k ∈ range (m + 1), (((x + 1 : ℕ) : ℝ) + k)) ≠ 0 := (prod_pos fun k _ => by positivity).ne'
  have p3 : (x : ℝ) + m + 1 ≠ 0 := by positivity
  field_simp
  linarith

theorem limitG_le (m : ℕ) {x k : ℕ} (h : k + 1 ≤ x) : limitG m x ≤ (((k : ℝ) + 1) ^ (m + 1))⁻¹ := by
  have h0 : (k : ℝ) + 1 ≤ x := by exact_mod_cast h
  unfold limitG
  refine inv_anti₀ (by positivity) ?_
  calc ((k : ℝ) + 1) ^ (m + 1) = ∏ _k ∈ range (m + 1), ((k : ℝ) + 1) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun t _ => by
      linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

/-! ### The sum `V(N) = ∑_k d_k / ((N + k) ⋯ (N + k + m))` -/

theorem limit_dG_le (m : ℕ) {x k : ℕ} (h : k + 1 ≤ x) :
    diskD m k * limitG m x ≤ 2 ^ m * (firstP k * (1 / ((k : ℝ) + 1))) := by
  rw [limit_diskD_fst]
  have h1 := fstd_le m k
  have h2 := fstd_half k
  have p := firstP_pos k
  calc _ ≤ (2 * ((k : ℝ) + 1)) ^ m * firstP k * (((k : ℝ) + 1) ^ (m + 1))⁻¹ :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (limitG_le m h)
          (limitG_pos m (by omega)).le (by positivity)
    _ = _ := by rw [mul_pow, pow_succ]; field_simp

theorem limit_dG_nonneg (m : ℕ) {x : ℕ} (k : ℕ) (h : 1 ≤ x) : 0 ≤ diskD m k * limitG m x :=
  (mul_pos (Disk.diskD_pos m k) (limitG_pos m h)).le

noncomputable def limitV (m N : ℕ) : ℝ := ∑' k, diskD m k * limitG m (N + k)

theorem limitV_hasSum (m : ℕ) {N : ℕ} (hN : 1 ≤ N) : HasSum (fun k => diskD m k * limitG m (N + k)) (limitV m N) := by
  have s : Summable fun k : ℕ => firstP k * (1 / ((k : ℝ) + 1)) :=
    summable_of_sum_range_le (c := 3) (fun k => by have := firstP_pos k; positivity) firstP_sum_three
  exact (Summable.of_nonneg_of_le (fun k => limit_dG_nonneg m k (by omega)) (fun k => limit_dG_le m (by omega))
    (s.mul_left (2 ^ m))).hasSum

theorem limit_edge (m N : ℕ) : Tendsto (fun K : ℕ => (K : ℝ) * (diskD m K * limitG m (N + K))) atTop (𝓝 0) := by
  have h : Tendsto (fun K : ℕ => 2 ^ m * firstP K) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
    rw [Real.sqrt_zero] at this
    have e : (fun K : ℕ => √(1 / ((K : ℝ) + 1))) = firstP := by funext K; rw [firstP, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [e] at this
    simpa using this.const_mul (2 ^ m)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with K hK
    exact mul_nonneg (Nat.cast_nonneg K) (limit_dG_nonneg m K (by omega))
  · filter_upwards [eventually_ge_atTop 1] with K hK
    rw [limit_diskD_fst]
    have h1 := fstd_le m K
    have h2 := fstd_half K
    have p := firstP_pos K
    have k0 : (0 : ℝ) < K := by exact_mod_cast hK
    have g : limitG m (N + K) ≤ ((K : ℝ) * ((K : ℝ) + 1) ^ m)⁻¹ := by
      unfold limitG
      refine inv_anti₀ (by positivity) ?_
      rw [prod_range_succ']
      push_cast
      rw [mul_comm]
      have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      refine mul_le_mul ?_ (by linarith) k0.le (prod_nonneg fun _ _ => by positivity)
      calc ((K : ℝ) + 1) ^ m = ∏ _k ∈ range m, ((K : ℝ) + 1) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun t _ => by
          linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    calc _ ≤ (K : ℝ) * ((2 * ((K : ℝ) + 1)) ^ m * firstP K * ((K : ℝ) * ((K : ℝ) + 1) ^ m)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) g
            (limitG_pos m (by omega)).le (by positivity)) k0.le
      _ = _ := by rw [mul_pow]; field_simp

theorem limitV_succ (m : ℕ) {N : ℕ} (hN : 1 ≤ N) : limitV m (N + 1) = limitV m N * (N / (N + 1 / 2)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := ((limitV_hasSum m (by omega : 1 ≤ N + 1)).mul_left ((N : ℝ) + 1 / 2)).sub
    ((limitV_hasSum m hN).mul_left (N : ℝ))
  have h2 : ∀ K, ∑ k ∈ range K, (((N : ℝ) + 1 / 2) * (diskD m k * limitG m (N + 1 + k)) -
      N * (diskD m k * limitG m (N + k))) = -(K * (diskD m K * limitG m (N + K))) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih, show N + 1 + K = (N + K) + 1 by ring, show N + (K + 1) = (N + K) + 1 by ring,
        limitG_succ m (by omega), Disk.diskD_succ]
      push_cast
      field_simp
      ring
  have h4 := h1.tendsto_sum_nat
  simp only [h2] at h4
  have h5 := tendsto_nhds_unique h4 (by simpa using (limit_edge m N).neg)
  field_simp
  linarith

theorem limit_asc (p n : ℕ) : (∏ t ∈ range n, ((p : ℝ) + 1 + t)) * p.factorial = (p + n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_right_comm, ih, ← add_assoc, Nat.factorial_succ]; push_cast; ring

theorem limitG_one (m : ℕ) : limitG m 1 * (m + 1).factorial = 1 := by
  have := limit_asc 0 (m + 1)
  unfold limitG
  simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one] at this ⊢
  rw [this]
  exact inv_mul_cancel₀ (by positivity)

theorem limitV_one (m : ℕ) : limitV m 1 * m.factorial = 2 := by
  have h2 : ∀ K, ∑ k ∈ range (K + 1), 1 / 2 * (diskD m k * limitG m (1 + k)) =
      1 / m.factorial - ((K + 1 : ℕ) : ℝ) * (diskD m (K + 1) * limitG m (0 + (K + 1))) := by
    intro K
    induction K with
    | zero =>
      have g := limitG_one m
      have f0 : (0 : ℝ) < m.factorial := by positivity
      rw [Nat.factorial_succ] at g
      push_cast at g
      have : limitG m 1 = 1 / ((m + 1) * m.factorial) := by rw [eq_div_iff (by positivity)]; exact g
      simp [Disk.diskD_zero, Disk.diskD_succ]
      rw [this]; field_simp; ring
    | succ K ih =>
      rw [sum_range_succ, ih, show 1 + (K + 1) = K + 1 + 1 by ring, show 0 + (K + 1 + 1) = K + 1 + 1 by ring, zero_add,
        limitG_succ m (by omega : 1 ≤ K + 1), Disk.diskD_succ m (K + 1)]
      push_cast
      field_simp
      ring
  have h4 := (tendsto_add_atTop_iff_nat 1).2 ((limitV_hasSum m le_rfl).mul_left (1 / 2)).tendsto_sum_nat
  simp only [h2] at h4
  have h5 := tendsto_nhds_unique h4 (((tendsto_add_atTop_iff_nat 1).2 (limit_edge m 0)).const_sub (1 / (m.factorial : ℝ)))
  have f0 : (0 : ℝ) < m.factorial := by positivity
  field_simp at h5
  linarith

theorem limitV_choose {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    diskD m n * limitV m (n + m) = limitV m m * ((n + m - 1).choose (m - 1) : ℕ) := by
  induction n with
  | zero => simp [Disk.diskD_zero]
  | succ n ih =>
    have hc : (((n + 1 + m - 1).choose (m - 1) : ℕ) : ℝ) * (n + 1) = (n + m) * ((n + m - 1).choose (m - 1) : ℕ) := by
      obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      have h4 := Nat.choose_mul_succ_eq (n + p) p
      rw [show n + 1 + (p + 1) - 1 = n + p + 1 by omega, show n + (p + 1) - 1 = n + p by omega,
        show p + 1 - 1 = p by omega]
      rw [show n + p + 1 - p = n + 1 by omega] at h4
      have h5 : (((n + p).choose p * (n + p + 1) : ℕ) : ℝ) = (((n + p + 1).choose p * (n + 1) : ℕ) : ℝ) := by rw [h4]
      push_cast at h5 ⊢
      linarith
    have hc' : (((n + 1 + m - 1).choose (m - 1) : ℕ) : ℝ) = (n + m) * ((n + m - 1).choose (m - 1) : ℕ) / (n + 1) := by
      rw [eq_div_iff (by positivity)]; exact hc
    rw [hc', show n + 1 + m = (n + m) + 1 by ring, limitV_succ m (by omega), Disk.diskD_succ]
    push_cast
    calc _ = (diskD m n * limitV m (n + m)) * ((n + m) / (n + 1)) := by
          field_simp; ring
      _ = _ := by rw [ih]; ring

/-! ### The frozen first layer -/

theorem firstO_pos (k i : ℕ) : 0 < firstO (k + 1) i :=
  mul_pos (firstG_bounds k (by simp)).1 (by positivity)

/-- `b_i° c_i = const / ((i + m) ⋯ (i + 2m))`. -/
theorem limit_layer (k i : ℕ) : firstO (k + 1) i * diskC (k + 1) i =
    firstO (k + 1) 0 / limitG (k + 1) (k + 1) * limitG (k + 1) (i + (k + 1)) := by
  induction i with
  | zero =>
    have := (limitG_pos (k + 1) (by omega : 1 ≤ k + 1)).ne'
    have c : diskC (k + 1) 0 = 1 := by
      rw [limit_diskC_fst (by omega)]; simp [fstζ, fstd_zero]
    rw [zero_add, div_mul_cancel₀ _ this, c, mul_one]
  | succ i ih =>
    have g0 := limitG_pos (k + 1) (by omega : 1 ≤ i + (k + 1))
    rw [show i + 1 + (k + 1) = i + (k + 1) + 1 by ring, limitG_succ (k + 1) (by omega : 1 ≤ i + (k + 1)), ← mul_assoc, ← ih]
    have p1 := firstO_pos k i
    have p2 := Disk.diskC_pos (k + 1) i
    refine (sq_eq_sq₀ (mul_pos (firstO_pos k (i + 1)) (Disk.diskC_pos _ _)).le (by positivity)).1 ?_
    have P : (0 : ℝ) < ∏ t ∈ range i, (2 * ((k + 1 : ℕ) : ℝ) + 1 + t) := prod_pos fun t _ => by positivity
    have hG := firstG_shift k (n := (i : ℝ) + 1) (by positivity)
    have G0 := (firstG_bounds k (n := (i : ℝ) + 1) (by simp)).1
    simp only [firstO]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Disk.diskC_sq, Disk.diskC_sq, prod_range_succ, Nat.factorial_succ]
    push_cast at P ⊢
    rw [hG]
    simp only [mul_pow, div_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have f0 : (0 : ℝ) < i.factorial := by positivity
    field_simp
    ring

theorem limit_firstG_one (k : ℕ) : firstG k 1 ^ 2 * (2 * k + 1).factorial = (k.factorial : ℝ) ^ 2 := by
  induction k with
  | zero => simp [firstG]
  | succ k ih =>
    simp only [firstG]
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1 + 1),
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
    push_cast
    rw [mul_pow, ← ih]
    field_simp
    ring

/-- The constant is `2^m √M`. -/
theorem limit_const (k : ℕ) : firstO (k + 1) 0 / limitG (k + 1) (k + 1) * limitV (k + 1) (k + 1) =
    2 ^ (k + 1) * √(diskM (k + 1)) := by
  have g0 := limitG_pos (k + 1) (by omega : 1 ≤ k + 1)
  have Vp : ∀ N, limitV (k + 1) (N + 1) = limitV (k + 1) 1 * ∏ t ∈ range N, (((t : ℝ) + 1) / (t + 3 / 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [limitV_succ _ (by omega), ih, prod_range_succ]; generalize ∏ t ∈ range N, (((t : ℝ) + 1) / (t + 3 / 2)) = P; push_cast; field_simp; ring
  have B0 : 0 < ∏ t ∈ range k, (((t : ℝ) + 1) / (t + 3 / 2)) := prod_pos fun t _ => by positivity
  have v1 := limitV_one (k + 1)
  have f1 : (0 : ℝ) < (k + 1).factorial := by positivity
  have v1' : limitV (k + 1) 1 = 2 / (k + 1).factorial := by rw [eq_div_iff f1.ne']; exact v1
  have key : ∀ k : ℕ, ((2 * k + 2).factorial / k.factorial : ℝ) ^ 2 * (∏ t ∈ range k, (((t : ℝ) + 1) / (t + 3 / 2))) ^ 2 * 4 =
      4 ^ (k + 1) * diskM (k + 1) * (2 * k + 3).factorial := by
    intro k
    induction k with
    | zero => rw [Disk.diskM_succ, Disk.diskM_zero]; norm_num [Nat.factorial]
    | succ k ih =>
      have a1 : (0 : ℝ) < (2 * k + 2).factorial := by positivity
      have a2 : (0 : ℝ) < k.factorial := by positivity
      rw [Disk.diskM_succ, prod_range_succ, show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring,
        show 2 * (k + 1) + 3 = 2 * k + 3 + 1 + 1 by ring, Nat.factorial_succ (2 * k + 2 + 1), Nat.factorial_succ (2 * k + 2),
        Nat.factorial_succ (2 * k + 3 + 1), Nat.factorial_succ (2 * k + 3), Nat.factorial_succ k, pow_succ 4 (k + 1)]
      push_cast
      have e : (4 : ℝ) ^ (k + 1) * 4 * (diskM (k + 1) * ((2 * (k + 1) + 2) / (2 * (k + 1) + 3))) *
          ((2 * k + 3 + 1 + 1) * ((2 * k + 3 + 1) * (2 * k + 3).factorial)) =
          4 ^ (k + 1) * diskM (k + 1) * (2 * k + 3).factorial *
            (4 * ((2 * (k + 1) + 2) / (2 * (k + 1) + 3)) * ((2 * k + 3 + 1 + 1) * (2 * k + 3 + 1))) := by ring
      rw [e, ← ih]
      field_simp
      ring
  have G : limitG (k + 1) (k + 1) = k.factorial / (2 * k + 2).factorial := by
    have h := limit_asc k (k + 2)
    unfold limitG
    push_cast
    rw [show k + 1 + 1 = k + 2 by ring]
    rw [show k + (k + 2) = 2 * k + 2 by ring] at h
    have a2 : (0 : ℝ) < k.factorial := by positivity
    rw [← h]
    have : (∏ t ∈ range (k + 2), ((k : ℝ) + 1 + t)) ≠ 0 := (prod_pos fun t _ => by positivity).ne'
    field_simp
  refine (sq_eq_sq₀ ?_ (by positivity)).1 ?_
  · rw [Vp, v1']
    have := firstO_pos k 0
    positivity
  have k1 := key k
  have O : firstO (k + 1) 0 ^ 2 * (2 * k + 3).factorial = ((k + 1).factorial : ℝ) ^ 2 := by
    have := limit_firstG_one k
    simp only [firstO, Nat.cast_zero, zero_add]
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), show 2 * k + 3 = 2 * k + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1 + 1),
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
    push_cast
    rw [mul_pow, ← this]
    field_simp
    ring
  have a3 : (0 : ℝ) < (2 * k + 3).factorial := by positivity
  have a1 : (0 : ℝ) < (2 * k + 2).factorial := by positivity
  have a2 : (0 : ℝ) < k.factorial := by positivity
  have O' : firstO (k + 1) 0 ^ 2 = ((k + 1).factorial : ℝ) ^ 2 / (2 * k + 3).factorial := by
    rw [eq_div_iff a3.ne']; exact O
  rw [mul_pow, mul_pow, Real.sq_sqrt (Disk.diskM_pos _).le, Vp, v1', G, div_pow, O', ← pow_mul, mul_comm (k + 1) 2, pow_mul]
  norm_num only
  have : 4 ^ (k + 1) * diskM (k + 1) = ((2 * k + 2).factorial / k.factorial : ℝ) ^ 2 *
      (∏ t ∈ range k, (((t : ℝ) + 1) / (t + 3 / 2))) ^ 2 * 4 / (2 * k + 3).factorial := by
    rw [k1]; field_simp
  rw [this]
  field_simp
  norm_num

end LowerDegrees
