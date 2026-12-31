/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 5, the disk problem: an explicit feasible array of
finite energy for every `m ≥ 1`,
`f_i(z) = (const) (√ω_i / c_i) ∑_l z^l / ((h + m)(h + m + 1) ⋯ (h + 2m + 1))`, `h = i + l`.
It replaces the limit of the finite arrays. The reason: `∑_i r^i ∑_j d_j d_{i-j} z^j = ((1 - r)(1 - rz))^{-λ}` and
`∫ r^{m-1} (1 - r)^{1/2} (1 - rz)^{-m-3/2} dr = B(m, 3/2) (1 - z)^{-m}`; the proof below is by telescoping.
-/
import LowerDegrees.DiskBasic
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace LowerDegrees.Disk

open Finset Filter Topology

/-- `b(x) = 1 / (x (x + 1) ⋯ (x + m + 1))`. -/
noncomputable def beta (m : ℕ) (x : ℕ) : ℝ := (∏ k ∈ range (m + 2), ((x : ℝ) + k))⁻¹

theorem beta_pos (m : ℕ) {x : ℕ} (hx : 1 ≤ x) : 0 < beta m x := by
  have : (0 : ℝ) < x := by exact_mod_cast hx
  exact inv_pos.2 (prod_pos fun k _ => by positivity)

theorem beta_succ (m : ℕ) {x : ℕ} (hx : 1 ≤ x) : beta m (x + 1) = beta m x * (x / (x + m + 2)) := by
  have h0 : (0 : ℝ) < x := by exact_mod_cast hx
  unfold beta
  have h1 : (∏ k ∈ range (m + 2), ((x : ℝ) + k)) * (x + m + 2) =
      x * ∏ k ∈ range (m + 2), (((x + 1 : ℕ) : ℝ) + k) := by
    have e1 := prod_range_succ (fun k : ℕ => (x : ℝ) + k) (m + 2)
    have e2 := prod_range_succ' (fun k : ℕ => (x : ℝ) + k) (m + 2)
    push_cast at e1 e2 ⊢
    rw [add_assoc (x : ℝ) m 2, ← e1, e2, add_zero, mul_comm]
    congr 1
    exact prod_congr rfl fun k _ => by ring
  have p1 : (∏ k ∈ range (m + 2), ((x : ℝ) + k)) ≠ 0 := (prod_pos fun k _ => by positivity).ne'
  have p2 : (∏ k ∈ range (m + 2), (((x + 1 : ℕ) : ℝ) + k)) ≠ 0 := (prod_pos fun k _ => by positivity).ne'
  have p3 : (x : ℝ) + m + 2 ≠ 0 := by positivity
  field_simp
  linarith

theorem beta_le (m : ℕ) {x : ℕ} (hx : 1 ≤ x) : beta m x ≤ (((x : ℝ)) ^ (m + 2))⁻¹ := by
  have h0 : (0 : ℝ) < x := by exact_mod_cast hx
  unfold beta
  refine inv_anti₀ (by positivity) ?_
  calc (x : ℝ) ^ (m + 2) = ∏ _k ∈ range (m + 2), (x : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => h0.le) fun k _ => by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem beta_anti (m : ℕ) {x y : ℕ} (hx : 1 ≤ x) (h : x ≤ y) : beta m y ≤ beta m x := by
  have h0 : (0 : ℝ) < x := by exact_mod_cast hx
  have h1 : (x : ℝ) ≤ y := by exact_mod_cast h
  unfold beta
  exact inv_anti₀ (prod_pos fun k _ => by positivity) (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => by linarith)

/-! ### The sum `V(N) = ∑_k d_k b(N + k)` -/

theorem dbeta_le (m : ℕ) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : diskD m k * beta m (N + k) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  have h1 : beta m (N + k) ≤ (((k + 1 : ℕ) : ℝ) ^ (m + 2))⁻¹ :=
    (beta_anti m (by omega) (by omega : k + 1 ≤ N + k)).trans (beta_le m (by omega))
  calc _ ≤ ((k : ℝ) + 1) ^ m * (((k + 1 : ℕ) : ℝ) ^ (m + 2))⁻¹ :=
        mul_le_mul (diskD_le m k) h1 (beta_pos m (by omega)).le (by positivity)
    _ = _ := by push_cast; rw [pow_add]; field_simp

theorem summable_sq_inv : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  simpa using this

noncomputable def bigV (m N : ℕ) : ℝ := ∑' k, diskD m k * beta m (N + k)

theorem hasSum_bigV (m : ℕ) {N : ℕ} (hN : 1 ≤ N) : HasSum (fun k => diskD m k * beta m (N + k)) (bigV m N) :=
  (Summable.of_nonneg_of_le (fun k => (mul_pos (diskD_pos m k) (beta_pos m (by omega))).le) (dbeta_le m hN)
    summable_sq_inv).hasSum

theorem bigV_pos (m : ℕ) {N : ℕ} (hN : 1 ≤ N) : 0 < bigV m N :=
  (hasSum_bigV m hN).summable.tsum_pos (fun k => (mul_pos (diskD_pos m k) (beta_pos m (by omega))).le) 0
    (mul_pos (diskD_pos m 0) (beta_pos m (by omega)))

theorem bigV_succ (m : ℕ) {N : ℕ} (hN : 1 ≤ N) : bigV m (N + 1) = bigV m N * (N / (N + 3 / 2)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := ((hasSum_bigV m (by omega : 1 ≤ N + 1)).mul_left ((N : ℝ) + 3 / 2)).sub
    ((hasSum_bigV m hN).mul_left (N : ℝ))
  have h2 : ∀ K, ∑ k ∈ range K, (((N : ℝ) + 3 / 2) * (diskD m k * beta m (N + 1 + k)) -
      N * (diskD m k * beta m (N + k))) = -(K * (diskD m K * beta m (N + K))) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih, show N + 1 + K = (N + K) + 1 by ring, show N + (K + 1) = (N + K) + 1 by ring,
        beta_succ m (by omega), diskD_succ]
      push_cast
      field_simp
      ring
  have h3 : Tendsto (fun K : ℕ => -((K : ℝ) * (diskD m K * beta m (N + K)))) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg (squeeze_zero (fun K => ?_) (fun K => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    · exact mul_nonneg (by positivity) (mul_pos (diskD_pos m K) (beta_pos m (by omega))).le
    · calc _ ≤ (K : ℝ) * (1 / ((K : ℝ) + 1) ^ 2) := by gcongr; exact dbeta_le m hN K
        _ ≤ _ := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h4 := h1.tendsto_sum_nat
  simp only [h2] at h4
  have h5 := tendsto_nhds_unique h4 h3
  field_simp
  linarith

theorem sum_diskD (m n : ℕ) : ∑ j ∈ range (n + 1), diskD m j =
    ∏ t ∈ range n, (((m : ℝ) + t + 3 / 2) / (t + 1)) := by
  have hd : ∀ n : ℕ, diskD m n * ((m : ℝ) + n + 1 / 2) =
      (m + 1 / 2) * ∏ t ∈ range n, (((m : ℝ) + t + 3 / 2) / (t + 1)) := by
    intro n
    induction n with
    | zero => simp [diskD_zero]
    | succ n ih =>
      rw [prod_range_succ, ← mul_assoc, ← ih, diskD_succ]; push_cast; field_simp; ring
  induction n with
  | zero => simp [diskD_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, prod_range_succ]
    have h := hd (n + 1)
    rw [prod_range_succ] at h
    have h1 : ((m : ℝ) + (n + 1 : ℕ) + 1 / 2) ≠ 0 := by positivity
    rw [← eq_div_iff h1] at h
    rw [h]; push_cast; field_simp; ring

theorem bigV_sum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    bigV m (n + m) * ∑ j ∈ range (n + 1), diskD m j = bigV m m * ((n + m - 1).choose (m - 1) : ℕ) := by
  rw [sum_diskD]
  induction n with
  | zero => simp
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
    rw [hc', show n + 1 + m = (n + m) + 1 by ring, bigV_succ m (by omega), prod_range_succ]
    push_cast
    calc _ = (bigV m (n + m) * ∏ t ∈ range n, (((m : ℝ) + t + 3 / 2) / (t + 1))) * ((n + m) / (n + 1)) := by
          field_simp; ring
      _ = _ := by rw [ih]; ring

/-! ### The representation of `(1 - z)^{-m}` -/

/-- `∑_i ∑_{j ≤ n} [z^j] C_i(z) g_{i,n-j} = V(m) binom(n + m - 1, m - 1)`, `g_{i,l} = b(i + l + m)`. -/
theorem hasSum_rep {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    HasSum (fun i => ∑ j ∈ range (n + 1), (if j ≤ i then diskD m j * diskD m (i - j) else 0) *
      beta m (i + (n - j) + m)) (bigV m m * ((n + m - 1).choose (m - 1) : ℕ)) := by
  rw [← bigV_sum hm, mul_sum]
  refine hasSum_sum fun j hj => ?_
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  refine (hasSum_nat_add_iff' j).1 ?_
  have h0 : ∑ i ∈ range j, (if j ≤ i then diskD m j * diskD m (i - j) else 0) * beta m (i + (n - j) + m) = 0 :=
    sum_eq_zero fun i hi => by rw [ite_eq_right (by simpa using hi), zero_mul]
  rw [h0, sub_zero, mul_comm]
  convert (hasSum_bigV m (by omega : 1 ≤ n + m)).mul_left (diskD m j) using 2 with i
  rw [ite_eq_left (by omega), Nat.add_sub_cancel, show i + j + (n - j) + m = n + m + i by omega, mul_assoc]

/-! ### The feasible array -/

/-- The number `2^m √(M ω_i) / c_i`, up to which `Θ_i` is `(1 - z)^m ∑_j d_j d_{i-j} z^j`. -/
noncomputable def scale (m i : ℕ) : ℝ := 2 ^ m * √(diskM m * omega m i) / diskC m i

theorem theta_eq {m : ℕ} (hm : 1 ≤ m) (i n : ℕ) : diskTheta m i n * scale m i =
    ∑ k ∈ range (n + 1), (-1) ^ k * (m.choose k : ℝ) *
      (if n - k ≤ i then diskD m (n - k) * diskD m (i - (n - k)) else 0) := by
  have hs : 0 < √(diskM m * omega m i) := Real.sqrt_pos.2 (mul_pos (diskM_pos m) (omega_pos hm i))
  have hc := diskC_pos m i
  unfold diskTheta scale
  rw [div_mul_div_comm, mul_comm (2 ^ m * √(diskM m * omega m i)) (diskC m i),
    mul_div_mul_right _ _ (by positivity), div_eq_iff hc.ne', sum_mul]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- The explicit solution. -/
noncomputable def refF (m i l : ℕ) : ℝ := scale m i * beta m (i + l + m) / bigV m m

theorem coeff_one_sub_pow (m n : ℕ) : PowerSeries.coeff n ((1 - PowerSeries.X : PowerSeries ℝ) ^ m) =
    (-1) ^ n * (m.choose n : ℝ) := by
  induction m generalizing n with
  | zero => cases n <;> simp [PowerSeries.coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub, ih]
    cases n with
    | zero => simp
    | succ n => rw [PowerSeries.coeff_succ_mul_X, ih, Nat.choose_succ_succ]; push_cast; ring

theorem alt_sum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (m.choose k : ℝ) * ((n - k + m - 1).choose (m - 1) : ℕ) =
      if n = 0 then 1 else 0 := by
  have h := (PowerSeries.invOneSubPow ℝ m).inv_val
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ m,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ m (by omega)] at h
  have h2 := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_one] at h2
  rw [← h2]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_one_sub_pow, PowerSeries.coeff_mk]
  rw [show n - k + m - 1 = m - 1 + (n - k) by omega]

/-- **Feasibility.** -/
theorem refF_feasible {m : ℕ} (hm : 1 ≤ m) : DiskFeasible m (refF m) := by
  intro n
  have hV := bigV_pos m hm
  have h : HasSum (fun i => ∑ k ∈ range (n + 1), (-1) ^ k * (m.choose k : ℝ) / bigV m m *
      ∑ j ∈ range (n - k + 1), (if j ≤ i then diskD m j * diskD m (i - j) else 0) * beta m (i + (n - k - j) + m))
      (∑ k ∈ range (n + 1), (-1) ^ k * (m.choose k : ℝ) / bigV m m *
        (bigV m m * ((n - k + m - 1).choose (m - 1) : ℕ))) :=
    hasSum_sum fun k _ => (hasSum_rep hm (n - k)).mul_left _
  convert h using 1
  · funext i
    have e : ∀ j ∈ range (n + 1), diskTheta m i j * refF m i (n - j) = ∑ k ∈ range (j + 1),
        (-1) ^ k * (m.choose k : ℝ) / bigV m m *
          ((if j - k ≤ i then diskD m (j - k) * diskD m (i - (j - k)) else 0) * beta m (i + (n - j) + m)) := by
      intro j _
      unfold refF
      rw [mul_div_assoc, ← mul_assoc, theta_eq hm, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl e, sum_sigma', sum_congr rfl fun k _ => mul_sum _ _ _, sum_sigma']
    refine sum_bij' (fun p _ => ⟨p.2, p.1 - p.2⟩) (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
    · rintro ⟨k, j⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
    · rintro ⟨j, k⟩ hp; simp only [mem_sigma, mem_range] at hp
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
    · rintro ⟨k, j⟩ hp; simp
    · rintro ⟨j, k⟩ hp; simp only [mem_sigma, mem_range] at hp
      simp only []
      rw [show n - k - (j - k) = n - j by omega]
  · rw [← alt_sum hm n]
    exact sum_congr rfl fun k _ => by field_simp

/-! ### Its energy -/

theorem scale_sq_le {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, scale m i ^ 2 ≤ K * ((i : ℝ) + 1) ^ (2 * m + 1) := by
  have hM := diskM_pos m
  refine ⟨(2 ^ m) ^ 2 * diskM m * (m + 1 / 2) * ((m + 1) * (2 * m + 1) ^ (2 * m)), by positivity, fun i => ?_⟩
  have hw := omega_pos hm i
  have hP : 0 < (∏ k ∈ range i, (2 * (m : ℝ) + 1 + k)) := prod_pos fun k _ => by positivity
  have hp : (∏ k ∈ range i, (2 * (m : ℝ) + 1 + k)) / i.factorial ≤ ((2 * m + 1) * ((i : ℝ) + 1)) ^ (2 * m) := by
    have h1 : (∏ k ∈ range i, (2 * (m : ℝ) + 1 + k)) / i.factorial = ((2 * m + i).choose (2 * m) : ℕ) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have := Nat.choose_mul_succ_eq (2 * m + i) (2 * m)
        rw [show 2 * m + i + 1 - 2 * m = i + 1 by omega] at this
        have h5 : (((2 * m + i).choose (2 * m) * (2 * m + i + 1) : ℕ) : ℝ) =
          (((2 * m + i + 1).choose (2 * m) * (i + 1) : ℕ) : ℝ) := by rw [this]
        push_cast at h5
        rw [← ih (omega_pos hm i) (prod_pos fun k _ => by positivity)] at h5
        rw [prod_range_succ, Nat.factorial_succ, ← add_assoc]
        push_cast
        have : (i.factorial : ℝ) ≠ 0 := by positivity
        field_simp at h5 ⊢
        linarith
    rw [h1]
    have h2 : (((2 * m + i).choose (2 * m) : ℕ) : ℝ) ≤ (((2 * m + i) ^ (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_pow (2 * m + i) (2 * m)
    refine h2.trans ?_
    push_cast
    gcongr
    have : (0 : ℝ) ≤ m * i := by positivity
    nlinarith
  have e : scale m i ^ 2 = (2 ^ m) ^ 2 * diskM m * (m + 1 / 2) * (omega m i / (i + m + 1 / 2) *
      ((∏ k ∈ range i, (2 * (m : ℝ) + 1 + k)) / i.factorial)) := by
    unfold scale
    have : (i.factorial : ℝ) ≠ 0 := by positivity
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hM hw).le, diskC_sq]
    field_simp
  have ho : omega m i / (i + m + 1 / 2) ≤ (m + 1) * ((i : ℝ) + 1) := by
    rw [div_le_iff₀ (by positivity)]
    unfold omega
    have h1 : (0 : ℝ) ≤ m * i := by positivity
    have h2 : (m : ℝ) + i + 1 ≤ (m + 1) * (i + 1) := by nlinarith
    calc _ ≤ ((i : ℝ) + m + 1 / 2) * ((m + 1) * (i + 1)) :=
          mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      _ = _ := by ring
  rw [e, mul_assoc _ ((_ : ℝ) * _) _]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ (m + 1) * ((i : ℝ) + 1) * ((2 * m + 1) * ((i : ℝ) + 1)) ^ (2 * m) :=
        mul_le_mul ho hp (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem refF_summable {m : ℕ} (hm : 1 ≤ m) : Summable fun p : ℕ × ℕ => refF m p.1 p.2 ^ 2 := by
  obtain ⟨K, hK, h⟩ := scale_sq_le hm
  have hV := bigV_pos m hm
  have s1 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 3 / 2))
    simpa using this
  have s2 := s1.mul_of_nonneg s1 (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) (s2.mul_left (K / bigV m m ^ 2))
  obtain ⟨i, l⟩ := p
  simp only []
  have hb : beta m (i + l + m) ≤ (((i : ℝ) + l + 1) ^ (m + 2))⁻¹ := by
    refine (beta_anti m (by omega) (by omega : i + l + 1 ≤ i + l + m)).trans ((beta_le m (by omega)).trans ?_)
    push_cast; exact le_rfl
  have hb0 := beta_pos m (by omega : 1 ≤ i + l + m)
  have hx : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hy : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hz : (0 : ℝ) < (i : ℝ) + l + 1 := by positivity
  have h3 : 1 / ((i : ℝ) + l + 1) ^ 3 ≤ 1 / ((i : ℝ) + 1) ^ (3 / 2 : ℝ) * (1 / ((l : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : ((i : ℝ) + l + 1) ^ 3 = ((i : ℝ) + l + 1) ^ (3 / 2 : ℝ) * ((i : ℝ) + l + 1) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hz, ← Real.rpow_natCast]; norm_num
    rw [this]
    refine mul_le_mul (Real.rpow_le_rpow hx.le ?_ (by norm_num)) (Real.rpow_le_rpow hy.le ?_ (by norm_num))
      (by positivity) (by positivity)
    · linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    · linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  calc refF m i l ^ 2 = scale m i ^ 2 * beta m (i + l + m) ^ 2 / bigV m m ^ 2 := by unfold refF; ring
    _ ≤ K * ((i : ℝ) + l + 1) ^ (2 * m + 1) * (((i : ℝ) + l + 1) ^ (m + 2))⁻¹ ^ 2 / bigV m m ^ 2 := by
        gcongr
        refine (h i).trans ?_
        gcongr
        linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    _ = K / bigV m m ^ 2 * (1 / ((i : ℝ) + l + 1) ^ 3) := by
        field_simp
        ring
    _ ≤ _ := by gcongr

end LowerDegrees.Disk
