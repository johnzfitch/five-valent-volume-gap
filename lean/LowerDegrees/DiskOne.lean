/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the disk problem for `m = 1` in the rational form
`∑ x_{i,l} z^l B_i(z) = 1/(1 - z)`, cost `∑ x_{i,l}²/(2i + 3)` (`feasible_one_iff`), and the lower bound by a dual
vector (`certLower_le`).
-/
import LowerDegrees.DiskMin

namespace LowerDegrees.Disk

open Finset Filter Topology

theorem certD_pos (j : ℕ) : 0 < certD j := div_pos (prod_pos fun k _ => by positivity) (by positivity)

theorem certD_succ (j : ℕ) : certD (j + 1) = certD j * ((2 * j + 3) / (2 * j + 2)) := by
  unfold certD
  rw [prod_range_succ, Nat.factorial_succ]
  have : (j.factorial : ℚ) ≠ 0 := by positivity
  push_cast; field_simp; ring

theorem certD_cast (j : ℕ) : (certD j : ℝ) = diskD 1 j := by
  induction j with
  | zero => simp [certD, diskD]
  | succ j ih => rw [certD_succ, diskD_succ]; push_cast; rw [ih]; field_simp; ring

theorem certD_mono : Monotone certD := monotone_nat_of_le_succ fun j => by
  rw [certD_succ]
  refine le_mul_of_one_le_right (certD_pos j).le ?_
  rw [le_div_iff₀ (by positivity)]; linarith

theorem certD_sq_le (j : ℕ) : certD j ^ 2 ≤ (4 * j + 3) / 3 := by
  induction j with
  | zero => simp [certD]
  | succ j ih =>
    rw [certD_succ, mul_pow]
    calc _ ≤ (4 * (j : ℚ) + 3) / 3 * ((2 * j + 3) / (2 * j + 2)) ^ 2 := by gcongr
      _ ≤ _ := by
        rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        have : (0 : ℚ) ≤ j := by positivity
        nlinarith [mul_nonneg this this]

theorem certB_nonneg (i j : ℕ) : 0 ≤ certB i j := by
  unfold certB
  split_ifs
  · exact (div_pos (mul_pos (certD_pos _) (certD_pos _)) (by positivity)).le
  · exact le_rfl

/-- (eq:dBound) -/
theorem certB_sq_le (i j : ℕ) :
    (2 * (i : ℚ) + 3) * certB i j ^ 2 ≤ certD j ^ 2 * (2 / 3 * (1 / (i + 1) - 1 / (i + 2))) := by
  have e : 2 / 3 * (1 / ((i : ℚ) + 1) - 1 / (i + 2)) = 2 / (3 * ((i + 1) * (i + 2))) := by field_simp; ring
  rw [e]
  unfold certB
  split_ifs with h
  · have h1 : certD (i - j) ^ 2 ≤ (4 * (i : ℚ) + 3) / 3 :=
      (pow_le_pow_left₀ (certD_pos _).le (certD_mono (Nat.sub_le i j)) 2).trans (certD_sq_le i)
    calc _ = certD j ^ 2 * (certD (i - j) ^ 2 * ((2 * i + 3) / (2 * (i + 1) * (i + 2)) ^ 2)) := by
          rw [div_pow, mul_pow]; ring
      _ ≤ certD j ^ 2 * ((4 * (i : ℚ) + 3) / 3 * ((2 * i + 3) / (2 * (i + 1) * (i + 2)) ^ 2)) := by gcongr
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hi : (0 : ℚ) ≤ i := by positivity
        have : 0 ≤ ((i : ℚ) + 1) * (i + 2) * (12 * ((i + 1) * (i + 2)) * 2 - 3 * ((4 * i + 3) * (2 * i + 3))) :=
          mul_nonneg (by positivity) (by nlinarith)
        nlinarith
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

/-! ### The rational form -/

/-- `√(2i + 3)` -/
noncomputable def rt (i : ℕ) : ℝ := √(2 * i + 3)
theorem rt_pos (i : ℕ) : 0 < rt i := Real.sqrt_pos.2 (by positivity)
theorem rt_sq (i : ℕ) : rt i ^ 2 = 2 * i + 3 := Real.sq_sqrt (by positivity)

theorem scale_one (i : ℕ) : scale 1 i = 2 * (i + 1) * (i + 2) / rt i := by
  have hM : diskM 1 = 2 / 3 := by rw [diskM_succ 0, diskM_zero]; norm_num
  have h0 : 0 < scale 1 i := div_pos
    (mul_pos (by positivity) (Real.sqrt_pos.2 (mul_pos (diskM_pos 1) (omega_pos le_rfl i)))) (diskC_pos 1 i)
  have hr := rt_pos i
  refine (pow_left_inj₀ h0.le (by positivity) two_ne_zero).1 ?_
  have hP : (∏ k ∈ range i, (2 * ((1 : ℕ) : ℝ) + 1 + k)) = i.factorial * ((i + 1) * (i + 2)) / 2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [prod_range_succ, ih (div_pos (mul_pos (by positivity) (Real.sqrt_pos.2 (mul_pos (diskM_pos 1)
        (omega_pos le_rfl i)))) (diskC_pos 1 i)) (rt_pos i), Nat.factorial_succ]
      push_cast; ring
  have hf : (i.factorial : ℝ) ≠ 0 := by positivity
  unfold scale
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos (diskM_pos 1) (omega_pos le_rfl i)).le, diskC_sq, hP, hM, div_pow, rt_sq,
    omega]
  push_cast
  field_simp
  ring

/-- `Θ_i = (1 - z) √(2i + 3) B_i`. -/
theorem theta_one (i n : ℕ) : diskTheta 1 i n =
    rt i * ((certB i n : ℝ) - if n = 0 then 0 else (certB i (n - 1) : ℝ)) := by
  have hr := rt_pos i
  have h := theta_eq le_rfl i n
  have hB : ∀ j, (certB i j : ℝ) * (2 * (i + 1) * (i + 2)) = if j ≤ i then diskD 1 j * diskD 1 (i - j) else 0 := by
    intro j
    unfold certB
    split_ifs
    · push_cast; rw [certD_cast, certD_cast]; field_simp
    · simp
  rw [scale_one] at h
  have h2 : (∑ k ∈ range (n + 1), (-1) ^ k * (Nat.choose 1 k : ℝ) *
      (if n - k ≤ i then diskD 1 (n - k) * diskD 1 (i - (n - k)) else 0)) =
      ((certB i n : ℝ) - if n = 0 then 0 else (certB i (n - 1) : ℝ)) * (2 * (i + 1) * (i + 2)) := by
    cases n with
    | zero => rw [sub_mul, hB]; simp
    | succ n =>
      rw [sum_range_succ', sum_range_succ', sum_eq_zero fun k _ => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp]
      rw [sub_mul, hB, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, hB]
      simp only [Nat.sub_zero, zero_add, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
      ring
  rw [h2] at h
  field_simp at h
  have h3 : (0 : ℝ) < (i + 1) * (i + 2) := by positivity
  linear_combination h

/-- the coefficient of order `n` of `x_i(z) B_i(z)` -/
noncomputable def conv (x : ℕ → ℕ → ℝ) (n i : ℕ) : ℝ := ∑ j ∈ range (n + 1), (certB i j : ℝ) * x i (n - j)

theorem theta_conv (x : ℕ → ℕ → ℝ) (n i : ℕ) : ∑ j ∈ range (n + 1), diskTheta 1 i j * (x i (n - j) / rt i) =
    conv x n i - if n = 0 then 0 else conv x (n - 1) i := by
  have hr := rt_pos i
  have e : ∀ j, diskTheta 1 i j * (x i (n - j) / rt i) =
      (certB i j : ℝ) * x i (n - j) - (if j = 0 then 0 else (certB i (j - 1) : ℝ)) * x i (n - j) := by
    intro j; rw [theta_one]; field_simp
  simp only [e, sum_sub_distrib]
  unfold conv
  congr 1
  rw [sum_range_succ']
  cases n with
  | zero => simp
  | succ n => simp

/-- **The rational form of the disk problem at `m = 1`.** -/
theorem feasible_one_iff (x : ℕ → ℕ → ℝ) :
    DiskFeasible 1 (fun i l => x i l / rt i) ↔ ∀ n, HasSum (conv x n) 1 := by
  unfold DiskFeasible
  simp only [theta_conv]
  constructor
  · intro h n
    induction n with
    | zero => simpa using h 0
    | succ n ih => simpa using (h (n + 1)).add ih
  · intro h n
    cases n with
    | zero => simpa using h 0
    | succ n => simpa using (h (n + 1)).sub (h n)

/-! ### The dual bound -/

theorem hasSum_tele (I : ℕ) : HasSum (fun i : ℕ => if i ≤ I then (0 : ℝ) else 1 / (i + 1) - 1 / (i + 2)) (1 / (I + 2)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have h : ∀ n, ∑ i ∈ range (n + (I + 1)), (if i ≤ I then (0 : ℝ) else 1 / (i + 1) - 1 / (i + 2)) =
        1 / (I + 2) - 1 / ((n : ℝ) + (I + 2)) := by
      intro n
      induction n with
      | zero =>
        rw [zero_add, sum_eq_zero fun i hi => ite_eq_left (by simpa [Nat.lt_succ_iff] using hi)]; simp
      | succ n ih =>
        rw [show n + 1 + (I + 1) = n + (I + 1) + 1 by ring, sum_range_succ, ih, ite_eq_right (by omega)]
        push_cast; ring_nf
    rw [← tendsto_add_atTop_iff_nat (I + 1)]
    simp only [h]
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + (I + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub this
  · intro i
    split_ifs
    · exact le_rfl
    · rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- `∑_n y_n [z^n] x_i B_i = ∑_l x_{i,l} ∑_j B_{ij} y_{j+l}` -/
theorem dual_swap (b i : ℕ) (y : ℕ → ℚ) (x : ℕ → ℕ → ℝ) : ∑ n ∈ range (b + 1), (y n : ℝ) * conv x n i =
    ∑ l ∈ range (b + 1), ((∑ j ∈ range (b - l + 1), certB i j * y (j + l) : ℚ) : ℝ) * x i l := by
  unfold conv
  push_cast
  simp only [mul_sum, sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1 - p.2, p.2⟩) (fun p _ => ⟨p.2 + p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, j⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
  · rintro ⟨l, j⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
  · rintro ⟨n, j⟩ hp; simp only [mem_sigma, mem_range] at hp
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
  · rintro ⟨l, j⟩ hp; simp
  · rintro ⟨n, j⟩ hp; simp only [mem_sigma, mem_range] at hp
    simp only []
    rw [show j + (n - j) = n by omega]; ring

/-- **The lower bound of Section 8**, for every dual vector. -/
theorem certLower_le (b I : ℕ) (y : ℕ → ℚ) : (certLower b I y : ℝ) ≤ diskMin 1 := by
  refine le_diskMin le_rfl fun f e hf he => ?_
  set x : ℕ → ℕ → ℝ := fun i l => f i l * rt i with hx
  have hfx : f = fun i l => x i l / rt i := by
    funext i l; have := (rt_pos i).ne'; simp only [hx]; field_simp
  have h1 := (feasible_one_iff x).1 (hfx ▸ hf)
  have h2 : HasSum (fun i => ∑ n ∈ range (b + 1), (y n : ℝ) * conv x n i) (∑ n ∈ range (b + 1), (y n : ℝ) * 1) :=
    hasSum_sum fun n _ => (h1 n).mul_left _
  simp only [dual_swap] at h2
  set s : ℕ → ℕ → ℚ := fun i l => ∑ j ∈ range (b - l + 1), certB i j * y (j + l) with hs
  set τ : ℚ := ∑ l ∈ range (b + 1), (∑ j ∈ range (b - l + 1), certD j * |y (j + l)|) ^ 2 with hτ
  set D : ℕ → ℚ := fun i => (2 * (i : ℚ) + 3) * ∑ l ∈ range (b + 1), s i l ^ 2 with hD
  have hDt : ∀ i, D i ≤ 2 / 3 * τ * (1 / (i + 1) - 1 / (i + 2)) := by
    intro i
    have hpos : (0 : ℚ) ≤ 2 / 3 * (1 / (i + 1) - 1 / (i + 2)) := by
      have : 1 / ((i : ℚ) + 2) ≤ 1 / (i + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    simp only [hD, hτ, mul_sum, sum_mul]
    refine sum_le_sum fun l _ => ?_
    have h3 : |s i l| ≤ ∑ j ∈ range (b - l + 1), certB i j * |y (j + l)| :=
      (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => by
        rw [abs_mul, abs_of_nonneg (certB_nonneg i j)]))
    have h3' : s i l ^ 2 ≤ (∑ j ∈ range (b - l + 1), certB i j * |y (j + l)|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    refine (mul_le_mul_of_nonneg_left h3' (by positivity : (0 : ℚ) ≤ 2 * i + 3)).trans ?_
    rw [show 2 / 3 * (∑ j ∈ range (b - l + 1), certD j * |y (j + l)|) ^ 2 * (1 / ((i : ℚ) + 1) - 1 / (i + 2)) =
      2 / 3 * (1 / ((i : ℚ) + 1) - 1 / (i + 2)) * (∑ j ∈ range (b - l + 1), certD j * |y (j + l)|) ^ 2 by ring]
    rw [pow_two, pow_two, sum_mul_sum, sum_mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have h4 : (2 * (i : ℚ) + 3) * (certB i j * certB i k) ≤
        2 / 3 * (1 / ((i : ℚ) + 1) - 1 / (i + 2)) * (certD j * certD k) := by
      have b1 := certB_nonneg i j
      have b2 := certB_nonneg i k
      have d1 := certD_pos j
      have d2 := certD_pos k
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      have := mul_le_mul (certB_sq_le i j) (certB_sq_le i k) (by positivity) (by positivity)
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (abs_nonneg (y (j + l))) (abs_nonneg (y (k + l))))
    linarith
  have h3 : HasSum (fun i => if i ≤ I then (D i : ℝ) else 0) (∑ i ∈ range (I + 1), (D i : ℝ)) := by
    have : HasSum (fun i => if i ≤ I then (D i : ℝ) else 0) (∑ i ∈ range (I + 1), if i ≤ I then (D i : ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right (by simpa [Nat.lt_succ_iff] using hi)
    convert this using 1
    exact sum_congr rfl fun i hi => (ite_eq_left (by simpa [Nat.lt_succ_iff] using hi)).symm
  have h4 := (h2.mul_left 2).sub (h3.add ((hasSum_tele I).mul_left (2 / 3 * (τ : ℝ))))
  have h5 : (certLower b I y : ℝ) = 2 * ∑ n ∈ range (b + 1), (y n : ℝ) * 1 -
      (∑ i ∈ range (I + 1), (D i : ℝ) + 2 / 3 * (τ : ℝ) * (1 / (I + 2))) := by
    unfold certLower
    simp only [hD, hτ, hs]
    push_cast
    simp only [mul_one]
    field_simp
    ring
  rw [h5]
  refine le_of_tendsto' h4.tendsto_sum_nat fun K => ?_
  have h6 : ∑ p ∈ range K ×ˢ range (b + 1), f p.1 p.2 ^ 2 ≤ e := sum_le_hasSum _ (fun _ _ => sq_nonneg _) he
  refine le_trans ?_ h6
  rw [sum_product]
  refine sum_le_sum fun i _ => ?_
  have h7 : 2 * ∑ l ∈ range (b + 1), (s i l : ℝ) * x i l ≤ (D i : ℝ) + ∑ l ∈ range (b + 1), f i l ^ 2 := by
    simp only [hD]; push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    rw [← rt_sq]
    simp only [hx]
    nlinarith [sq_nonneg (rt i * (s i l : ℝ) - f i l)]
  have h8 : (D i : ℝ) ≤ (if i ≤ I then (D i : ℝ) else 0) +
      2 / 3 * (τ : ℝ) * (if i ≤ I then (0 : ℝ) else 1 / (i + 1) - 1 / (i + 2)) := by
    split_ifs
    · simp
    · have := (Rat.cast_le (K := ℝ)).2 (hDt i); push_cast at this; rwa [zero_add]
  linarith

end LowerDegrees.Disk
