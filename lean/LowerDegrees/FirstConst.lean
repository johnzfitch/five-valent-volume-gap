/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.2: the size of the frozen test,
`A_i = κ √(i+1) + O(1)`, without Stirling's formula.
-/
import LowerDegrees.FirstGegen
import LowerDegrees.FirstCost

namespace LowerDegrees

open Finset

theorem fstζ_pos {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : 0 < fstζ m i :=
  prod_pos fun k _ => one_div_pos.2 (Real.sqrt_pos.2 (fsth_pos hm k))

theorem fstζ_le {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : fstζ m i ≤ Real.exp (2 * m ^ 2) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h : fstζ m i ≤ ∏ k ∈ range i, Real.exp (m ^ 2 * (1 / ((k : ℝ) + 1) ^ 2)) := by
    refine first_prod_le (fun k _ => by positivity) fun k _ => ?_
    have h0 := fsth_pos hm k
    have h1 := (fsth_bounds hm (k + 1)).2
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have a1 : 1 / √(fsth m (k + 1)) ≤ 1 / fsth m (k + 1) :=
      one_div_le_one_div_of_le h0 (Real.le_sqrt_of_sq_le (by nlinarith))
    refine a1.trans (le_trans ?_ (Real.add_one_le_exp _))
    unfold fsth
    push_cast
    rw [one_div_div, div_le_iff₀ (by positivity)]
    have e : ((m : ℝ) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) + 1) * (((k : ℝ) + 1) * (k + 1 + 2 * m)) =
        ((k : ℝ) + 1) * (k + 1 + 2 * m) + m ^ 2 * ((k + 1 + 2 * m) / (k + 1)) := by field_simp; ring
    rw [e]
    have : 1 ≤ ((k : ℝ) + 1 + 2 * m) / (k + 1) := by rw [one_le_div (by positivity)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (m : ℝ))]
  refine h.trans ?_
  rw [← Real.exp_sum, ← mul_sum]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (first_sum_sq i) (sq_nonneg (m : ℝ))
  linarith

/-- `(x)_m`. -/
noncomputable def fstAsc (m : ℕ) (x : ℝ) : ℝ := ∏ j ∈ range m, (x + j)

theorem fstAsc_pos (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 < fstAsc m x := prod_pos fun j _ => by positivity

theorem fstAsc_succ (m : ℕ) (x : ℝ) : fstAsc m (x + 1) * x = fstAsc m x * (x + m) := by
  have h1 := prod_range_succ (fun j : ℕ => x + (j : ℝ)) m
  have h2 := prod_range_succ' (fun j : ℕ => x + (j : ℝ)) m
  unfold fstAsc
  rw [← h1, h2, Nat.cast_zero, add_zero]
  congr 1
  exact prod_congr rfl fun j _ => by push_cast; ring

noncomputable def fstw (m i : ℕ) : ℝ := fstAsc m ((i : ℝ) + 1) / fstAsc m ((i : ℝ) + m + 1)

theorem fstw_bounds (m i : ℕ) : 0 < fstw m i ∧ fstw m i ≤ 1 ∧ 1 - (m : ℝ) ^ 2 / (i + 1) ≤ fstw m i := by
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have p1 : 0 < fstAsc m ((i : ℝ) + 1) := fstAsc_pos m (by positivity)
  have p2 : 0 < fstAsc m ((i : ℝ) + m + 1) := fstAsc_pos m (by positivity)
  refine ⟨div_pos p1 p2, ?_, ?_⟩
  · unfold fstw
    rw [div_le_one p2]
    exact first_prod_le (fun j _ => by positivity) fun j _ => by linarith
  · have e : fstw m i = ∏ j ∈ range m, (((i : ℝ) + 1 + j) / (i + m + 1 + j)) := by
      unfold fstw fstAsc; rw [prod_div_distrib]
    have gen : ∀ n : ℕ, 1 - (n : ℝ) * (m / (i + 1)) ≤ ∏ j ∈ range n, (((i : ℝ) + 1 + j) / (i + m + 1 + j)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [prod_range_succ]
        obtain ⟨P, hP⟩ : ∃ P, P = ∏ j ∈ range n, (((i : ℝ) + 1 + j) / (i + m + 1 + j)) := ⟨_, rfl⟩
        have P0 : 0 ≤ P := by rw [hP]; positivity
        have P1 : P ≤ 1 := by
          rw [hP]
          refine (first_prod_le (g := fun _ => 1) (fun j _ => by positivity) fun j _ => ?_).trans (by simp)
          rw [div_le_one (by positivity)]; linarith
        rw [← hP] at ih ⊢
        have f : 1 - (m : ℝ) / (i + 1) ≤ ((i : ℝ) + 1 + n) / (i + m + 1 + n) := by
          rw [one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg m0 n0, mul_nonneg m0 m0]
        have t := mul_le_mul_of_nonneg_left f P0
        have q : 0 ≤ (m : ℝ) / (i + 1) := by positivity
        have t2 := mul_le_mul_of_nonneg_right P1 q
        push_cast; linarith
    rw [e]
    refine le_trans (le_of_eq ?_) (gen m)
    ring

/-- The frozen test. -/
noncomputable def fstA (m i : ℕ) : ℝ := fstζ m i / fstd m i * fstS m i
noncomputable def fstκ (m : ℕ) : ℝ := √(1 / (fstw m 0 * (m + 1 / 2)))

theorem fstκ_pos (m : ℕ) : 0 < fstκ m := by
  have := (fstw_bounds m 0).1
  unfold fstκ; positivity

theorem fstA_pos {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : 0 < fstA m i :=
  mul_pos (div_pos (fstζ_pos hm i) (fstd_pos m i)) (fstS_pos m i)

theorem fstA_sq {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : fstA m i ^ 2 = fstκ m ^ 2 * ((i + m + 1 / 2) * fstw m i) := by
  have w0 := (fstw_bounds m 0).1
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold fstκ
  rw [Real.sq_sqrt (by positivity)]
  induction i with
  | zero => simp only [fstA, fstζ, fstd_zero, fstS_zero, range_zero, prod_empty, Nat.cast_zero]; field_simp; simp; ring
  | succ i ih =>
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h0 := fsth_pos hm i
    have e1 : fstζ m (i + 1) = fstζ m i * (1 / √(fsth m (i + 1))) := prod_range_succ _ _
    have d1 := fstd_succ m i
    have s1 := fstS_succ m i
    have dp := fstd_pos m i
    have dp' := fstd_pos m (i + 1)
    have a1 : 0 < (i : ℝ) + m + 1 / 2 := by positivity
    have e2 : fstA m (i + 1) = fstA m i * (1 / √(fsth m (i + 1))) * ((i + m + 1) / (i + m + 1 / 2)) := by
      have ed : fstd m (i + 1) = fstd m i * (i + m + 1 / 2) / (i + 1) := by
        rw [eq_div_iff (by positivity)]; exact d1
      have es : fstS m (i + 1) = (i + m + 1) * fstS m i / (i + 1) := by
        rw [eq_div_iff (by positivity)]; linarith
      unfold fstA; rw [e1, ed, es]; field_simp
    have hh : 1 / fsth m (i + 1) = (i + m + 1 / 2) * (i + 1 + m + 1 / 2) / ((i + 1) * (i + 1 + 2 * m)) := by
      unfold fsth; push_cast; rw [one_div_div]; congr 1; ring
    have w1 := fstAsc_succ m ((i : ℝ) + 1)
    have w2 := fstAsc_succ m ((i : ℝ) + m + 1)
    have p1 : 0 < fstAsc m ((i : ℝ) + 1) := fstAsc_pos m (by positivity)
    have p2 : 0 < fstAsc m ((i : ℝ) + m + 1) := fstAsc_pos m (by positivity)
    have p3 : 0 < fstAsc m ((i : ℝ) + m + 1 + 1) := fstAsc_pos m (by positivity)
    have ew : fstw m (i + 1) = fstw m i * ((i + m + 1) ^ 2 / ((i + 1) * (i + 1 + 2 * m))) := by
      unfold fstw
      push_cast
      rw [show (i : ℝ) + 1 + m + 1 = i + m + 1 + 1 by ring]
      have x1 : fstAsc m ((i : ℝ) + 1 + 1) = fstAsc m ((i : ℝ) + 1) * (i + 1 + m) / (i + 1) := by
        rw [eq_div_iff (by positivity)]; exact w1
      have x2 : fstAsc m ((i : ℝ) + m + 1 + 1) = fstAsc m ((i : ℝ) + m + 1) * (i + m + 1 + m) / (i + m + 1) := by
        rw [eq_div_iff (by positivity)]; exact w2
      rw [x1, x2]; field_simp; ring
    rw [e2, mul_pow, mul_pow, ih, div_pow, Real.sq_sqrt h0.le, one_pow, hh, ew]
    push_cast
    field_simp

/-- `A_i = κ √n + O(1/√n)`. -/
theorem fstA_near {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    |fstA m i / fstκ m - √((i : ℝ) + 1)| ≤ m ^ 2 * firstP i := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have k := fstκ_pos m
  obtain ⟨w0, w1, w2⟩ := fstw_bounds m i
  obtain ⟨x, hx⟩ : ∃ x, x = fstA m i / fstκ m := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact div_pos (fstA_pos hm i) k
  have xsq : x ^ 2 = (i + m + 1 / 2) * fstw m i := by
    rw [hx, div_pow, fstA_sq hm i]; field_simp
  have s := Real.sqrt_pos.2 (by positivity : 0 < (i : ℝ) + 1)
  have ss := Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 1)
  have up : x ^ 2 ≤ i + 1 + m ^ 2 := by rw [xsq]; nlinarith
  have lo : (i : ℝ) + 1 - m ^ 2 ≤ x ^ 2 := by
    rw [xsq]
    have t := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ (i : ℝ) + 1)
    have e : ((i : ℝ) + 1) * (1 - m ^ 2 / (i + 1)) = i + 1 - m ^ 2 := by field_simp
    nlinarith
  rw [← hx]
  unfold firstP
  rw [mul_one_div, le_div_iff₀ s, ← abs_of_pos s, ← abs_mul, abs_of_pos s]
  obtain ⟨y, hy⟩ : ∃ y, y = √((i : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hy] at s ss ⊢
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [mul_pos x0 s]
  · nlinarith [mul_pos x0 s]

/-! ### Sums -/

theorem firstP_sum (M : ℕ) : ∑ i ∈ range M, firstP i ≤ 2 * √(M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    unfold firstP
    push_cast
    have s := Real.sqrt_pos.2 (by positivity : 0 < (M : ℝ) + 1)
    have s1 := Real.sq_sqrt (by positivity : 0 ≤ (M : ℝ) + 1)
    have s2 := Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    have : 1 / √((M : ℝ) + 1) ≤ 2 * √((M : ℝ) + 1) - 2 * √(M : ℝ) := by
      rw [div_le_iff₀ s]; nlinarith [sq_nonneg (√((M : ℝ) + 1) - √(M : ℝ))]
    unfold firstP at ih
    linarith

theorem firstP_sum_three (M : ℕ) : ∑ i ∈ range M, firstP i * (1 / ((i : ℝ) + 1)) ≤ 3 := by
  have h : ∀ M : ℕ, ∑ i ∈ range (M + 1), firstP i * (1 / ((i : ℝ) + 1)) ≤ 3 - 2 * firstP M := by
    intro M
    induction M with
    | zero => simp [firstP]; norm_num
    | succ M ih =>
      rw [sum_range_succ]
      have e : firstP (M + 1) * (1 / (((M + 1 : ℕ) : ℝ) + 1)) ≤ 2 * firstP M - 2 * firstP (M + 1) := by
        have q := firstP_sqrt M
        have p0 := firstP_pos M
        have p1 := firstP_pos (M + 1)
        have a0 : firstP M * √((M : ℝ) + 1) = 1 := by unfold firstP; field_simp
        have a1 : firstP (M + 1) * √((M : ℝ) + 2) = 1 := by
          unfold firstP; push_cast; rw [show (M : ℝ) + 1 + 1 = M + 2 by ring]; field_simp
        have a2 : 1 / (((M + 1 : ℕ) : ℝ) + 1) = firstP (M + 1) ^ 2 := (firstP_sq _).symm
        rw [a2]
        have t := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2 * (firstP M * firstP (M + 1)))
        have t2 : 2 * (firstP M * firstP (M + 1)) * √((M : ℝ) + 1) = 2 * firstP (M + 1) := by
          linear_combination 2 * firstP (M + 1) * a0
        have t3 : 2 * (firstP M * firstP (M + 1)) * √((M : ℝ) + 2) = 2 * firstP M := by
          linear_combination 2 * firstP M * a1
        have t4 : firstP (M + 1) * firstP (M + 1) ^ 2 ≤ firstP M * firstP (M + 1) * firstP (M + 1) := by
          have := mul_le_mul_of_nonneg_right (firstP_succ M) (sq_nonneg (firstP (M + 1)))
          linarith
        rw [mul_add, t2, t3] at t
        linarith
      linarith
  have p := (firstP_pos M).le
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ M)) fun i _ _ => ?_).trans
    ((h M).trans (by linarith))
  exact mul_nonneg (firstP_pos i).le (by positivity)

/-- `1/√n` up to `N` and `N/n^{3/2}` beyond. -/
noncomputable def firstQ (N : ℝ) (j : ℕ) : ℝ :=
  if (j : ℝ) + 1 ≤ N then firstP j else N * (firstP j * (1 / ((j : ℝ) + 1)))

theorem firstQ_sum {N : ℝ} (hN : 0 < N) (M : ℕ) : ∑ j ∈ range M, firstQ N j ≤ 8 * √N := by
  have sN := Real.sqrt_pos.2 hN
  have sN2 := Real.sq_sqrt hN.le
  have h : ∑ j ∈ range M, firstQ N j ≤ 8 * (√N - N / (√(M : ℝ) + √N)) := by
    induction M with
    | zero =>
      have : N / √N = √N := by rw [div_eq_iff sN.ne']; linarith
      simp [this]
    | succ M ih =>
      rw [sum_range_succ]
      obtain ⟨y, hy⟩ : ∃ y, y = √((M : ℝ) + 1) := ⟨_, rfl⟩
      obtain ⟨x, hx⟩ : ∃ x, x = √(M : ℝ) := ⟨_, rfl⟩
      obtain ⟨n, hn⟩ : ∃ n, n = √N := ⟨_, rfl⟩
      have y0 : 0 < y := by rw [hy]; positivity
      have x0 : 0 ≤ x := by rw [hx]; positivity
      have y2 : y ^ 2 = M + 1 := by rw [hy]; exact Real.sq_sqrt (by positivity)
      have x2 : x ^ 2 = M := by rw [hx]; exact Real.sq_sqrt (Nat.cast_nonneg M)
      have xy : x ≤ y := by rw [hx, hy]; exact Real.sqrt_le_sqrt (by linarith)
      push_cast
      rw [← hx, ← hn] at ih
      rw [← hy, ← hn]
      rw [← hn] at sN sN2
      have key : firstQ N M ≤ 8 * (N / (x + n) - N / (y + n)) := by
        have d : N / (x + n) - N / (y + n) = N * (y - x) / ((x + n) * (y + n)) := by field_simp; ring
        have g : 1 ≤ 2 * y * (y - x) := by nlinarith
        have d2 : N / (2 * y * (y + n) ^ 2) ≤ N / (x + n) - N / (y + n) := by
          rw [d, div_le_div_iff₀ (by positivity) (by positivity)]
          have c1 : (x + n) * (y + n) ≤ (y + n) ^ 2 := by nlinarith
          have c2 : 0 ≤ N * (y + n) ^ 2 := by positivity
          have c3 := mul_le_mul_of_nonneg_left g c2
          have c4 := mul_le_mul_of_nonneg_left c1 hN.le
          linarith
        refine le_trans ?_ (mul_le_mul_of_nonneg_left d2 (by norm_num))
        have ep : firstP M = 1 / y := by rw [hy]; rfl
        unfold firstQ
        have e8 : 8 * (n ^ 2 / (2 * y * (y + n) ^ 2)) = 4 * n ^ 2 / (y * (y + n) ^ 2) := by field_simp; ring
        rw [ep, ← y2, ← sN2, e8]
        split_ifs with hc
        · have : y ≤ n := by nlinarith
          rw [div_le_div_iff₀ y0 (by positivity)]
          have : (y + n) ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          nlinarith [mul_le_mul_of_nonneg_left this y0.le]
        · have : n ≤ y := by nlinarith
          rw [show n ^ 2 * (1 / y * (1 / y ^ 2)) = n ^ 2 / y ^ 3 by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (y + n) ^ 2 ≤ (2 * y) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ n ^ 2 * y)
          linarith
      linarith
  have : 0 ≤ N / (√(M : ℝ) + √N) := by positivity
  linarith

/-- `d_j ≤ d_m 2^j`. -/
theorem fstd_geom {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : fstd m j ≤ fstd m m * 2 ^ j := by
  have p := fstd_pos m m
  induction j with
  | zero => rw [pow_zero, mul_one]; exact fstd_mono hm (Nat.zero_le m)
  | succ j ih =>
    rcases Nat.lt_or_ge j m with h | h
    · refine (fstd_mono hm h).trans (le_mul_of_one_le_right p.le (one_le_pow₀ (by norm_num)))
    · have e := fstd_succ m j
      have pj := fstd_pos m j
      have hj : (m : ℝ) ≤ j := by exact_mod_cast h
      have : fstd m (j + 1) ≤ 2 * fstd m j := by
        have j0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        refine le_of_mul_le_mul_right ?_ j0
        rw [e]; nlinarith
      rw [pow_succ]; linarith

end LowerDegrees
