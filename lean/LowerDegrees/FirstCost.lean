/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 2, (8): the cost of the transfer on the first
layer; and the reduction of the lower bound of Theorem 1.2 to a test array.
-/
import LowerDegrees.FirstProfile

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope

/-- `b_i = β n^{-3/2}` with `β = m/√2 + O(n/N + 1/n)` and `β = O(e^{-εn/N})`. -/
theorem first_norm {m : ℕ} (hm : 1 ≤ m) : ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ a b r : ℕ, a + 2 ≤ b → r ≤ a →
    ∀ i ≤ r, ∃ β : ℝ, transfer b m a r m i = β * (firstP i * (1 / ((i : ℝ) + 1))) ∧
      |β - m / √2| ≤ K * (((i : ℝ) + 1) / layerScale b m a r + 1 / ((i : ℝ) + 1)) ∧
      |β| ≤ K * Real.exp (-(ε * (((i : ℝ) + 1) / layerScale b m a r))) := by
  obtain ⟨M, ε, hM, hε, -, H⟩ := first_transfer m m le_rfl
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨C, hC, hasy⟩ := firstO_asymp m'
  set m := m' + 1 with hmdef
  refine ⟨M + C, ε, by positivity, hε, fun a b r hab hr i hi => ?_⟩
  have N0 := firstScale_pos (m := m) hab r
  have hrho : firstDen b m a r / b = 1 / layerScale b m a r := by rw [firstScale_eq, one_div_div]
  obtain ⟨h1, h2⟩ := H a b r hab hr
  have h1 := h1 i hi
  have h2 := h2 i hi
  have h3 := hasy i
  rw [hrho] at h1 h2
  have pp := firstP_pos i
  have n0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  obtain ⟨q, hq⟩ : ∃ q, q = firstP i * (1 / ((i : ℝ) + 1)) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have h3' : |firstO m i - (m : ℝ) / √2 * q| ≤ C * (q * (1 / ((i : ℝ) + 1))) := by rw [hq]; exact h3
  have e1 : M * firstP i * (1 / layerScale b m a r) = M * (((i : ℝ) + 1) / layerScale b m a r) * q := by
    rw [hq]; field_simp
  rw [e1] at h2
  rw [← hq] at h1 ⊢
  refine ⟨transfer b m a r m i / q, by field_simp, ?_, ?_⟩
  · rw [show transfer b m a r m i / q - m / √2 = (transfer b m a r m i - m / √2 * q) / q by field_simp,
      abs_div, abs_of_pos q0, div_le_iff₀ q0]
    refine (abs_sub_le _ (firstO m i) _).trans ((add_le_add h2 h3').trans ?_)
    have w1 : 0 ≤ C * (((i : ℝ) + 1) / layerScale b m a r) * q := by positivity
    have w2 : 0 ≤ M * (1 / ((i : ℝ) + 1)) * q := by positivity
    linarith
  · rw [abs_div, abs_of_pos q0, div_le_iff₀ q0]
    refine h1.trans ?_
    have ex : -(ε * (1 / layerScale b m a r) * ((i : ℝ) + 1)) = -(ε * (((i : ℝ) + 1) / layerScale b m a r)) := by
      ring
    rw [ex]
    have : 0 ≤ C * Real.exp (-(ε * (((i : ℝ) + 1) / layerScale b m a r))) * q := by positivity
    linarith

/-! ### Sums -/

/-- The weight that is `1/N` up to `N` and `N/n²` beyond, up to constants. -/
noncomputable def firstTail (N : ℝ) (i : ℕ) : ℝ := N / ((i + N) * (i + 1 + N))

theorem firstTail_nonneg {N : ℝ} (hN : 0 < N) (i : ℕ) : 0 ≤ firstTail N i := by unfold firstTail; positivity

theorem firstTail_sum {N : ℝ} (hN : 0 < N) (M : ℕ) : ∑ i ∈ range M, firstTail N i ≤ 1 := by
  have : ∑ i ∈ range M, firstTail N i = 1 - N / (M + N) := by
    induction M with
    | zero => simp [hN.ne']
    | succ M ih =>
      rw [sum_range_succ, ih]; unfold firstTail; push_cast; field_simp; ring
  rw [this]
  have : 0 ≤ N / (M + N) := by positivity
  linarith

theorem firstTail_low {N : ℝ} (hN : 0 < N) {i : ℕ} (h : (i : ℝ) + 1 ≤ N) : 1 / N ≤ 4 * firstTail N i := by
  unfold firstTail
  rw [← mul_div_assoc, div_le_div_iff₀ hN (by positivity)]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith

theorem firstTail_high {N : ℝ} (hN : 0 < N) {i : ℕ} (h : N < (i : ℝ) + 1) :
    N / ((i : ℝ) + 1) ^ 2 ≤ 4 * firstTail N i := by
  unfold firstTail
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((i : ℝ) + N) * (i + 1 + N) ≤ 4 * (i + 1) ^ 2 := by nlinarith
  nlinarith

theorem first_sum_sq (M : ℕ) : ∑ i ∈ range M, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ M : ℕ, ∑ i ∈ range (M + 1), 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [sum_range_succ]
      push_cast
      have : 1 / ((M : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      linarith
  have q : 0 ≤ 1 / ((M : ℝ) + 1) := by positivity
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ M)) fun i _ _ => by positivity).trans
    ((h M).trans (by linarith))

theorem first_harmonic_le {N : ℝ} (hN : 0 < N) (M : ℕ) :
    ∑ i ∈ range M, (if (i : ℝ) + 1 ≤ N then 1 / ((i : ℝ) + 1) else 0) ≤ 1 + Real.log (1 + N) := by
  have hl : 0 ≤ Real.log (1 + N) := Real.log_nonneg (by linarith)
  rcases lt_or_ge N 1 with h | h
  · have z : ∀ i ∈ range M, (if (i : ℝ) + 1 ≤ N then 1 / ((i : ℝ) + 1) else 0) = 0 := fun i _ => by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      exact ite_eq_right (by linarith)
    rw [sum_eq_zero z]
    linarith
  · have a := harmonic_floor_le_one_add_log N h
    have b : Real.log N ≤ Real.log (1 + N) := Real.log_le_log hN (by linarith)
    refine le_trans ?_ (a.trans (by linarith))
    rw [← sum_filter]
    unfold harmonic
    push_cast
    refine (sum_le_sum_of_subset_of_nonneg (t := range ⌊N⌋₊) ?_ fun i _ _ => by positivity).trans
      (le_of_eq (sum_congr rfl fun i _ => by rw [one_div]))
    intro i hi
    rw [mem_filter] at hi
    rw [mem_range, Nat.lt_iff_add_one_le, Nat.le_floor_iff hN.le]
    push_cast; exact hi.2

theorem first_harmonic_ge {N : ℝ} (hN : 0 < N) {M : ℕ} (hM : N ≤ M) :
    Real.log (1 + N) - 1 ≤ ∑ i ∈ range M, (if (i : ℝ) + 1 ≤ N then 1 / ((i : ℝ) + 1) else 0) := by
  have a := log_add_one_le_harmonic ⌊N⌋₊
  have f := Nat.lt_floor_add_one N
  have f1 := Nat.floor_le hN.le
  have f0 : (0 : ℝ) ≤ (⌊N⌋₊ : ℝ) := Nat.cast_nonneg _
  have b : Real.log (1 + N) ≤ Real.log ((⌊N⌋₊ : ℝ) + 1) + 1 := by
    have : 1 + N ≤ ((⌊N⌋₊ : ℝ) + 1) * Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    refine (Real.log_le_log (by linarith) this).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have c : ((harmonic ⌊N⌋₊ : ℚ) : ℝ) ≤ ∑ i ∈ range M, (if (i : ℝ) + 1 ≤ N then 1 / ((i : ℝ) + 1) else 0) := by
    rw [← sum_filter]
    unfold harmonic
    push_cast
    refine (le_of_eq (sum_congr rfl fun i _ => by rw [one_div])).trans
      (sum_le_sum_of_subset_of_nonneg (s := range ⌊N⌋₊) ?_ fun i _ _ => by positivity)
    intro i hi
    have hi' : i + 1 ≤ ⌊N⌋₊ := mem_range.1 hi
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ N := (Nat.le_floor_iff hN.le).1 hi'
    rw [mem_filter, mem_range]
    refine ⟨?_, by push_cast at h1; exact h1⟩
    have : ((i + 1 : ℕ) : ℝ) ≤ M := h1.trans hM
    exact_mod_cast this
  push_cast at a
  linarith

/-! ### The charge of the transfer -/

theorem first_omega {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : ((i : ℝ) + 1) ^ 2 ≤ omega m i ∧
    omega m i ≤ ((i : ℝ) + 1) ^ 2 + 2 * m ^ 2 * (i + 1) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold omega
  constructor <;> nlinarith [mul_nonneg hi (by linarith : (0 : ℝ) ≤ m - 1), mul_nonneg hi (mul_nonneg
    (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m - 1))]

theorem firstP_sq (i : ℕ) : firstP i ^ 2 = 1 / ((i : ℝ) + 1) := by
  unfold firstP; rw [div_pow, Real.sq_sqrt (by positivity), one_pow]

theorem first_exp_le {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) : Real.exp (-(ε * x)) ≤ 1 / (ε * x) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (ε * x)])

theorem first_term {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b r : ℕ, a + 2 ≤ b → r ≤ a → ∀ i ≤ r,
    omega m i * transfer b m a r m i ^ 2 ≤
      (m : ℝ) ^ 2 / 2 * (if (i : ℝ) + 1 ≤ layerScale b m a r then 1 / ((i : ℝ) + 1) else 0) +
        K * (1 / ((i : ℝ) + 1) ^ 2 + firstTail (layerScale b m a r) i) := by
  obtain ⟨K, ε, hK, hε, H⟩ := first_norm hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = m / √2 := ⟨_, rfl⟩
  have γ0 : 0 ≤ γ := by rw [hγ]; positivity
  have γsq : γ ^ 2 = (m : ℝ) ^ 2 / 2 := by rw [hγ, div_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * γ * K + 2 * K ^ 2 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨2 * m ^ 2 * (γ ^ 2 + 2 * c) + 4 * c + 4 * ((1 + 2 * m ^ 2) * K ^ 2 / ε), by positivity,
    fun a b r hab hr i hi => ?_⟩
  obtain ⟨β, h1, h2, h3⟩ := H a b r hab hr i hi
  have N0 := firstScale_pos (m := m) hab r
  obtain ⟨N, hN⟩ : ∃ N, N = layerScale b m a r := ⟨_, rfl⟩
  rw [← hN] at h2 h3 N0 ⊢
  rw [← hγ] at h2
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = i + 1 := ⟨_, rfl⟩
  have n1 : 1 ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have n0 : 0 < n := by linarith
  have t0 := firstTail_nonneg N0 i
  have e : omega m i * transfer b m a r m i ^ 2 ≤ (1 / n + 2 * m ^ 2 * (1 / n ^ 2)) * β ^ 2 := by
    rw [h1, mul_pow, mul_pow, firstP_sq, ← hn]
    calc _ ≤ (n ^ 2 + 2 * m ^ 2 * n) * (β ^ 2 * (1 / n * (1 / n) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by rw [hn]; exact (first_omega hm i).2) (by positivity)
      _ = _ := by field_simp
  refine e.trans ?_
  rw [← hn] at h2 h3 ⊢
  rw [← γsq]
  split_ifs with hs
  · obtain ⟨D, hD⟩ : ∃ D, D = n / N + 1 / n := ⟨_, rfl⟩
    have d1 : n / N ≤ 1 := (div_le_one N0).2 hs
    have d2 : 1 / n ≤ 1 := (div_le_one n0).2 n1
    have D0 : 0 ≤ D := by rw [hD]; positivity
    have D2 : D ≤ 2 := by linarith
    rw [← hD] at h2
    have b2 : β ^ 2 ≤ γ ^ 2 + c * D := by
      have a1 : |β| ≤ γ + K * D := by
        have := abs_sub_abs_le_abs_sub β γ
        rw [abs_of_nonneg γ0] at this; linarith
      have a2 := pow_le_pow_left₀ (abs_nonneg β) a1 2
      rw [sq_abs] at a2
      have : K ^ 2 * D ^ 2 ≤ K ^ 2 * (2 * D) := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      rw [hc]; nlinarith
    have b3 : β ^ 2 ≤ γ ^ 2 + 2 * c := by nlinarith
    have t1 := firstTail_low N0 (i := i) (by rw [← hn]; exact hs)
    have e1 : 1 / n * (γ ^ 2 + c * D) = γ ^ 2 * (1 / n) + c * (1 / N + 1 / n ^ 2) := by
      rw [hD]; field_simp
    have s1 : 1 / n * β ^ 2 ≤ γ ^ 2 * (1 / n) + c * (1 / N + 1 / n ^ 2) := by
      rw [← e1]; exact mul_le_mul_of_nonneg_left b2 (by positivity)
    have s2 : 2 * (m : ℝ) ^ 2 * (1 / n ^ 2) * β ^ 2 ≤ 2 * m ^ 2 * (1 / n ^ 2) * (γ ^ 2 + 2 * c) :=
      mul_le_mul_of_nonneg_left b3 (by positivity)
    have s3 := mul_le_mul_of_nonneg_left t1 c0
    have s4 : 0 ≤ (2 * (m : ℝ) ^ 2 * (γ ^ 2 + 2 * c) + 4 * ((1 + 2 * m ^ 2) * K ^ 2 / ε)) * firstTail N i := by
      positivity
    have s5 : 0 ≤ (3 * c + 4 * ((1 + 2 * m ^ 2) * K ^ 2 / ε)) * (1 / n ^ 2) := by positivity
    linarith
  · have hs' : N < n := not_le.1 hs
    have t1 := firstTail_high N0 (i := i) (by rw [← hn]; exact hs')
    rw [← hn] at t1
    have x0 : 0 < n / N := by positivity
    have b2 : β ^ 2 ≤ K ^ 2 * (1 / (ε * (n / N))) := by
      have a2 := pow_le_pow_left₀ (abs_nonneg β) h3 2
      rw [sq_abs, mul_pow] at a2
      refine a2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have e1 : Real.exp (-(ε * (n / N))) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 < ε * (n / N) := by positivity
        linarith)
      have e2 := (Real.exp_pos (-(ε * (n / N)))).le
      exact (by nlinarith : _ ≤ Real.exp (-(ε * (n / N)))).trans (first_exp_le hε x0)
    have f : 1 / n + 2 * (m : ℝ) ^ 2 * (1 / n ^ 2) ≤ (1 + 2 * m ^ 2) * (1 / n) := by
      have : 1 / n ^ 2 ≤ 1 / n := one_div_le_one_div_of_le n0 (by nlinarith)
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * (m : ℝ) ^ 2)
      linarith
    have s1 : (1 / n + 2 * (m : ℝ) ^ 2 * (1 / n ^ 2)) * β ^ 2 ≤ (1 + 2 * m ^ 2) * K ^ 2 / ε * (N / n ^ 2) := by
      refine (mul_le_mul f b2 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
      field_simp
    have s2 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ (1 + 2 * (m : ℝ) ^ 2) * K ^ 2 / ε)
    have s4 : 0 ≤ (2 * (m : ℝ) ^ 2 * (γ ^ 2 + 2 * c) + 4 * c) * firstTail N i := by positivity
    have s5 : 0 ≤ (2 * (m : ℝ) ^ 2 * (γ ^ 2 + 2 * c) + 4 * c + 4 * ((1 + 2 * m ^ 2) * K ^ 2 / ε)) * (1 / n ^ 2) := by
      positivity
    linarith

/-- **(8), the upper half**: `∑ ω_i b_i² ≤ (m²/2) log(1 + N) + O_m(1)`. -/
theorem first_cost {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b r : ℕ, a + 2 ≤ b → r ≤ a →
    shellCost m r (transfer b m a r m) ≤ (m : ℝ) ^ 2 / 2 * Real.log (1 + layerScale b m a r) + K := by
  obtain ⟨K, hK, H⟩ := first_term hm
  refine ⟨(m : ℝ) ^ 2 / 2 + 3 * K, by positivity, fun a b r hab hr => ?_⟩
  have N0 := firstScale_pos (m := m) hab r
  have h1 := sum_le_sum fun i hi => H a b r hab hr i (Nat.lt_succ_iff.1 (mem_range.1 hi))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib] at h1
  have h2 := mul_le_mul_of_nonneg_left (first_harmonic_le N0 (r + 1)) (by positivity : 0 ≤ (m : ℝ) ^ 2 / 2)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (first_sum_sq (r + 1)) (firstTail_sum N0 (r + 1))) hK
  refine le_trans (le_of_eq rfl) (h1.trans ?_)
  linarith

/-! ### The minimum -/

section
variable {b m a r L : ℕ}

theorem first_layerCost_nonneg (x : ℕ → ℕ → ℝ) : 0 ≤ layerCost m r L x :=
  sum_nonneg fun l _ => sum_nonneg fun i _ => mul_nonneg (by unfold omega; positivity) (sq_nonneg _)

theorem first_min_le {x : ℕ → ℕ → ℝ} (h : LayerFeasible b m a r L x) :
    layerMin b m a r L ≤ layerCost m r L x :=
  csInf_le ⟨0, by rintro e ⟨x, -, rfl⟩; exact first_layerCost_nonneg x⟩ ⟨x, h, rfl⟩

/-- The transfer on the first layer. -/
theorem first_feasible (hab : a + 2 ≤ b) (hpar : a % 2 = b % 2) (hr : r ≤ a) (hL : 1 ≤ L) :
    LayerFeasible b m a r L (fun i l => if l = 0 then transfer b m a r m i else 0) := by
  intro y hy
  have h := represents_aux (m := m) (by omega : 1 ≤ b) (by omega : a < b) hpar hr y hy
  have h0 : 0 ∈ (range L).filter (fun l => 2 * l ≤ r) := by simp; omega
  rw [sum_eq_single_of_mem 0 h0 fun l _ hl => sum_eq_zero fun i _ => by simp [hl]]
  simp only [ite_true, mul_zero, Nat.sub_zero]
  exact h

theorem first_le_min (hab : a + 2 ≤ b) (hpar : a % 2 = b % 2) (hr : r ≤ a) (hL : 1 ≤ L) {c : ℝ}
    (h : ∀ x, LayerFeasible b m a r L x → c ≤ layerCost m r L x) : c ≤ layerMin b m a r L :=
  le_csInf ⟨_, _, first_feasible hab hpar hr hL, rfl⟩ (by rintro e ⟨x, hx, rfl⟩; exact h x hx)

/-- The lower bound from a test array. -/
theorem first_dual (hm : 1 ≤ m) (hL : 1 ≤ L) {x T : ℕ → ℕ → ℝ} {t : ℕ → ℝ} {γ ℓ C₁ C₂ : ℝ} (hγ : 0 ≤ γ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hT : ∀ i l, i + 2 * l ≤ r → |T i l| ≤ t i)
    (hS : γ * ℓ - C₁ ≤ ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1), x i l * T i l)
    (hW : ∑ i ∈ range (r + 1), t i ^ 2 / omega m i ≤ ℓ + C₂) :
    γ ^ 2 / L * ℓ - (2 * γ * C₁ + γ ^ 2 * C₂) ≤ layerCost m r L x := by
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0 : ℝ) < L := by linarith
  have ω0 : ∀ i, 0 < omega m i := fun i =>
    lt_of_lt_of_le (by positivity) (first_omega hm i).1
  have W0 : 0 ≤ ∑ i ∈ range (r + 1), t i ^ 2 / omega m i :=
    sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (ω0 i).le
  have pt : ∀ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∀ i ∈ range (r - 2 * l + 1),
      2 * (γ / L) * (x i l * T i l) - (γ / L) ^ 2 * (t i ^ 2 / omega m i) ≤ omega m i * x i l ^ 2 := by
    intro l hl i hi
    have h1 : 2 * l ≤ r := (mem_filter.1 hl).2
    have h2 := mem_range.1 hi
    have h3 : T i l ^ 2 ≤ t i ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hT i l (by omega)) 2
    have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (ω0 i).le) (sq_nonneg (γ / L))
    have h5 : 0 ≤ omega m i * (x i l - γ / L * T i l / omega m i) ^ 2 := mul_nonneg (ω0 i).le (sq_nonneg _)
    have h6 : omega m i * (x i l - γ / L * T i l / omega m i) ^ 2 = omega m i * x i l ^ 2 -
        2 * (γ / L) * (x i l * T i l) + (γ / L) ^ 2 * (T i l ^ 2 / omega m i) := by
      have := (ω0 i).ne'
      field_simp; ring
    linarith
  have s := sum_le_sum fun l hl => sum_le_sum (pt l hl)
  simp only [sum_sub_distrib, ← mul_sum] at s
  have w : ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1), t i ^ 2 / omega m i ≤
      L * ∑ i ∈ range (r + 1), t i ^ 2 / omega m i := by
    have c : (((range L).filter (fun l => 2 * l ≤ r)).card : ℝ) ≤ L := by
      exact_mod_cast (card_filter_le _ _).trans (card_range L).le
    refine (sum_le_card_nsmul _ _ (∑ i ∈ range (r + 1), t i ^ 2 / omega m i) fun l _ => ?_).trans ?_
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        fun i _ _ => div_nonneg (sq_nonneg _) (ω0 i).le
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right c W0
  have s1 := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2 * (γ / L))
  have s2 := mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left hW L0.le)) (sq_nonneg (γ / L))
  have e1 : (γ / L) ^ 2 * (L * (ℓ + C₂)) = γ ^ 2 / L * ℓ + γ ^ 2 * C₂ / L := by field_simp
  have e2 : 2 * (γ / L) * (γ * ℓ - C₁) = 2 * (γ ^ 2 / L * ℓ) - 2 * γ * C₁ / L := by field_simp
  have d1 : 2 * γ * C₁ / L ≤ 2 * γ * C₁ := div_le_self (by positivity) L1
  have d2 : γ ^ 2 * C₂ / L ≤ γ ^ 2 * C₂ := div_le_self (by positivity) L1
  unfold layerCost
  linarith

end

end LowerDegrees
