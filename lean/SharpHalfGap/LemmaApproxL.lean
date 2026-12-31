/-
"The Sharp Five-Valent Gap at Common Spin One Half", Lemma 3.1 at the left end: `D(x)` against `a(x)` on
`(0, L/2)`.
-/
import SharpHalfGap.LemmaCoefs
import SharpHalfGap.PhaseLeft

namespace SharpHalfGap

open Finset MeasureTheory

variable {d M : ℕ}

/-- `|E - f| + |E² - f²|`. -/
noncomputable def errF (E f : ℝ → ℝ) (x : ℝ) : ℝ := |E x - f x| + |E x ^ 2 - f x ^ 2|

lemma errF_nonneg (E f : ℝ → ℝ) (x : ℝ) : 0 ≤ errF E f x := by unfold errF; positivity

lemma uF_eq_vL (d M n : ℕ) : uF d M n = vL d n - ∑ i ∈ range n, (mI d i - phMu d M i) := by
  have h : vL d n = hL d + ∑ i ∈ range n, mI d i := by
    induction n with
    | zero => simp [vL_zero]
    | succ n ih =>
      rw [sum_range_succ, ← add_assoc, ← ih]
      have := vL_succ d n
      have e : mI d n = 1 / ((n : ℝ) + 1) - hL d * (1 / (((n : ℝ) + 1) * (n + 2))) := by
        unfold mI hL; split_ifs
        · ring
        · field_simp; ring
      linarith
  rw [h, sum_sub_distrib]; unfold uF hL; ring

/-- `0 ≤ v_n - u_n ≤ n/p`. -/
lemma vL_sub_uF (d M n : ℕ) : 0 ≤ vL d n - uF d M n ∧ vL d n - uF d M n ≤ n / ((M : ℝ) + 1) := by
  rw [uF_eq_vL, sub_sub_cancel]
  refine ⟨sum_nonneg fun i _ => (mu_sub d M i).1, ?_⟩
  refine (sum_le_sum fun i _ => (mu_sub d M i).2).trans (le_of_eq ?_)
  simp [div_eq_mul_inv]

lemma uF_zero (d M : ℕ) : uF d M 0 = hL d := by simp [uF, hL]

/-- `L = log p + O(1)`. -/
lemma lenL_bounds (_hd : d = 1 ∨ d = 2) (hM : 1 ≤ M) :
    Real.log ((M : ℝ) + 1) - 1 ≤ lenL d M ∧ lenL d M ≤ Real.log ((M : ℝ) + 1) + 2 := by
  obtain ⟨h1, h2⟩ := vL_sub_uF d M M
  obtain ⟨h3, h4⟩ := le_vL d M
  have h5 := log_le_hn M
  have h6 := hn_le_log hM
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h7 : (M : ℝ) / (M + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h8 : (1 : ℝ) / 2 / ((M : ℝ) + 1) ≤ 1 := by rw [div_div, div_le_one (by positivity)]; linarith
  have h9 : Real.log M ≤ Real.log ((M : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  unfold lenL
  constructor <;> linarith

/-- The mismatch of the two step functions. -/
noncomputable def misF (d M n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range n, (Set.Ioc (uF d M j) (vL d j)).indicator (fun _ => 1 / ((j : ℝ) + 1)) x

lemma misF_nonneg (d M n : ℕ) (x : ℝ) : 0 ≤ misF d M n x :=
  sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => by positivity) x

lemma misF_int (d M n : ℕ) : Integrable (misF d M n) := by
  unfold misF
  refine integrable_finsetSum _ fun j _ => ?_
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp)

lemma misF_integral (d M n : ℕ) : ∫ x, misF d M n x ≤ n / ((M : ℝ) + 1) := by
  unfold misF
  rw [integral_finsetSum _ fun j _ => by
    rw [integrable_indicator_iff measurableSet_Ioc]; exact integrableOn_const (by simp)]
  have h : ∀ j ∈ range n, ∫ x, (Set.Ioc (uF d M j) (vL d j)).indicator (fun _ => 1 / ((j : ℝ) + 1)) x ≤
      1 / ((M : ℝ) + 1) := fun j _ => by
    obtain ⟨h1, h2⟩ := vL_sub_uF d M j
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal h1, mul_one_div, div_le_iff₀ (by positivity)]
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, one_mul]
    gcongr; linarith
  refine (sum_le_sum h).trans (le_of_eq ?_)
  simp [div_eq_mul_inv]

/-- Pointwise on the cell `(u_i, u_{i+1})`, `i < n ≤ M/2`. -/
lemma left_point {n i : ℕ} (hn2 : 2 * n ≤ M) (hin : i < n) {x : ℝ}
    (hx : x ∈ Set.Ioo (uF d M i) (uF d M (i + 1))) (hx0 : 0 < x) :
    errF (coefD d M) (coefA d) x ≤ 12 * (2 * n / M + misF d M n x) := by
  have hi : i < M := by omega
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hn' : (2 : ℝ) * n ≤ M := by exact_mod_cast hn2
  obtain ⟨m, hm⟩ : ∃ m, m = sInf {k : ℕ | x < vL d k} := ⟨_, rfl⟩
  have hv1 := (vL_sub_uF d M (i + 1)).1
  have hmi : m ≤ i + 1 := by rw [hm]; exact Nat.sInf_le (show x < vL d (i + 1) by linarith [hx.2])
  have hxm : x < vL d m := by rw [hm]; exact Nat.sInf_mem (exists_vL d x)
  have e1 : hn (i + 1) - hn m = ∑ j ∈ Ico m (i + 1), 1 / ((j : ℝ) + 1) := by
    unfold hn; rw [sum_Ico_eq_sub _ hmi]
  have h1 : hn (i + 1) - hn m ≤ misF d M n x := by
    rw [e1]; unfold misF
    calc _ = ∑ j ∈ Ico m (i + 1), (Set.Ioc (uF d M j) (vL d j)).indicator (fun _ => 1 / ((j : ℝ) + 1)) x := by
          refine sum_congr rfl fun j hj => ?_
          obtain ⟨j1, j2⟩ := mem_Ico.1 hj
          rw [Set.indicator_of_mem]
          exact ⟨(uF_mono d M (by omega : j ≤ i)).trans_lt hx.1,
            hxm.le.trans ((vL_strictMono d).monotone j1)⟩
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun j hj => by
          have := mem_Ico.1 hj; exact mem_range.2 (by omega)) fun j _ _ =>
          Set.indicator_nonneg (fun _ _ => by positivity) x
  have h2 : 0 ≤ hn (i + 1) - hn m := by rw [e1]; exact sum_nonneg fun j _ => by positivity
  have e2 : ∑ j ∈ range (i + 1), phRho d M j - hn (i + 1) = ∑ j ∈ range (i + 1), (phRho d M j - rI j) := by
    rw [sum_sub_distrib]; rfl
  have h3 : 0 ≤ ∑ j ∈ range (i + 1), phRho d M j - hn (i + 1) := by
    rw [e2]; exact sum_nonneg fun j hj => (rho_sub (by have := mem_range.1 hj; omega)).1
  have h4 : ∑ j ∈ range (i + 1), phRho d M j - hn (i + 1) ≤ 2 * n / M := by
    rw [e2]
    have : ∀ j ∈ range (i + 1), phRho d M j - rI j ≤ 2 / M := fun j hj => by
      have hj := mem_range.1 hj
      refine (rho_sub (by omega)).2.trans ?_
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
      rw [div_le_div_iff₀ (by linarith) hM]; linarith
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have hi' : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i + 1 ≤ n)
    calc _ ≤ (n : ℝ) * (2 / M) := by gcongr
      _ = _ := by ring
  have eD := coefD_cell hi hx
  have eA : coefA d x = hn m - x := by rw [hm]; rfl
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = coefD d M x - coefA d x := ⟨_, rfl⟩
  have d0 : 0 ≤ δ := by rw [hδ, eD, eA]; linarith
  have d1 : δ ≤ 2 * n / M + misF d M n x := by rw [hδ, eD, eA]; linarith
  have b1 : |coefD d M x| ≤ 4 := by
    rw [coefD_cell' hi hx]
    have a1 := abs_dF_half (d := d) (show 2 * (i + 1) ≤ M by omega)
    have a2 := phMu_le d M i
    have a3 : (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [i.cast_nonneg (α := ℝ)]
    have a4 := uF_succ d M i
    have := abs_le.1 a1
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have b2 : |coefA d x| ≤ 5 := (coefA_abs hx0).trans (by
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith)
  have e3 : errF (coefD d M) (coefA d) x = δ + δ * |coefD d M x + coefA d x| := by
    unfold errF
    rw [show coefD d M x ^ 2 - coefA d x ^ 2 = δ * (coefD d M x + coefA d x) by rw [hδ]; ring, abs_mul,
      ← hδ, abs_of_nonneg d0]
  have b3 := (abs_add_le (coefD d M x) (coefA d x)).trans (add_le_add b1 b2)
  rw [e3]
  nlinarith

lemma left_first {x : ℝ} (hx : x ∈ Set.Ioo 0 (uF d M 0)) : errF (coefD d M) (coefA d) x = 0 := by
  unfold errF
  rw [coefD_first hx, coefA_first (by rw [← uF_zero d M]; exact hx.2)]; simp

lemma errF_measurable {E f : ℝ → ℝ} (hE : Measurable E) (hf : Measurable f) : Measurable (errF E f) := by
  unfold errF; fun_prop

lemma ae_off (v : ℕ → ℝ) : ∀ᵐ x : ℝ, ∀ i, x ≠ v i := by
  rw [ae_all_iff]; intro i; simp [ae_iff, measure_singleton]

/-- The integral over `(0, T)`, `T ≤ u_n`, `n ≤ M/2`. -/
lemma left_integral {n : ℕ} (hn2 : 2 * n ≤ M) (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) (hTn : T ≤ uF d M n) :
    IntervalIntegrable (errF (coefD d M) (coefA d)) volume 0 T ∧
    ∫ x in 0..T, errF (coefD d M) (coefA d) x ≤ 12 * (T * (2 * n / M) + n / ((M : ℝ) + 1)) := by
  have iR : IntervalIntegrable (fun x => 12 * (2 * n / M + misF d M n x)) volume 0 T :=
    ((intervalIntegrable_const).add (misF_int d M n).intervalIntegrable).const_mul 12
  have hb : ∀ᵐ x : ℝ, x ∈ Set.Ioc 0 T → errF (coefD d M) (coefA d) x ≤ 12 * (2 * n / M + misF d M n x) := by
    filter_upwards [ae_off (uF d M)] with x hx hxT
    have h0 : 0 ≤ 2 * (n : ℝ) / M := by positivity
    rcases lt_or_ge x (uF d M 0) with h | h
    · rw [left_first ⟨hxT.1, h⟩]; have := misF_nonneg d M n x; linarith
    · rcases exists_cell (v := uF d M) n.zero_le h (hxT.2.trans hTn) with ⟨i, -, hi, hx'⟩ | ⟨i, -, -, hx'⟩
      · exact left_point hn2 hi hx' hxT.1
      · exact absurd hx' (hx i)
  have iL : IntervalIntegrable (errF (coefD d M) (coefA d)) volume 0 T := by
    refine iR.mono_fun' (errF_measurable (coefD_measurable d M) (coefA_measurable d)).aestronglyMeasurable ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT]
    filter_upwards [hb] with x hx hxT
    rw [Real.norm_eq_abs, abs_of_nonneg (errF_nonneg _ _ _)]; exact hx hxT
  refine ⟨iL, ?_⟩
  refine (intervalIntegral.integral_mono_ae_restrict hT iL iR ?_).trans ?_
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hb, ae_off (fun _ => 0)] with x hx h0 hxT
    exact hx ⟨lt_of_le_of_ne hxT.1 (Ne.symm (h0 0)), hxT.2⟩
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (misF_int d M n).intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h1 : ∫ x in 0..T, misF d M n x ≤ n / ((M : ℝ) + 1) := by
      rw [intervalIntegral.integral_of_le hT]
      exact (setIntegral_le_integral (misF_int d M n) (Filter.Eventually.of_forall (misF_nonneg d M n))).trans
        (misF_integral d M n)
    linarith

/-- **Lemma 3.1, left, for large `M`.** -/
theorem left_approx (hd : d = 1 ∨ d = 2) (hM : 1000 ≤ M) :
    IntervalIntegrable (errF (coefD d M) (coefA d)) volume 0 (lenL d M / 2) ∧
    ∫ x in 0..lenL d M / 2, errF (coefD d M) (coefA d) x ≤
      2000 * (Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1)) := by
  have hM' : (1000 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨p, hp⟩ : ∃ p, p = (M : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √p := ⟨_, rfl⟩
  have hpq : q ^ 2 = p := by rw [hq]; exact Real.sq_sqrt (by linarith)
  have q0 : 31 ≤ q := by rw [hq]; exact Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨n, hn'⟩ : ∃ n, n = ⌈8 * q⌉₊ := ⟨_, rfl⟩
  have n1 : 8 * q ≤ n := by rw [hn']; exact Nat.le_ceil _
  have n2 : (n : ℝ) < 8 * q + 1 := by rw [hn']; exact Nat.ceil_lt_add_one (by linarith)
  have hn2 : 2 * n ≤ M := by
    have : (2 : ℝ) * n ≤ M := by nlinarith
    exact_mod_cast this
  obtain ⟨l1, l2⟩ := lenL_bounds hd (show 1 ≤ M by omega)
  have lp : Real.log p = 2 * Real.log q := by rw [← hpq, Real.log_pow]; norm_num
  rw [← hp] at l1 l2
  have hlog3 : 3 ≤ Real.log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le this.le 3).trans (by norm_num; linarith)
  have hTn : lenL d M / 2 ≤ uF d M n := by
    have a1 := (vL_sub_uF d M n).2
    have a2 := (le_vL d n).1
    have a3 := log_le_hn n
    have a4 : Real.log (8 * q) ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at a4
    have a5 : (n : ℝ) / (M + 1) ≤ 1 / 2 := by
      rw [← hp, div_le_iff₀ (by linarith)]; nlinarith
    have := Real.log_two_gt_d9
    push_cast at a4
    linarith
  obtain ⟨i, h⟩ := left_integral hn2 (show 1 ≤ M by omega) (show 0 ≤ lenL d M / 2 by linarith) hTn
  refine ⟨i, h.trans ?_⟩
  rw [← hp, ← hq]
  have b1 : (n : ℝ) ≤ 9 * q := by linarith
  have b2 : (n : ℝ) / p ≤ 9 / q := by
    rw [div_le_div_iff₀ (by linarith) (by linarith), ← hpq]; nlinarith
  have b3 : 2 * (n : ℝ) / M ≤ 36 / q := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : p ≤ 2 * M := by linarith
    nlinarith
  have b4 : lenL d M / 2 ≤ Real.log p := by linarith
  have b5 : lenL d M / 2 * (2 * n / M) ≤ Real.log p * (36 / q) :=
    mul_le_mul b4 b3 (by positivity) (by linarith)
  have b6 : 9 / q ≤ Real.log p * (3 / q) := by
    have : 0 < 3 / q := by positivity
    calc 9 / q = 3 * (3 / q) := by ring
      _ ≤ _ := by gcongr
  have b7 : 0 ≤ Real.log p / q := div_nonneg (by linarith) (by linarith)
  have e1 : Real.log p * (36 / q) = 36 * (Real.log p / q) := by ring
  have e2 : Real.log p * (3 / q) = 3 * (Real.log p / q) := by ring
  rw [e1] at b5; rw [e2] at b6
  linarith

end SharpHalfGap
