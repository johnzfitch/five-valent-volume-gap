/-
"The Sharp Five-Valent Gap at Common Spin One Half", Lemma 3.1: the integral at the right end, and the
statement for all `M`.
-/
import SharpHalfGap.LemmaStar

namespace SharpHalfGap

open Finset MeasureTheory

variable {d M : ℕ}

/-- The right coefficient of the finite problem, `D(L - y)`. -/
noncomputable def coefR (d M : ℕ) (y : ℝ) : ℝ := coefD d M (lenL d M - y)

lemma coefR_measurable (d M : ℕ) : Measurable (coefR d M) :=
  (coefD_measurable d M).comp (measurable_const.sub measurable_id)

/-- The last cell. -/
lemma right_last (hd : d = 1 ∨ d = 2) (hM : 1 ≤ M) {ε A : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεM : ε ≤ phMu d M (M - 1)) (hA : |dF d M M| + 1 ≤ A) :
    IntervalIntegrable (errF (coefR d M) (coefB d)) volume 0 ε ∧
    ∫ y in 0..ε, errF (coefR d M) (coefB d) y ≤ ε * (A + A ^ 2) + 40 * √ε := by
  have hd1 : 1 ≤ d := by omega
  have hA0 : 0 ≤ A := by linarith [abs_nonneg (dF d M M)]
  have ir : IntervalIntegrable (fun y : ℝ => y ^ (-(1 / 2) : ℝ)) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have iR : IntervalIntegrable (fun y : ℝ => (A + A ^ 2) + 20 * y ^ (-(1 / 2) : ℝ)) volume 0 ε :=
    intervalIntegrable_const.add (ir.const_mul 20)
  have hb : ∀ y ∈ Set.Ioo 0 ε, errF (coefR d M) (coefB d) y ≤ (A + A ^ 2) + 20 * y ^ (-(1 / 2) : ℝ) := by
    intro y hy
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hεM
    have s := uF_succ d (m + 1) m
    have hx : lenL d (m + 1) - y ∈ Set.Ioo (uF d (m + 1) m) (uF d (m + 1) (m + 1)) := by
      unfold lenL; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hD : |coefR d (m + 1) y| ≤ A := by
      unfold coefR
      rw [coefD_cell' (Nat.lt_succ_self m) hx, show uF d (m + 1) (m + 1) - (lenL d (m + 1) - y) = y by
        unfold lenL; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos hy.1]; linarith [hy.2]
    have h0 := (coefB_le_log hd1 hy.1).1
    have h1 := coefB_root hd1 hy.1
    obtain ⟨z, hz⟩ : ∃ z, z = y ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
    have hz2 : y ^ (-(1 / 2) : ℝ) = z ^ 2 := by
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hy.1.le]; norm_num
    have hz1 : 1 ≤ z := by
      rw [hz]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 (by linarith [hy.2]) (by norm_num)
    have e1 : Real.exp (-y / 8) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hy.1])
    have h2 : coefB d y ≤ 4 * z := by
      rw [← hz] at h1
      have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ z by linarith)
      linarith
    rw [hz2]
    unfold errF
    generalize coefR d (m + 1) y = D at *
    generalize coefB d y = b at *
    have a1 := abs_sub D b
    have a2 := abs_sub (D ^ 2) (b ^ 2)
    rw [abs_of_nonneg h0] at a1
    rw [abs_of_nonneg (sq_nonneg D), abs_of_nonneg (sq_nonneg b)] at a2
    have a3 : D ^ 2 ≤ A ^ 2 := by rw [← sq_abs D]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
    have a4 := pow_le_pow_left₀ h0 h2 2
    nlinarith
  have hae : ∀ᵐ y : ℝ, y ∈ Set.Ioc 0 ε → errF (coefR d M) (coefB d) y ≤ (A + A ^ 2) + 20 * y ^ (-(1 / 2) : ℝ) := by
    filter_upwards [ae_off (fun _ => ε)] with y h0 hy
    exact hb y ⟨hy.1, lt_of_le_of_ne hy.2 (h0 0)⟩
  have iL : IntervalIntegrable (errF (coefR d M) (coefB d)) volume 0 ε := by
    refine iR.mono_fun' (errF_measurable (coefR_measurable d M) (coefB_measurable d)).aestronglyMeasurable ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hε.le]
    filter_upwards [hae] with x hx hxT
    rw [Real.norm_eq_abs, abs_of_nonneg (errF_nonneg _ _ _)]; exact hx hxT
  refine ⟨iL, (intervalIntegral.integral_mono_on_of_le_Ioo hε.le iL iR hb).trans (le_of_eq ?_)⟩
  rw [intervalIntegral.integral_add intervalIntegrable_const (ir.const_mul 20), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow, smul_eq_mul]
  norm_num; ring

/-- The majorant on the cells between the middle and the last one. -/
noncomputable def midG (d M N : ℕ) : ℝ → ℝ := cellFn (uF d M) M fun i _ =>
  if N ≤ i ∧ i + 1 < M then 600 * Real.log ((M : ℝ) + 1) * (1 / ((i : ℝ) + 1) + 1 / ((M : ℝ) - i)) else 0

lemma midG_nonneg (d M N : ℕ) (x : ℝ) : 0 ≤ midG d M N x := by
  unfold midG cellFn
  refine sum_nonneg fun i hi => Set.indicator_nonneg (fun _ _ => ?_) x
  have h0 := sub_pos' (mem_range.1 hi)
  have : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg (by linarith [M.cast_nonneg (α := ℝ)])
  dsimp only
  split_ifs <;> positivity

lemma midG_integral (hM : 1 ≤ M) {N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    IntervalIntegrable (midG d M N) volume (uF d M 0) (uF d M M) ∧ ∫ x in (uF d M 0)..(uF d M M), midG d M N x ≤
      600 * Real.log ((M : ℝ) + 1) * (1 / N + 2 * hn M / (M + 1)) := by
  have hl : 0 ≤ 600 * Real.log ((M : ℝ) + 1) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [M.cast_nonneg (α := ℝ)]))
  obtain ⟨h1, h2⟩ := cells_integral (uF_mono d M) (g := midG d M N) (m := 0) (n := M) (Nat.zero_le _)
    (G := fun i _ => if N ≤ i ∧ i + 1 < M then
      600 * Real.log ((M : ℝ) + 1) * (1 / ((i : ℝ) + 1) + 1 / ((M : ℝ) - i)) else 0)
    (fun i _ _ => continuous_const) fun i _ hi x hx => cellFn_eq (uF_mono d M) hi hx
  refine ⟨h1, ?_⟩
  rw [h2, Nat.Ico_zero_eq_range]
  have hb : ∀ i ∈ range M, ∫ _ in (uF d M i)..(uF d M (i + 1)), (if N ≤ i ∧ i + 1 < M then
      600 * Real.log ((M : ℝ) + 1) * (1 / ((i : ℝ) + 1) + 1 / ((M : ℝ) - i)) else 0) ≤
      600 * Real.log ((M : ℝ) + 1) * ((if N ≤ i then 1 / ((i : ℝ) + 1) ^ 2 else 0) +
        (1 / ((i : ℝ) + 1) + 1 / ((M : ℝ) - i)) / (M + 1)) := fun i hi => by
    have h0 := sub_pos' (mem_range.1 hi)
    have i0 := i.cast_nonneg (α := ℝ)
    rw [intervalIntegral.integral_const, uF_succ, add_sub_cancel_left, smul_eq_mul]
    have m1 := phMu_le d M i
    split_ifs with c1 c2 c2
    · calc _ ≤ 1 / ((i : ℝ) + 1) * (600 * Real.log ((M : ℝ) + 1) * (1 / ((i : ℝ) + 1) + 1 / ((M : ℝ) - i))) := by
            gcongr
        _ = _ := by field_simp; ring
    · exact absurd c1.1 c2
    · rw [mul_zero]; positivity
    · rw [mul_zero]; positivity
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_div, sum_add_distrib, sum_reflect_hn]
  refine mul_le_mul_of_nonneg_left ?_ hl
  have e1 : ∑ i ∈ range M, (if N ≤ i then 1 / ((i : ℝ) + 1) ^ 2 else 0) =
      ∑ i ∈ Ico N M, 1 / ((i : ℝ) + 1) ^ 2 := by
    rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
    ext i; simp [and_comm]
  have e2 : ∑ i ∈ range M, 1 / ((i : ℝ) + 1) = hn M := rfl
  have e3 := sum_inv_sq_tail hN hNM
  have e4 : 0 ≤ 1 / (M : ℝ) := by positivity
  rw [e1, e2, ← two_mul]; linarith

/-- The sum of the two parts. -/
lemma right_numbers {p q l ε N H : ℝ} (q0 : 31 ≤ q) (hpq : q ^ 2 = p) (hlog3 : 3 ≤ l) (hlogq : l ≤ 2 * q)
    (_ε0 : 0 ≤ ε) (ε2 : ε ≤ 2 / p) (hN : q / 16 ≤ N) (hhn : H ≤ 1 + l) :
    ε * (5 * l + (5 * l) ^ 2) + 40 * √ε + 600 * l * (1 / N + 2 * H / p) ≤ 20000 * (l / q) := by
  have q1 : 0 < q := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = l / q := ⟨_, rfl⟩
  have eX : l = X * q := by rw [hX]; field_simp
  have X2 : X ≤ 2 := by rw [hX, div_le_iff₀ q1]; exact hlogq
  have X0 : 0 < X := by rw [hX]; exact div_pos (by linarith) q1
  have Xq : 1 / q ≤ X / 3 := by rw [hX, div_div, div_le_div_iff₀ q1 (by positivity)]; nlinarith
  rw [← hX]
  have hp0 : 0 < p := by rw [← hpq]; positivity
  have n1 : ε * (5 * l + (5 * l) ^ 2) ≤ 120 * X := by
    calc _ ≤ 2 / p * (5 * l + (5 * l) ^ 2) := by gcongr
      _ ≤ 2 / p * (30 * l ^ 2) := by gcongr; nlinarith
      _ = 60 * X ^ 2 := by rw [eX, ← hpq]; field_simp; ring
      _ ≤ _ := by nlinarith
  have n2 : √ε ≤ 2 * (X / 3) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left Xq (by norm_num))
    refine Real.sqrt_le_iff.2 ⟨by positivity, ε2.trans ?_⟩
    rw [show 2 / p = 2 / q ^ 2 by rw [hpq], show (2 * (1 / q)) ^ 2 = 4 / q ^ 2 by field_simp; norm_num]; gcongr; norm_num
  have n3 : 1 / N ≤ 16 / q := by
    rw [div_le_div_iff₀ (by linarith) q1]; linarith
  have n4 : 2 * H / p ≤ 8 / q := by
    rw [div_le_div_iff₀ (by linarith) q1, ← hpq]
    have : 2 * H ≤ 8 * q := by linarith
    nlinarith
  have n5 : 600 * l * (1 / N + 2 * H / p) ≤ 600 * l * (16 / q + 8 / q) := by gcongr
  have n6 : 600 * l * (16 / q + 8 / q) = 14400 * X := by rw [hX]; ring
  linarith

/-- **Lemma 3.1, right, for large `M`.** -/
theorem right_approx (hd : d = 1 ∨ d = 2) (hM : 1000 ≤ M) :
    IntervalIntegrable (errF (coefR d M) (coefB d)) volume 0 (lenL d M / 2) ∧
    ∫ y in 0..lenL d M / 2, errF (coefR d M) (coefB d) y ≤
      20000 * (Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1)) := by
  have hM' : (1000 : ℝ) ≤ M := by exact_mod_cast hM
  have hM1 : 1 ≤ M := by omega
  obtain ⟨p, hp⟩ : ∃ p, p = (M : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √p := ⟨_, rfl⟩
  have hpq : q ^ 2 = p := by rw [hq]; exact Real.sq_sqrt (by linarith)
  have q0 : 31 ≤ q := by rw [hq]; exact Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨l1, l2⟩ := lenL_bounds hd hM1
  have lp : Real.log p = 2 * Real.log q := by rw [← hpq, Real.log_pow]; norm_num
  have hlog3 : 3 ≤ Real.log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le this.le 3).trans (by norm_num; linarith)
  have hlogq : Real.log p ≤ 2 * q := by
    have := Real.log_le_sub_one_of_pos (show 0 < q by linarith); linarith
  -- the last cell
  obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = phMu d M (M - 1) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact phMu_pos _ _ _
  have ε1 : ε ≤ 1 / M := by
    rw [hε]; refine (phMu_le d M (M - 1)).trans (le_of_eq ?_)
    rw [hm]; simp
  have ε2 : ε ≤ 2 / p := ε1.trans (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith)
  have ε3 : 2 / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hhn : hn M ≤ 1 + Real.log p := (hn_le_log hM1).trans (by
    have := Real.log_le_log (show (0 : ℝ) < M by linarith) (show (M : ℝ) ≤ p by linarith)
    linarith)
  have hA : |dF d M M| + 1 ≤ 5 * Real.log p := by
    have := abs_dF_crude d M le_rfl
    linarith
  rw [← hp] at l1 l2
  obtain ⟨I1, J1⟩ := right_last hd hM1 ε0 (ε2.trans ε3) (le_of_eq hε) hA
  -- the middle cells
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈q / 8⌉₊ - 1 := ⟨_, rfl⟩
  have N1 : q / 8 ≤ (⌈q / 8⌉₊ : ℝ) := Nat.le_ceil _
  have N2 : (⌈q / 8⌉₊ : ℝ) < q / 8 + 1 := Nat.ceil_lt_add_one (by linarith)
  have N3 : 3 ≤ ⌈q / 8⌉₊ := by
    have : (2 : ℝ) < ⌈q / 8⌉₊ := by linarith
    exact_mod_cast this
  have N4 : (N : ℝ) = (⌈q / 8⌉₊ : ℝ) - 1 := by rw [hN, Nat.cast_sub (by omega)]; simp
  have hNM : N ≤ M := by
    have : (N : ℝ) ≤ M := by rw [N4]; nlinarith
    exact_mod_cast this
  obtain ⟨I2, J2⟩ := midG_integral (d := d) hM1 (N := N) (by omega) hNM
  rw [← hp] at J2
  have uM : uF d M M = lenL d M := rfl
  have us := uF_succ d M m
  rw [← hm, uM, show m = M - 1 by omega, ← hε] at us
  have u0 := uF_zero_nonneg d M
  have hmid : ∀ y ∈ Set.Icc ε (lenL d M / 2), (∀ i, lenL d M - y ≠ uF d M i) →
      errF (coefR d M) (coefB d) y ≤ midG d M N (lenL d M - y) := by
    rintro y ⟨y1, y2⟩ hoff
    rcases exists_cell (v := uF d M) (m := 0) (n := M - 1) (x := lenL d M - y) (Nat.zero_le _) (by linarith)
      (by linarith) with ⟨i, -, hi, hx⟩ | ⟨i, -, -, hx⟩
    swap
    · exact absurd hx (hoff i)
    have hNi : N ≤ i := by
      by_contra hc
      have h1 : (i : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : i + 1 ≤ N)
      have h2 := (vL_sub_uF d M (i + 1)).1
      have h3 := (le_vL d (i + 1)).2
      have h4 := hn_le_log (show 1 ≤ i + 1 by omega)
      have i0 := i.cast_nonneg (α := ℝ)
      have h5 : (1 : ℝ) / 2 / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 / 4 := by
        push_cast; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      push_cast at h4
      have h6 : Real.log ((i : ℝ) + 1) ≤ Real.log (q / 8) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_div (by linarith) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h6
      have := Real.log_two_gt_d9
      push_cast at h6
      linarith [hx.2]
    unfold midG
    rw [cellFn_eq (uF_mono d M) (by omega) hx, ite_eq_left ⟨hNi, by omega⟩]
    have := right_point hd (by omega) hx
    rw [sub_sub_cancel] at this
    exact this
  have hT : ε ≤ lenL d M / 2 := by linarith [ε2.trans ε3]
  have I3 : IntervalIntegrable (fun y => midG d M N (lenL d M - y)) volume ε (lenL d M / 2) := by
    have h : IntervalIntegrable (midG d M N) volume (lenL d M - ε) (lenL d M - lenL d M / 2) := by
      refine I2.mono_set ?_
      rw [Set.uIcc_of_ge (by linarith), Set.uIcc_of_le (uF_mono d M M.zero_le)]
      exact Set.Icc_subset_Icc (by linarith) (by rw [uM]; linarith)
    simpa using h.comp_sub_left (lenL d M)
  have hoffae : ∀ᵐ y : ℝ, ∀ i, lenL d M - y ≠ uF d M i := by
    filter_upwards [ae_off fun i => lenL d M - uF d M i] with y hy i hc
    exact hy i (by linarith)
  have I4 : IntervalIntegrable (errF (coefR d M) (coefB d)) volume ε (lenL d M / 2) := by
    refine I3.mono_fun' (errF_measurable (coefR_measurable d M) (coefB_measurable d)).aestronglyMeasurable ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT]
    filter_upwards [hoffae] with y hy hyT
    rw [Real.norm_eq_abs, abs_of_nonneg (errF_nonneg _ _ _)]; exact hmid y ⟨hyT.1.le, hyT.2⟩ hy
  have J4 : ∫ y in ε..lenL d M / 2, errF (coefR d M) (coefB d) y ≤
      600 * Real.log p * (1 / N + 2 * hn M / p) := by
    refine (intervalIntegral.integral_mono_ae_restrict hT I4 I3 ?_).trans (le_trans ?_ J2)
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hoffae] with y hy hyT
      exact hmid y hyT hy
    · rw [intervalIntegral.integral_comp_sub_left (fun x => midG d M N x)]
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by rw [uM]; linarith)
        (Filter.Eventually.of_forall (midG_nonneg d M N)) I2
  refine ⟨I1.trans I4, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals I1 I4, ← hp, ← hq]
  have q1 : 0 < q := by linarith
  have := right_numbers q0 hpq hlog3 hlogq ε0.le ε2 (N := N) (by linarith) hhn
  linarith

/-- From large `M` to all `M`. -/
lemma all_of_large {f g : ℕ → ℝ} {M₀ : ℕ} {K : ℝ} (hg : ∀ M, 1 ≤ M → 0 < g M)
    (h : ∀ M, M₀ ≤ M → f M ≤ K * g M) : ∃ K', ∀ M, 1 ≤ M → f M ≤ K' * g M := by
  refine ⟨|K| + ∑ M ∈ range M₀, |f M / g M|, fun M hM => ?_⟩
  have g0 := hg M hM
  have s0 : 0 ≤ ∑ M ∈ range M₀, |f M / g M| := sum_nonneg fun _ _ => abs_nonneg _
  rcases le_or_gt M₀ M with h1 | h1
  · refine (h M h1).trans (mul_le_mul_of_nonneg_right ?_ g0.le)
    linarith [le_abs_self K]
  · have := single_le_sum (f := fun M => |f M / g M|) (fun _ _ => abs_nonneg _) (mem_range.2 h1)
    rw [← div_le_iff₀ g0]
    linarith [le_abs_self (f M / g M), abs_nonneg K]

end SharpHalfGap
