/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 4.2: the infinite recurrence at the left
end, its amplitude and phase `Z_n + i Y_n = c exp(i ω H_n) + O(1/n)`, and its distance from the
recurrence with finite `M`.
-/
import SharpHalfGap.PhaseCoef
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Exponential

namespace SharpHalfGap

open Finset Filter Topology

/-- The solution of the infinite recurrence, `Z + i Y`. -/
noncomputable def vI (d : ℕ) (w : ℝ) (n : ℕ) : ℂ := cv (sZ rI (mI d) w n) (sY rI (mI d) w n)

/-- The solution of the finite recurrence from the left. -/
noncomputable def vF (d M : ℕ) (w : ℝ) (n : ℕ) : ℂ :=
  cv (sZ (phRho d M) (phMu d M) w n) (sY (phRho d M) (phMu d M) w n)

/-- `exp(i ω H_n)`. -/
noncomputable def eH (w : ℝ) (n : ℕ) : ℂ := Complex.exp ((w * hn n : ℝ) * Complex.I)

lemma cv_sub (a b c d : ℝ) : cv a b - cv c d = cv (a - c) (b - d) := by
  apply Complex.ext <;> simp [cv]

lemma norm_eH (w : ℝ) (n : ℕ) : ‖eH w n‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma eH_ne (w : ℝ) (n : ℕ) : eH w n ≠ 0 := Complex.exp_ne_zero _

lemma eH_succ (w : ℝ) (n : ℕ) :
    eH w (n + 1) = eH w n * Complex.exp ((w * (1 / ((n : ℝ) + 1)) : ℝ) * Complex.I) := by
  rw [eH, eH, ← Complex.exp_add, hn_succ]; congr 1; push_cast; ring

/-- `|exp(i x) - 1 - i x| ≤ 2 x²` for every real `x`. -/
lemma exp_I_sub_le (x : ℝ) : ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I‖ ≤ 2 * x ^ 2 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  rcases le_total |x| 1 with h | h
  · have := Complex.norm_exp_sub_one_sub_id_le (x := x * Complex.I) (by rwa [hn])
    rw [hn, sq_abs] at this
    nlinarith [sq_nonneg x]
  · have h1 : ‖Complex.exp (x * Complex.I) - 1‖ ≤ |x| := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
      rwa [mul_comm Complex.I, Real.norm_eq_abs] at this
    have h2 := norm_sub_le (Complex.exp (x * Complex.I) - 1) (x * Complex.I)
    rw [hn] at h2
    have h3 : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    linarith

/-- Increments `O(1/n²)` give a limit with error `O(1/n)`. -/
lemma exists_limit {x : ℕ → ℂ} {K : ℝ} (h : ∀ n, ‖x (n + 1) - x n‖ ≤ K / ((n : ℝ) + 1) ^ 2) :
    ∃ c, Tendsto x atTop (𝓝 c) ∧ ∀ n, ‖x n - c‖ ≤ 2 * K / ((n : ℝ) + 1) := by
  have hK : 0 ≤ K := by have := (norm_nonneg _).trans (h 0); norm_num at this; exact this
  have key : ∀ n m, n ≤ m → ‖x m - x n‖ ≤ 2 * K / ((n : ℝ) + 1) - 2 * K / ((m : ℝ) + 1) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h1 : K / ((m : ℝ) + 1) ^ 2 ≤ 2 * K / ((m : ℝ) + 1) - 2 * K / ((m + 1 : ℕ) + 1) := by
        have e : 2 * K / ((m : ℝ) + 1) - 2 * K / ((m + 1 : ℕ) + 1) - K / ((m : ℝ) + 1) ^ 2 =
            K * m / (((m : ℝ) + 1) ^ 2 * (m + 2)) := by push_cast; field_simp; ring
        have : 0 ≤ K * m / (((m : ℝ) + 1) ^ 2 * (m + 2)) := by positivity
        linarith
      have h2 := norm_add_le (x (m + 1) - x m) (x m - x n)
      rw [sub_add_sub_cancel] at h2
      linarith [h m]
  have key' : ∀ n m, n ≤ m → ‖x m - x n‖ ≤ 2 * K / ((n : ℝ) + 1) := fun n m hnm => by
    have := key n m hnm
    have h0 : 0 ≤ 2 * K / ((m : ℝ) + 1) := by positivity
    linarith
  have hlim : Tendsto (fun n : ℕ => 2 * K / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * K)
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have hc : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0' (fun n : ℕ => 2 * K / ((n : ℝ) + 1)) (fun n m hnm => ?_) hlim
    rw [dist_comm, dist_eq_norm]; exact key' n m hnm
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c, hc, fun n => ?_⟩
  rw [norm_sub_rev]
  exact le_of_tendsto (hc.sub_const (x n)).norm (eventually_atTop.2 ⟨n, fun m hm => key' n m hm⟩)

/-- The infinite solutions are bounded above and below. -/
theorem vI_bounds {W : ℝ} (hW : 0 ≤ W) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (d : ℕ) (w : ℝ), 0 ≤ w → w ≤ W →
    ∀ n, ‖vI d w n‖ ≤ B ∧ 1 ≤ B * ‖vI d w n‖ := by
  have hc := cW_nonneg hW
  refine ⟨Real.exp (cW W * 63) * (1 + W) ^ 2, ?_, fun d w hw hwW n => ?_⟩
  · have := Real.one_le_exp (mul_nonneg hc (by norm_num : (0 : ℝ) ≤ 63))
    nlinarith [sq_nonneg W]
  have hD := dI_succ d
  have hμ := mI_unit d
  have hY : ∀ i, 0 ≤ i → i < n → sY rI (mI d) w (i + 1) = sY rI (mI d) w i +
      w * rI i * sZ rI (mI d) w i + 0 := fun i _ _ => by rw [sY_succ, add_zero]
  have hZ : ∀ i, 0 ≤ i → i < n → sZ rI (mI d) w (i + 1) = sZ rI (mI d) w i -
      w * mI d i * sY rI (mI d) w (i + 1) + 0 := fun i _ _ => by rw [sZ_succ, add_zero]
  have h1 := stab_fwd (e := fun _ => 0) (f := fun _ => 0) hw hwW (Nat.zero_le n) hD hμ hY hZ
  have h2 := stab_bwd (e := fun _ => 0) (f := fun _ => 0) hw hwW (Nat.zero_le n) hD hμ hY hZ
  simp only [abs_zero, add_zero, mul_zero, sum_const_zero] at h1 h2
  have hg : Real.exp (cW W * ∑ i ∈ Ico 0 n, gg' (mI d i) (dI d (i + 1))) ≤ Real.exp (cW W * 63) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_gg_limit d 0 n) hc)
  have hs : ∀ m, ‖cv (sZ rI (mI d) w m) (sY rI (mI d) w m - w * dI d m * sZ rI (mI d) w m)‖ ≤
      (1 + W) * ‖vI d w m‖ ∧ ‖vI d w m‖ ≤
      (1 + W) * ‖cv (sZ rI (mI d) w m) (sY rI (mI d) w m - w * dI d m * sZ rI (mI d) w m)‖ :=
    fun m => by
      have h := cv_shear_le (Z := sZ rI (mI d) w m) (Y := sY rI (mI d) w m) (D := dI d m) hw
      have h3 : w * |dI d m| ≤ W := (mul_le_of_le_one_right hw
        ((abs_dI_le d m).trans (one_div_succ_le m))).trans hwW
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
        h.2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
  have h0 : ‖vI d w 0‖ = 1 := by
    have : vI d w 0 = 1 := by apply Complex.ext <;> simp [vI, cv]
    rw [this, norm_one]
  have hs0 := hs 0
  have hsn := hs n
  rw [h0] at hs0
  set a := ‖cv (sZ rI (mI d) w 0) (sY rI (mI d) w 0 - w * dI d 0 * sZ rI (mI d) w 0)‖
  set b := ‖cv (sZ rI (mI d) w n) (sY rI (mI d) w n - w * dI d n * sZ rI (mI d) w n)‖
  set A := Real.exp (cW W * 63)
  have hA : 0 < A := Real.exp_pos _
  have g1 : b ≤ A * a := h1.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have g2 : a ≤ A * b := h2.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hW1 : 0 ≤ 1 + W := by linarith
  constructor
  · calc ‖vI d w n‖ ≤ (1 + W) * b := hsn.2
      _ ≤ (1 + W) * (A * ((1 + W) * 1)) := by gcongr; exact g1.trans (by gcongr; exact hs0.1)
      _ = _ := by ring
  · calc (1 : ℝ) ≤ (1 + W) * a := hs0.2
      _ ≤ (1 + W) * (A * ((1 + W) * ‖vI d w n‖)) := by gcongr; exact g2.trans (by gcongr; exact hsn.1)
      _ = _ := by ring

/-- **The amplitude and phase of the infinite solution.** -/
theorem vI_asymp {W : ℝ} (hW : 0 ≤ W) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : ℕ) (w : ℝ), 0 ≤ w → w ≤ W →
    ∃ c : ℂ, ‖c‖ ≤ K ∧ 1 ≤ K * ‖c‖ ∧ ∀ n, ‖vI d w n - c * eH w n‖ ≤ K / ((n : ℝ) + 1) := by
  obtain ⟨B, hB, h⟩ := vI_bounds hW
  have hB1 : 0 ≤ 2 * ((W + 3 * W ^ 2) * B) := by
    have : 0 ≤ B := by linarith
    positivity
  refine ⟨B + 2 * ((W + 3 * W ^ 2) * B), by linarith, fun d w hw hwW => ?_⟩
  have hB0 : 0 ≤ B := by linarith
  have step : ∀ n, ‖vI d w (n + 1) / eH w (n + 1) - vI d w n / eH w n‖ ≤
      (W + 3 * W ^ 2) * B / ((n : ℝ) + 1) ^ 2 := fun n => by
    obtain ⟨a, ha⟩ : ∃ a, a = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have ha0 : 0 < a := by rw [ha]; positivity
    have ha1 : a ≤ 1 := by rw [ha]; exact one_div_succ_le n
    set Z := sZ rI (mI d) w n with hZ
    set Y := sY rI (mI d) w n with hY
    obtain ⟨m0, m1⟩ := mI_le d n
    have m2 : a - mI d n ≤ a ^ 2 := by
      rw [ha]; unfold mI
      split_ifs
      · rw [sub_self]; positivity
      · rw [div_pow, one_pow, div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := n.cast_nonneg (α := ℝ)
        have q : (1 * (2 * (((n : ℝ) + 1) * (n + 2))) - (n + 1) * (2 * n + 3)) = n + 1 := by ring
        rw [q]
        have : ((n : ℝ) + 1) * (n + 1) ^ 2 ≤ 1 * ((n + 1) * (2 * ((n + 1) * (n + 2)))) := by
          have : 0 ≤ ((n : ℝ) + 1) ^ 2 * (n + 3) := by positivity
          nlinarith
        exact this
    rw [← ha] at m1
    have e1 : vI d w (n + 1) = vI d w n + (w * a : ℝ) * Complex.I * vI d w n +
        cv (w * (a - mI d n) * Y - w ^ 2 * mI d n * a * Z) 0 := by
      have hr : rI n = a := by rw [ha]; rfl
      unfold vI
      rw [sZ_succ, sY_succ, ← hZ, ← hY, hr]
      apply Complex.ext <;> simp [cv] <;> ring
    have e2 : vI d w (n + 1) / eH w (n + 1) - vI d w n / eH w n =
        (vI d w (n + 1) - vI d w n * Complex.exp ((w * a : ℝ) * Complex.I)) / eH w (n + 1) := by
      rw [eH_succ, ← ha]
      field_simp [eH_ne w n, Complex.exp_ne_zero]
    have e3 : vI d w (n + 1) - vI d w n * Complex.exp ((w * a : ℝ) * Complex.I) =
        cv (w * (a - mI d n) * Y - w ^ 2 * mI d n * a * Z) 0 -
        vI d w n * (Complex.exp ((w * a : ℝ) * Complex.I) - 1 - (w * a : ℝ) * Complex.I) := by
      rw [e1]; ring
    obtain ⟨z1, y1⟩ := abs_le_cv Z Y
    have hv : ‖vI d w n‖ ≤ B := (h d w hw hwW n).1
    have z1 : |Z| ≤ B := z1.trans hv
    have y1 : |Y| ≤ B := y1.trans hv
    have b1 : ‖cv (w * (a - mI d n) * Y - w ^ 2 * mI d n * a * Z) 0‖ ≤ W * a ^ 2 * B + W ^ 2 * a * a * B := by
      refine (cv_le _ _).trans ?_
      rw [abs_zero, add_zero]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg (by linarith : 0 ≤ a - mI d n)]
        have : 0 ≤ a - mI d n := by linarith
        gcongr
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 * mI d n * a)]
        gcongr
    have b2 := exp_I_sub_le (w * a)
    have b3 : (w * a) ^ 2 ≤ W ^ 2 * a ^ 2 := by rw [mul_pow]; gcongr
    rw [e2, norm_div, norm_eH, div_one, e3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have b4 : ‖vI d w n‖ * ‖Complex.exp ((w * a : ℝ) * Complex.I) - 1 - (w * a : ℝ) * Complex.I‖ ≤
        B * (2 * (W ^ 2 * a ^ 2)) := mul_le_mul hv (b2.trans (by linarith)) (norm_nonneg _) hB0
    have e4 : (W + 3 * W ^ 2) * B / ((n : ℝ) + 1) ^ 2 = (W + 3 * W ^ 2) * B * a ^ 2 := by
      rw [ha]; field_simp
    rw [e4]; linarith
  obtain ⟨c, hc, hb⟩ := exists_limit (x := fun n => vI d w n / eH w n) step
  have hk : 0 ≤ 2 * ((W + 3 * W ^ 2) * B) := by positivity
  have hnorm : ∀ n, ‖vI d w n / eH w n‖ = ‖vI d w n‖ := fun n => by rw [norm_div, norm_eH, div_one]
  refine ⟨c, ?_, ?_, fun n => ?_⟩
  · have := le_of_tendsto hc.norm (Eventually.of_forall fun n => (hnorm n).trans_le (h d w hw hwW n).1)
    linarith
  · have h1 : 1 ≤ B * ‖c‖ := ge_of_tendsto (hc.norm.const_mul B)
      (Eventually.of_forall fun n => by rw [hnorm]; exact (h d w hw hwW n).2)
    nlinarith [mul_nonneg hk (norm_nonneg c)]
  · have e : vI d w n - c * eH w n = (vI d w n / eH w n - c) * eH w n := by
      field_simp [eH_ne w n]
    rw [e, norm_mul, norm_eH, mul_one]
    refine (hb n).trans ?_
    gcongr
    linarith

lemma abs_dF_half {d M n : ℕ} (h : 2 * n ≤ M) : |dF d M n| ≤ 3 := by
  rcases n with _ | i
  · unfold dF dh; split_ifs <;> norm_num [abs_of_nonneg]
  · refine (abs_dF_le (by omega)).trans ?_
    have h1 := aA_le (show i < M by omega)
    have h2 := sub_pos' (show i < M by omega)
    have h' : 2 * ((i : ℝ) + 1) ≤ M := by exact_mod_cast h
    have h3 : ((i : ℝ) + 1) / (M - i) ≤ 1 := by rw [div_le_one h2]; linarith
    linarith [one_div_succ_le i]

/-- **The finite recurrence is close to the infinite one at the left.** -/
theorem left_close {W : ℝ} (hW : 0 ≤ W) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (d M n : ℕ) (w : ℝ), 0 ≤ w → w ≤ W →
    2 * n ≤ M → ‖vF d M w n - vI d w n‖ ≤ K * n / (M + 1) := by
  obtain ⟨B, hB, h⟩ := vI_bounds hW
  have hc := cW_nonneg hW
  refine ⟨(1 + W * 3) * (Real.exp (cW W * 63) * (cW W * (4 * (3 * W * B)))), by positivity,
    fun d M n w hw hwW hn => ?_⟩
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  set zI := sZ rI (mI d) w with hzI
  set yI := sY rI (mI d) w with hyI
  set zF := sZ (phRho d M) (phMu d M) w with hzF
  set yF := sY (phRho d M) (phMu d M) w with hyF
  have hb : ∀ m, |zI m| ≤ B ∧ |yI m| ≤ B := fun m =>
    ⟨(abs_le_cv _ _).1.trans (h d w hw hwW m).1, (abs_le_cv _ _).2.trans (h d w hw hwW m).1⟩
  have h1 := stab_fwd (Z := fun i => zF i - zI i) (Y := fun i => yF i - yI i)
    (e := fun i => w * (phRho d M i - rI i) * zI i) (f := fun i => w * (mI d i - phMu d M i) * yI (i + 1))
    hw hwW (Nat.zero_le n) (dF_succ d M) (phMu_unit d M)
    (fun i _ _ => by rw [hyF, hyI, sY_succ, sY_succ]; ring)
    (fun i _ _ => by
      have e1 : zF (i + 1) = zF i - w * phMu d M i * yF (i + 1) := sZ_succ i
      have e2 : zI (i + 1) = zI i - w * mI d i * yI (i + 1) := sZ_succ i
      rw [e1, e2]; ring)
  have h0 : ‖cv (zF 0 - zI 0) (yF 0 - yI 0 - w * dF d M 0 * (zF 0 - zI 0))‖ = 0 := by
    have : cv (zF 0 - zI 0) (yF 0 - yI 0 - w * dF d M 0 * (zF 0 - zI 0)) = 0 := by
      apply Complex.ext <;> simp [cv, hzF, hzI, hyF, hyI]
    rw [this, norm_zero]
  have hs : ∑ i ∈ Ico 0 n, cW W * ((1 + |dF d M (i + 1)|) * (|w * (phRho d M i - rI i) * zI i| +
      |w * (mI d i - phMu d M i) * yI (i + 1)|)) ≤ n * (cW W * (4 * (3 * W * B)) / (M + 1)) := by
    refine (sum_le_card_nsmul _ _ (cW W * (4 * (3 * W * B)) / (M + 1)) fun i hi => ?_).trans
      (by rw [Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul])
    have hin := (mem_Ico.1 hi).2
    have hiM : i < M := by omega
    have hD := abs_dF_half (d := d) (show 2 * (i + 1) ≤ M by omega)
    obtain ⟨a1, a2⟩ := rho_sub (d := d) hiM
    obtain ⟨b1, b2⟩ := mu_sub d M i
    have h2 := sub_pos' hiM
    have h' : 2 * ((i : ℝ) + 1) ≤ M := by exact_mod_cast (show 2 * (i + 1) ≤ M by omega)
    have a3 : phRho d M i - rI i ≤ 2 / (M + 1) := a2.trans (by
      rw [div_le_div_iff₀ h2 hM]; linarith)
    have t1 : |w * (phRho d M i - rI i) * zI i| ≤ W * (2 / (M + 1)) * B := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have := (hb i).1
      gcongr
    have t2 : |w * (mI d i - phMu d M i) * yI (i + 1)| ≤ W * (1 / (M + 1)) * B := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have := (hb (i + 1)).2
      gcongr
    calc _ ≤ cW W * ((1 + 3) * (W * (2 / (M + 1)) * B + W * (1 / (M + 1)) * B)) := by gcongr
      _ = _ := by ring
  have hg : Real.exp (cW W * ∑ i ∈ Ico 0 n, gg' (phMu d M i) (dF d M (i + 1))) ≤
      Real.exp (cW W * 63) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_gg_finite d M (by omega)) hc)
  rw [h0, zero_add] at h1
  have h3 := (cv_shear_le (Z := zF n - zI n) (Y := yF n - yI n) (D := dF d M n) hw).2
  have h4 : w * |dF d M n| ≤ W * 3 := by have := abs_dF_half (d := d) hn; gcongr
  have e : vF d M w n - vI d w n = cv (zF n - zI n) (yF n - yI n) := cv_sub _ _ _ _
  rw [e]
  calc _ ≤ _ := h3
    _ ≤ (1 + W * 3) * (Real.exp (cW W * 63) * (n * (cW W * (4 * (3 * W * B)) / (M + 1)))) := by
        gcongr
        exact h1.trans (mul_le_mul hg hs (sum_nonneg fun i _ => by positivity) (Real.exp_pos _).le)
    _ = _ := by ring

end SharpHalfGap
