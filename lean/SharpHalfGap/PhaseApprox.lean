/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 4.5: the product of the two solutions at the
site `⌊√M⌋` is `A exp(i (ω ℓ_d + Δ_d(ω/d)))` up to `O(log p/√p)`, with `A` bounded below.
-/
import SharpHalfGap.PhaseBack
import SharpHalfGap.PhaseLeftTwo
import SharpHalfGap.PhaseTail

namespace SharpHalfGap

open Finset

/-- `ℓ_d`. -/
noncomputable def ellD (d M : ℕ) : ℝ := Real.log M + Real.eulerMascheroniConstant - (2 - d) * Real.log 2

/-- `Δ_d`. -/
noncomputable def dltD (d : ℕ) (r : ℝ) : ℝ := (4 + d) * sS r - 2 * sS (2 * r)

/-- The error `log p/√p`. -/
noncomputable def epsM (M : ℕ) : ℝ := Real.log (M + 1) / √((M : ℝ) + 1)

/-- The right solution, `Y + i Z`. -/
noncomputable def vR (d M : ℕ) (w : ℝ) (n : ℕ) : ℂ :=
  cv (yR (phRho d M) (phMu d M) w M n) (zR (phRho d M) (phMu d M) w M n)

lemma norm_exp_sub_le (x y : ℝ) : ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x - y| := by
  have e : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  rwa [Real.norm_eq_abs] at this

/-- The sizes at `n = ⌊√M⌋`. -/
lemma sqrt_sizes {M : ℕ} (hM : 4 ≤ M) : 1 ≤ Nat.sqrt M ∧ 2 * Nat.sqrt M ≤ M ∧ 0 < epsM M ∧ epsM M ≤ 2 ∧
    1 ≤ Real.log (M + 1) ∧ 1 / (Nat.sqrt M : ℝ) ≤ 2 * epsM M ∧
    Real.log (M + 1) * ((Nat.sqrt M : ℝ) / (M + 1)) ≤ epsM M ∧
    hn M / (Nat.sqrt M : ℝ) + hn M ^ 2 / M ≤ 20 * epsM M := by
  have hM' : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hn1 : 2 ≤ Nat.sqrt M := Nat.le_sqrt.2 (by omega)
  have hle : Nat.sqrt M * Nat.sqrt M ≤ M := Nat.sqrt_le M
  have hlt : M < (Nat.sqrt M + 1) * (Nat.sqrt M + 1) := Nat.lt_succ_sqrt M
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.sqrt M := ⟨_, rfl⟩
  rw [← hn] at hn1 hle hlt ⊢
  have hn1' : (2 : ℝ) ≤ n := by exact_mod_cast hn1
  have hle' : (n : ℝ) * n ≤ M := by exact_mod_cast hle
  have hlt' : (M : ℝ) + 1 ≤ (n + 1) * (n + 1) := by exact_mod_cast hlt
  obtain ⟨P, hP⟩ : ∃ P, P = √((M : ℝ) + 1) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; exact Real.sqrt_pos.2 (by positivity)
  have hP2 : P ^ 2 = M + 1 := by rw [hP]; exact Real.sq_sqrt (by positivity)
  have hnP : (n : ℝ) ≤ P := by
    refine le_of_sq_le_sq ?_ hP0.le; rw [hP2]; nlinarith
  have hPn : P ≤ n + 1 := by
    refine le_of_sq_le_sq ?_ (by positivity); rw [hP2]; nlinarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log ((M : ℝ) + 1) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hLP : L ≤ 2 * P := by
    have h1 : L = 2 * Real.log P := by
      rw [hL, ← hP2, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos hP0
    linarith
  have hH : SharpHalfGap.hn M ≤ 2 * L := by
    have h1 := hn_le (show 1 ≤ M by omega)
    have h2 : Real.log M ≤ L := by rw [hL]; exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have hH0 : 0 < SharpHalfGap.hn M := by have := one_le_hn (show 1 ≤ M by omega); linarith
  have he : epsM M = L / P := by rw [epsM, hL, hP]
  have h1n : 1 / (n : ℝ) ≤ 2 / P := by
    rw [div_le_div_iff₀ (by positivity) hP0]; linarith
  rw [he, ← hL]
  refine ⟨by omega, by nlinarith, by positivity, ?_, hL1, ?_, ?_, ?_⟩
  · rwa [div_le_iff₀ hP0]
  · refine h1n.trans ?_
    rw [← mul_div_assoc]; gcongr; linarith
  · rw [← hP2, div_eq_mul_one_div L P]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith
  · have a1 : SharpHalfGap.hn M / (n : ℝ) ≤ 4 * (L / P) := by
      calc _ = SharpHalfGap.hn M * (1 / n) := by ring
        _ ≤ 2 * L * (2 / P) := by gcongr
        _ = _ := by ring
    have a2 : SharpHalfGap.hn M ^ 2 / M ≤ 16 * (L / P) := by
      have b1 : P ^ 2 ≤ 2 * M := by rw [hP2]; linarith
      have b2 : SharpHalfGap.hn M ^ 2 ≤ 2 * L * (2 * (2 * P)) := by
        rw [sq]; exact mul_le_mul hH (by linarith) hH0.le (by positivity)
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hP0]
      calc _ ≤ 2 * L * (2 * (2 * P)) * P := by gcongr
        _ = 8 * L * P ^ 2 := by ring
        _ ≤ 8 * L * (2 * M) := by gcongr
        _ = _ := by ring
    linarith

/-- The two rotations add up to `ω ℓ_d`. -/
lemma rotation_error {d M n : ℕ} (hd : d = 1 ∨ d = 2) {w W : ℝ} (hw : 0 ≤ w) (hwW : w ≤ W) (hn1 : 1 ≤ n)
    (hnM : 2 * n ≤ M) :
    |w * hn n - w / d * Real.log (tT d M n) - w * ellD d M| ≤ W * (1 / n + 2 * n / M) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have g1 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have g2 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  rw [Real.eulerMascheroniSeq', ite_eq_right (by omega), ← hn_eq] at g1
  rw [Real.eulerMascheroniSeq, ← hn_eq] at g2
  have g3 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have key : ∃ x : ℝ, (M : ℝ) ≤ x ∧ x ≤ M + 1 + n ∧ w * hn n - w / d * Real.log (tT d M n) - w * ellD d M =
      w * ((hn n - Real.log n - Real.eulerMascheroniConstant) + (Real.log x - Real.log M)) := by
    rcases hd with rfl | rfl
    · refine ⟨M + 1 + n, by linarith, le_rfl, ?_⟩
      rw [tT, ite_eq_left rfl, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) hn0.ne', ellD]
      push_cast; ring
    · refine ⟨M + 1, by linarith, by linarith, ?_⟩
      rw [tT, ite_eq_right (by norm_num), Real.log_div (by positivity) (by positivity), Real.log_pow,
        Real.log_pow, ellD]
      push_cast; ring
  obtain ⟨x, x1, x2, e⟩ := key
  have hx0 : 0 < x := by linarith
  have g4 : Real.log x - Real.log M ≤ 2 * n / M := by
    rw [← Real.log_div hx0.ne' hM.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hM.ne']; gcongr; linarith
  have g5 : 0 ≤ Real.log x - Real.log M := sub_nonneg.2 (Real.log_le_log hM x1)
  rw [e, abs_mul, abs_of_nonneg hw, abs_of_nonneg (by linarith)]
  exact mul_le_mul hwW (by linarith) (by linarith) (hw.trans hwW)

/-- `T (1 - log T)` at the site `n`. -/
lemma tT_log_le {d M n : ℕ} (hn1 : 1 ≤ n) (hnM : 2 * n ≤ M) (hL : 1 ≤ Real.log ((M : ℝ) + 1)) :
    tT d M n * (1 - Real.log (tT d M n)) ≤ 6 * (Real.log ((M : ℝ) + 1) * (n / (M + 1))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnM' : 2 * (n : ℝ) ≤ M := by exact_mod_cast hnM
  have hp : (0 : ℝ) < (M : ℝ) + 1 := by linarith
  obtain ⟨t0, t1, -⟩ := tT_mem (d := d) (M := M) hn0 (by linarith)
  have h1 : tT d M n ≤ 2 * (n / (M + 1)) := by
    unfold tT
    split_ifs
    · rw [← mul_div_assoc]; gcongr; linarith
    · rw [← div_pow]
      have : (n : ℝ) / (M + 1) ≤ 1 := by rw [div_le_one hp]; linarith
      have : 0 < (n : ℝ) / (M + 1) := by positivity
      nlinarith
  have h2 : 1 / ((M : ℝ) + 1) ^ 2 ≤ tT d M n := by
    unfold tT
    split_ifs
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · gcongr; nlinarith
  have h3 : -(2 * Real.log ((M : ℝ) + 1)) ≤ Real.log (tT d M n) := by
    have := Real.log_le_log (by positivity) h2
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; exact this
  have h4 : 1 - Real.log (tT d M n) ≤ 3 * Real.log ((M : ℝ) + 1) := by linarith
  have h5 := Real.log_nonpos t0.le t1
  calc _ ≤ 2 * ((n : ℝ) / (M + 1)) * (3 * Real.log ((M : ℝ) + 1)) :=
        mul_le_mul h1 h4 (by linarith) (by positivity)
    _ = _ := by ring

/-- **The approximation at the matching site.** -/
theorem main_approx {W : ℝ} (hW : 0 ≤ W) : ∃ K a₀ : ℝ, 0 ≤ K ∧ 0 < a₀ ∧ ∀ (d M : ℕ) (w : ℝ),
    d = 1 ∨ d = 2 → 4 ≤ M → 0 ≤ w → w ≤ W → ∃ A : ℝ, a₀ ≤ A ∧
      ‖vF d M w (Nat.sqrt M) * vR d M w (Nat.sqrt M) -
        A * Complex.exp ((w * ellD d M + dltD d (w / d) : ℝ) * Complex.I)‖ ≤ K * epsM M := by
  obtain ⟨K1, hK1, hl⟩ := left_close hW
  obtain ⟨K2, hK2, ha⟩ := vI_asymp hW
  obtain ⟨K3, hK3, hr⟩ := right_data hW
  obtain ⟨K4, hK4, hb⟩ := right_close hW hK3
  have hK20 : 0 < K2 := by linarith
  have hK30 : 0 < K3 := by linarith
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = K1 + 2 * K2 := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = 20 * K4 + 6 * K3 := ⟨_, rfl⟩
  have hE10 : 0 ≤ E1 := by rw [hE1]; positivity
  have hE20 : 0 ≤ E2 := by rw [hE2]; positivity
  refine ⟨E1 * (K3 + E2 * 2) + K2 * E2 + K2 * K3 * (W * 6), 1 / (K2 * K3), by positivity, by positivity,
    fun d M w hd hM hw hwW => ?_⟩
  obtain ⟨n1, n2, e0, e2, L1, s1, s2, s3⟩ := sqrt_sizes hM
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.sqrt M := ⟨_, rfl⟩
  rw [← hn] at n1 n2 s1 s2 s3 ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast n1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hd1 : (1 : ℝ) ≤ d := by rcases hd with rfl | rfl <;> norm_num
  have hr0 : 0 ≤ w / d := by positivity
  have hrW : w / d ≤ W := (div_le_self hw hd1).trans hwW
  obtain ⟨c, c1, c2, c3⟩ := ha d w hw hwW
  obtain ⟨C, hC, C1, C2, C3⟩ := hr (w / d) hr0 hrW
  have s2' : (n : ℝ) / (M + 1) ≤ epsM M := le_trans (by
    have : 0 ≤ (n : ℝ) / (M + 1) := by positivity
    nlinarith) s2
  -- the constants
  have hpol : ∃ A : ℝ, 0 < A ∧ c * C = A * Complex.exp ((dltD d (w / d) : ℝ) * Complex.I) := by
    obtain ⟨a', ha', hC'⟩ := hC.C_polar
    have hc : ∃ a : ℝ, 0 < a ∧ c = a * Complex.exp ((dR (w / d) + d * sS (w / d) : ℝ) * Complex.I) := by
      rcases hd with rfl | rfl
      · have e : w / ((1 : ℕ) : ℝ) = w := by simp
        rw [e] at hC C3 ⊢
        obtain ⟨a, h1, h2⟩ := left_const_one hC C3 c3
        exact ⟨a, h1, by rw [h2]; push_cast; ring_nf⟩
      · have e : 2 * (w / ((2 : ℕ) : ℝ)) = w := by push_cast; ring
        obtain ⟨a, h1, h2⟩ := left_const_two (r := w / ((2 : ℕ) : ℝ)) (c := c) hC (by rw [e]; exact c3)
        exact ⟨a, h1, by rw [h2]; push_cast; ring_nf⟩
    obtain ⟨a, h1, h2⟩ := hc
    refine ⟨a * a', by positivity, ?_⟩
    have e : Complex.exp ((dltD d (w / d) : ℝ) * Complex.I) =
        Complex.exp ((dR (w / d) + d * sS (w / d) : ℝ) * Complex.I) *
          Complex.exp ((dR (w / d) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; rw [dltD, dR]; push_cast; ring
    rw [e, h2]; nth_rw 1 [hC']; push_cast; ring
  obtain ⟨A, hA, hcC⟩ := hpol
  have hAn : A = ‖c‖ * ‖C‖ := by
    rw [← norm_mul, hcC, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hA]
  refine ⟨A, ?_, ?_⟩
  · rw [hAn, div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (K2 * ‖c‖) * (K3 * ‖C‖) := mul_le_mul c2 C2 zero_le_one (by positivity)
      _ = _ := by ring
  -- left
  have hv : ‖vF d M w n - c * eH w n‖ ≤ E1 * epsM M := by
    have h1 := hl d M n w hw hwW n2
    have h2 := c3 n
    have h3 : K1 * n / (M + 1) ≤ K1 * epsM M := by rw [mul_div_assoc]; gcongr
    have h4 : K2 / ((n : ℝ) + 1) ≤ K2 * (2 * epsM M) := by
      calc _ ≤ K2 / n := by gcongr; linarith
        _ = K2 * (1 / n) := by ring
        _ ≤ _ := by gcongr
    have := norm_add_le (vF d M w n - vI d w n) (vI d w n - c * eH w n)
    rw [sub_add_sub_cancel] at this
    rw [hE1]; linarith
  -- right
  obtain ⟨t0, t1, -⟩ := tT_mem (d := d) (M := M) hn0 (by
    have : 2 * (n : ℝ) ≤ M := by exact_mod_cast n2
    linarith)
  have hu : ‖vR d M w n - C * tp (w / d) (tT d M n)‖ ≤ E2 * epsM M := by
    have h1 := hb d M n w C hd hw hwW n1 n2 hC
    have h2 := hC.hC _ t0 t1
    have h3 : ‖vR d M w n - cv (ffS d M w n) (ggS d M w n)‖ ≤ K4 * (20 * epsM M) := by
      have e : ‖vR d M w n - cv (ffS d M w n) (ggS d M w n)‖ =
          ‖cv (zR (phRho d M) (phMu d M) w M n) (yR (phRho d M) (phMu d M) w M n) -
            cv (ggS d M w n) (ffS d M w n)‖ := by
        rw [vR, cv_sub, cv_sub, cv, cv, Complex.norm_def, Complex.norm_def, Complex.normSq_mk,
          Complex.normSq_mk, add_comm]
      rw [e]; exact h1.trans (by gcongr)
    have h4 : ‖cv (ffS d M w n) (ggS d M w n) - C * tp (w / d) (tT d M n)‖ ≤ K3 * (6 * epsM M) :=
      h2.trans (mul_le_mul_of_nonneg_left ((tT_log_le n1 n2 L1).trans (by gcongr)) hK30.le)
    have := norm_add_le (vR d M w n - cv (ffS d M w n) (ggS d M w n))
      (cv (ffS d M w n) (ggS d M w n) - C * tp (w / d) (tT d M n))
    rw [sub_add_sub_cancel] at this
    rw [hE2]; linarith
  -- the rotation
  have hrot : ‖eH w n * tp (w / d) (tT d M n) - Complex.exp ((w * ellD d M : ℝ) * Complex.I)‖ ≤
      W * (6 * epsM M) := by
    have e : eH w n * tp (w / d) (tT d M n) =
        Complex.exp ((w * SharpHalfGap.hn n - w / d * Real.log (tT d M n) : ℝ) * Complex.I) := by
      rw [eH, tp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e]
    refine (norm_exp_sub_le _ _).trans ((rotation_error hd hw hwW n1 n2).trans ?_)
    have h1 : 2 * (n : ℝ) / M ≤ 4 * (n / (M + 1)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hM0 (by positivity)]
      have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      nlinarith
    gcongr
    linarith
  -- the product
  have hun : ‖vR d M w n‖ ≤ K3 + E2 * 2 := by
    have h1 := norm_add_le (vR d M w n - C * tp (w / d) (tT d M n)) (C * tp (w / d) (tT d M n))
    rw [sub_add_cancel, norm_mul C, norm_tp, mul_one] at h1
    have h2 : E2 * epsM M ≤ E2 * 2 := by gcongr
    linarith
  have e : vF d M w n * vR d M w n - A * Complex.exp ((w * ellD d M + dltD d (w / d) : ℝ) * Complex.I) =
      (vF d M w n - c * eH w n) * vR d M w n +
      c * eH w n * (vR d M w n - C * tp (w / d) (tT d M n)) +
      c * C * (eH w n * tp (w / d) (tT d M n) - Complex.exp ((w * ellD d M : ℝ) * Complex.I)) := by
    have e1 : (A : ℂ) * Complex.exp ((w * ellD d M + dltD d (w / d) : ℝ) * Complex.I) =
        c * C * Complex.exp ((w * ellD d M : ℝ) * Complex.I) := by
      rw [hcC, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
    rw [e1]; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul (c * eH w n), norm_mul c, norm_eH, mul_one, norm_mul (c * C), norm_mul c C]
  have a1 : ‖vF d M w n - c * eH w n‖ * ‖vR d M w n‖ ≤ E1 * epsM M * (K3 + E2 * 2) := by gcongr
  have a2 : ‖c‖ * ‖vR d M w n - C * tp (w / d) (tT d M n)‖ ≤ K2 * (E2 * epsM M) := by gcongr
  have a3 : ‖c‖ * ‖C‖ * ‖eH w n * tp (w / d) (tT d M n) - Complex.exp ((w * ellD d M : ℝ) * Complex.I)‖ ≤
      K2 * K3 * (W * (6 * epsM M)) := by gcongr
  linarith

end SharpHalfGap
