/-
"The Three Pairings on One State" (`pairings.tex`), the wave: the sum of `N^{-1} e^{i ω log N}` along the rows of one diagonal, up to a cut, is an integral over `log N` up to
a bounded error (`row_cut`).
-/
import Mathlib

namespace ThreePairings.Wave

open MeasureTheory Finset

/-- The integral of `e^{i ω y}` from `0` to `log x`. -/
noncomputable def lint (ω x : ℝ) : ℂ := ∫ y in (0 : ℝ)..Real.log x, Complex.exp ((ω * y : ℝ) * Complex.I)

/-- The summand `N^{-1} e^{i ω log N}`. -/
noncomputable def term (ω x : ℝ) : ℂ := ((x⁻¹ : ℝ) : ℂ) * Complex.exp ((ω * Real.log x : ℝ) * Complex.I)

lemma cont_exp (ω : ℝ) : Continuous fun y : ℝ => Complex.exp ((ω * y : ℝ) * Complex.I) := by fun_prop

lemma lint_deriv (ω : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (lint ω) (term ω x) x := by
  have h := ((cont_exp ω).integral_hasStrictDerivAt 0 (Real.log x)).hasDerivAt.scomp x (Real.hasDerivAt_log hx.ne')
  have e : lint ω = fun x => ∫ y in (0 : ℝ)..Real.log x, Complex.exp ((ω * y : ℝ) * Complex.I) := rfl
  rw [e]
  simpa [Function.comp_def, term] using h

lemma term_deriv (ω : ℝ) {x : ℝ} (hx : 0 < x) : ∃ D : ℂ, HasDerivAt (term ω) D x ∧ ‖D‖ ≤ (1 + |ω|) / x ^ 2 := by
  have h1 : HasDerivAt (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) ((-(x ^ 2)⁻¹ : ℝ) : ℂ) x := (hasDerivAt_inv hx.ne').ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => Complex.exp ((ω * Real.log x : ℝ) * Complex.I)) (Complex.exp ((ω * Real.log x : ℝ) * Complex.I) * ((ω * x⁻¹ : ℝ) * Complex.I)) x :=
    ((((Real.hasDerivAt_log hx.ne').const_mul ω).ofReal_comp).mul_const Complex.I).cexp
  refine ⟨_, h1.mul h2, (norm_add_le _ _).trans ?_⟩
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hx), abs_of_pos (inv_pos.2 (pow_pos hx 2))]
  refine le_of_eq ?_
  field_simp

lemma norm_lint_sub {ω x y : ℝ} : ‖lint ω x - lint ω y‖ ≤ |Real.log x - Real.log y| := by
  unfold lint
  rw [intervalIntegral.integral_interval_sub_left ((cont_exp ω).intervalIntegrable _ _) ((cont_exp ω).intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.log y) (b := Real.log x) (C := 1) (f := fun y : ℝ => Complex.exp ((ω * y : ℝ) * Complex.I))
    fun y _ => (Complex.norm_exp_ofReal_mul_I _).le
  rwa [one_mul] at this

/-- One step of the sum. -/
lemma lint_step (ω : ℝ) {x : ℝ} (hx : 0 < x) : ‖term ω x - (lint ω (x + 1) - lint ω x)‖ ≤ (1 + |ω|) / x ^ 2 := by
  set C := (1 + |ω|) / x ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have h1 : ∀ t ∈ Set.Icc x (x + 1), ‖term ω t - term ω x‖ ≤ C := fun t ht => by
    choose! D hD1 hD2 using fun (y : ℝ) (hy : 0 < y) => term_deriv ω hy
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := term ω) (f' := D) (a := x) (b := x + 1) (C := C)
      (fun y hy => (hD1 y (hx.trans_le hy.1)).hasDerivWithinAt) (fun y hy => (hD2 y (hx.trans_le hy.1)).trans (by
        have h0 := hy.1
        rw [hC]; gcongr)) t ht
    refine this.trans ?_
    nlinarith [ht.2]
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => lint ω t - (t : ℂ) * term ω x) (f' := fun t => term ω t - term ω x) (a := x) (b := x + 1) (C := C)
    (fun y hy => (by
      have := (lint_deriv ω (hx.trans_le hy.1)).fun_sub (((hasDerivAt_id y).ofReal_comp).mul_const (term ω x))
      simpa using this : HasDerivAt _ _ y).hasDerivWithinAt) (fun y hy => h1 y ⟨hy.1, hy.2.le⟩) (x + 1) ⟨by linarith, le_rfl⟩
  have e : term ω x - (lint ω (x + 1) - lint ω x) = -(lint ω (x + 1) - ((x + 1 : ℝ) : ℂ) * term ω x - (lint ω x - (x : ℂ) * term ω x)) := by push_cast; ring
  rw [e, norm_neg]
  refine h2.trans (le_of_eq ?_)
  ring

lemma sum_inv_sq {N₀ : ℝ} (h : 1 / 2 ≤ N₀) (n : ℕ) : ∑ i ∈ range n, 1 / (N₀ + i) ^ 2 ≤ 5 := by
  have key : ∀ n : ℕ, ∑ i ∈ range (n + 1), 1 / (N₀ + i) ^ 2 ≤ 5 - 1 / (N₀ + n + 1 / 2) := fun n => by
    induction n with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, add_zero]
      have h1 : 1 / N₀ ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      have h2 : 1 / (N₀ + 1 / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    | succ n ih =>
      rw [sum_range_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      set x := N₀ + ((n + 1 : ℕ) : ℝ) with hx
      have hx1 : 3 / 2 ≤ x := by rw [hx]; push_cast; linarith
      have e1 : N₀ + (n : ℝ) + 1 / 2 = x - 1 / 2 := by rw [hx]; push_cast; ring
      rw [e1] at ih
      have h3 : 1 / x ^ 2 ≤ 1 / (x - 1 / 2) - 1 / (x + 1 / 2) := by
        rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith
      linarith
  rcases n with _ | n
  · simp
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : 0 < 1 / (N₀ + n + 1 / 2) := by positivity
    linarith [key n]

/-- The sum without a cut. -/
lemma row_sum (ω : ℝ) {N₀ : ℝ} (h : 1 / 2 ≤ N₀) (n : ℕ) : ‖∑ i ∈ range n, term ω (N₀ + i) - (lint ω (N₀ + n) - lint ω N₀)‖ ≤ 5 * (1 + |ω|) := by
  have e : lint ω (N₀ + n) - lint ω N₀ = ∑ i ∈ range n, (lint ω (N₀ + i + 1) - lint ω (N₀ + i)) := by
    have := sum_range_sub (fun i : ℕ => lint ω (N₀ + i)) n
    simp only [Nat.cast_zero, add_zero] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by push_cast; rw [add_assoc]
  rw [e, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun (i : ℕ) _ => lint_step ω (x := N₀ + i) (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)).trans ?_
  have h2 := mul_le_mul_of_nonneg_right (sum_inv_sq h n) (show 0 ≤ 1 + |ω| by positivity)
  refine le_trans (le_of_eq ?_) h2
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

lemma log_ratio {x y K : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : x ≤ K * y) (h2 : y ≤ K * x) : |Real.log x - Real.log y| ≤ K := by
  have hK : 0 < K := by by_contra h; push Not at h; nlinarith
  have h3 := Real.log_le_log hx h1
  have h4 := Real.log_le_log hy h2
  rw [Real.log_mul hK.ne' hy.ne'] at h3
  rw [Real.log_mul hK.ne' hx.ne'] at h4
  have h5 := Real.log_le_sub_one_of_pos hK
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The sum with a cut** at `Z`, up to a bounded distance from `Y`. -/
theorem row_cut {C₀ D : ℝ} (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω N₀ Y Z : ℝ) (k : ℕ), |ω| ≤ 2 → 1 / 2 ≤ N₀ → N₀ ≤ C₀ → 1 ≤ Y → |Z - Y| ≤ D → Y + D < N₀ + k →
    ‖∑ i ∈ range k, (if N₀ + i ≤ Z then term ω (N₀ + i) else 0) - lint ω Y‖ ≤ C := by
  refine ⟨15 + (3 * D + 4 + |C₀|) + (2 + |C₀|), by positivity, fun ω N₀ Y Z k hω h1 h2 hY hZ hk => ?_⟩
  have hC₀ : N₀ ≤ |C₀| := h2.trans (le_abs_self _)
  obtain ⟨z1, z2⟩ := abs_le.1 hZ
  obtain ⟨n, n1, n2, n3, n4, n5⟩ : ∃ n ≤ k, (∀ i < n, N₀ + i ≤ Z) ∧ (∀ i, n ≤ i → Z < N₀ + i) ∧ Z < N₀ + n ∧ N₀ + n ≤ (3 * D + 4 + |C₀|) * Y := by
    have b0 : (0 : ℝ) ≤ |C₀| := abs_nonneg _
    rcases lt_or_ge Z N₀ with h | h
    · refine ⟨0, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ => ?_, by simpa using h, ?_⟩
      · have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith
      · rw [Nat.cast_zero, add_zero]; nlinarith
    · have f1 := Nat.floor_le (sub_nonneg.2 h)
      have f2 := Nat.lt_floor_add_one (Z - N₀)
      set f := ⌊Z - N₀⌋₊
      refine ⟨f + 1, ?_, fun i hi => ?_, fun i hi => ?_, by push_cast; linarith, by push_cast; nlinarith⟩
      · have : (f : ℝ) < k := by linarith
        exact Nat.succ_le_of_lt (by exact_mod_cast this)
      · have : (i : ℝ) ≤ f := by exact_mod_cast Nat.lt_succ_iff.1 hi
        linarith
      · have : ((f + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hi
        push_cast at this; linarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le n1
  rw [sum_range_add, sum_congr rfl fun i hi => ite_eq_left (n2 i (mem_range.1 hi)), sum_eq_zero (s := range r) fun i _ => ite_eq_right (not_le.2 (n3 _ (Nat.le_add_right _ _))), add_zero]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have q1 := row_sum ω h1 n
  have q2 : ‖lint ω (N₀ + n) - lint ω Y‖ ≤ 3 * D + 4 + |C₀| := norm_lint_sub.trans (log_ratio (by linarith) (by linarith) n5 (by
    have b0 : (0 : ℝ) ≤ |C₀| := abs_nonneg _
    nlinarith [mul_nonneg hD (show 0 ≤ N₀ + n - 1 / 2 by linarith), mul_nonneg b0 (show 0 ≤ N₀ + n by linarith)]))
  have q3 : ‖lint ω N₀‖ ≤ 2 + |C₀| := by
    have : lint ω 1 = 0 := by unfold lint; simp
    rw [← sub_zero (lint ω N₀), ← this]
    refine norm_lint_sub.trans (log_ratio (by linarith) one_pos (by linarith) (by nlinarith [abs_nonneg C₀]))
  have e : ∑ i ∈ range n, term ω (N₀ + i) - lint ω Y = (∑ i ∈ range n, term ω (N₀ + i) - (lint ω (N₀ + n) - lint ω N₀)) + (lint ω (N₀ + n) - lint ω Y) - lint ω N₀ := by ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (q1.trans (by nlinarith)) q2)) q3)

/-- The integral at the cut `M ^ c`. -/
lemma lint_rpow (ω : ℝ) {M : ℝ} (hM : 1 < M) (c : ℝ) : lint ω (M ^ c) = (Real.log M : ℂ) * ∫ t in (0 : ℝ)..c, Complex.exp ((ω * Real.log M * t : ℝ) * Complex.I) := by
  unfold lint
  rw [Real.log_rpow (by linarith)]
  have hL : Real.log M ≠ 0 := (Real.log_pos hM).ne'
  have := intervalIntegral.integral_comp_mul_left (a := 0) (b := c) (fun y : ℝ => Complex.exp ((ω * y : ℝ) * Complex.I)) hL
  rw [mul_zero, mul_comm (Real.log M) c] at this
  have h2 : (∫ t in (0 : ℝ)..c, Complex.exp ((ω * Real.log M * t : ℝ) * Complex.I)) = ∫ t in (0 : ℝ)..c, Complex.exp ((ω * (Real.log M * t) : ℝ) * Complex.I) := by simp only [mul_assoc]
  rw [h2, this, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hL, Complex.ofReal_one, one_mul]

/-- The limit integral depends continuously on the frequency. -/
lemma integral_cont (c : ℝ) : Continuous fun θ : ℝ => ∫ t in (0 : ℝ)..c, Complex.exp ((θ * t : ℝ) * Complex.I) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 c

end ThreePairings.Wave
