/-
"Two Reflections at Fixed Common Spin", the left problem: the size of the coefficients of the Gauss series, and Gauss's theorem for its sum at `1`
when the third parameter is a positive real number and the series converges.
-/
import PhaseRule.ConnectionGauss

namespace TwoReflections.Left

open Complex Filter Topology PhaseRule PhaseRule.Series PhaseRule.Connection

lemma ne_neg_of_pos {C : ℝ} (hC : 0 < C) (n : ℕ) : (C : ℂ) ≠ -n := fun h => by
  have h1 := congrArg Complex.re h
  simp only [ofReal_re, neg_re, natCast_re] at h1
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- `(A)_n (B)_n / ((C)_n n!) (n + 1)^(C + 1 - A - B) → Γ(C) / (Γ(A) Γ(B))`. -/
lemma tendsto_coeff (A B : ℂ) {C : ℂ} (hC : ∀ n : ℕ, C ≠ -n) :
    Tendsto (fun n : ℕ => gaussCoeff A B C n * ((n + 1 : ℝ) : ℂ) ^ (C + 1 - A - B)) atTop (𝓝 (Gamma C / (Gamma A * Gamma B))) := by
  have h1 : ∀ n : ℕ, (1 : ℂ) ≠ -n := fun n => by simpa using natCast_ne_neg le_rfl n
  have h := (tendsto_ratio (A := A) hC).mul (tendsto_ratio (A := B) h1)
  rw [Gamma_one, div_mul_div_comm, mul_one] at h
  refine h.congr fun n => ?_
  have hn : ((n + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [PhaseRule.Series.ratio, PhaseRule.Series.ratio, gaussCoeff, ascPochhammer_eval_one, show C + 1 - A - B = (C - A) + (1 - B) by ring, cpow_add _ _ hn]
  rw [mul_mul_mul_comm, div_mul_div_comm]

lemma bound_of_tendsto {t : ℕ → ℂ} {s c : ℂ} (h : Tendsto (fun n : ℕ => t n * ((n + 1 : ℝ) : ℂ) ^ s) atTop (𝓝 c)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖t n‖ ≤ M * (n + 1 : ℝ) ^ (-s.re) := by
  obtain ⟨M, hM⟩ := h.norm.bddAbove_range
  refine ⟨M, (norm_nonneg _).trans (hM ⟨0, rfl⟩), fun n => ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : ‖t n * ((n + 1 : ℝ) : ℂ) ^ s‖ ≤ M := hM ⟨n, rfl⟩
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hn] at h1
  rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn _)]
  exact h1

lemma summable_shift {s : ℝ} (hs : 1 < s) : Summable fun n : ℕ => (n + 1 : ℝ) ^ (-s) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -s < -1))
  simpa using this

lemma tendsto_shift_rpow {s : ℝ} (hs : 0 < s) : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ (-s)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

variable {A B : ℂ} {C : ℝ}

lemma coeff_bound (hC : 0 < C) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖gaussCoeff A B C n‖ ≤ M * (n + 1 : ℝ) ^ (-((C - A - B).re + 1)) := by
  obtain ⟨M, h0, h⟩ := bound_of_tendsto (tendsto_coeff A B (ne_neg_of_pos hC))
  refine ⟨M, h0, fun n => (h n).trans_eq ?_⟩
  congr 3
  simp
  ring

lemma summable_coeff (hC : 0 < C) (h : 0 < (C - A - B).re) : Summable fun n => ‖gaussCoeff A B C n‖ := by
  obtain ⟨M, -, hM⟩ := coeff_bound (A := A) (B := B) hC
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hM ((summable_shift (by linarith)).mul_left M)

/-- The step of the third parameter. -/
lemma gauss_step (hC : 0 < C) (h : 0 < (C - A - B).re) :
    C * (C - A - B) * ∑' n, gaussCoeff A B C n = (C - A) * (C - B) * ∑' n, gaussCoeff A B (C + 1 : ℝ) n := by
  have hC1 : 0 < C + 1 := by linarith
  have h1 : 0 < ((C + 1 : ℝ) - A - B).re := by simp at h ⊢; linarith
  have hs := (summable_coeff hC h).of_norm
  have hs1 := (summable_coeff hC1 h1).of_norm
  have step : ∀ n : ℕ, C * (C - A - B) * gaussCoeff A B C n - (C - A) * (C - B) * gaussCoeff A B (C + 1 : ℝ) n =
      -C * (n + 1 : ℕ) * gaussCoeff A B C (n + 1) - -C * n * gaussCoeff A B C n := fun n => by
    have c0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    have cn : (C : ℂ) + n ≠ 0 := by exact_mod_cast (by positivity : C + n ≠ 0)
    have n1 : (1 : ℂ) + n ≠ 0 := by rw [add_comm]; exact Nat.cast_add_one_ne_zero n
    have p0 := ascPochhammer_ne_zero (ne_neg_of_pos hC) n
    have e : gaussCoeff A B (C + 1 : ℝ) n = C / (C + n) * gaussCoeff A B C n := by
      have p1 := ascPochhammer_ne_zero (ne_neg_of_pos hC1) n
      have e1 : (C : ℂ) * (ascPochhammer ℂ n).eval ((C + 1 : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (C : ℂ) * (C + n) := by
        rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left]
        simp
      have nf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      rw [gaussCoeff, gaussCoeff, div_mul_div_comm, div_eq_div_iff (mul_ne_zero p1 nf) (mul_ne_zero cn (mul_ne_zero p0 nf))]
      linear_combination -(ascPochhammer ℂ n).eval A * (ascPochhammer ℂ n).eval B * n.factorial * e1
    rw [e, gaussCoeff_succ]
    push_cast
    field_simp
    ring
  have hz : Tendsto (fun n : ℕ => -C * n * gaussCoeff A B C n) atTop (𝓝 0) := by
    obtain ⟨M, -, hM⟩ := coeff_bound (A := A) (B := B) hC
    refine squeeze_zero_norm (a := fun n : ℕ => C * M * (n + 1 : ℝ) ^ (-(C - A - B).re)) (fun n => ?_) (by simpa using (tendsto_shift_rpow h).const_mul (C * M))
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hC.le, norm_natCast]
    calc C * n * ‖gaussCoeff A B C n‖ ≤ C * (n + 1) * (M * (n + 1 : ℝ) ^ (-((C - A - B).re + 1))) :=
          mul_le_mul (by gcongr; linarith) (hM n) (norm_nonneg _) (by positivity)
      _ = C * M * (n + 1 : ℝ) ^ (-(C - A - B).re) := by
          rw [neg_add, Real.rpow_add hn, Real.rpow_neg_one]
          field_simp
  have hd := ((hs.mul_left (C * (C - A - B))).sub (hs1.mul_left ((C - A) * (C - B)))).hasSum.tendsto_sum_nat
  rw [(hs.mul_left _).tsum_sub (hs1.mul_left _), tsum_mul_left, tsum_mul_left] at hd
  simp only [step, Finset.sum_range_sub (fun n : ℕ => -(C : ℂ) * n * gaussCoeff A B C n)] at hd
  have := tendsto_nhds_unique hd (by simpa using hz)
  exact sub_eq_zero.1 this

/-- The step repeated `n` times. -/
lemma gauss_steps (hC : 0 < C) (h : 0 < (C - A - B).re) (n : ℕ) :
    (ascPochhammer ℂ n).eval (C : ℂ) * (ascPochhammer ℂ n).eval (C - A - B) * ∑' i, gaussCoeff A B C i =
      (ascPochhammer ℂ n).eval (C - A) * (ascPochhammer ℂ n).eval (C - B) * ∑' i, gaussCoeff A B (C + n : ℝ) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have H := gauss_step (A := A) (B := B) (C := C + n) (by linarith) (by simp at h ⊢; linarith)
    rw [show ((C + (n + 1 : ℕ) : ℝ)) = C + n + 1 by push_cast; ring]
    simp only [ascPochhammer_succ_eval]
    push_cast at H ih ⊢
    linear_combination (C + n) * (C - A - B + n) * ih + (ascPochhammer ℂ n).eval (C - A) * (ascPochhammer ℂ n).eval (C - B) * H

lemma norm_coeff (hC : 0 < C) (i : ℕ) : ‖gaussCoeff A B C i‖ =
    ‖(ascPochhammer ℂ i).eval A * (ascPochhammer ℂ i).eval B‖ / (i.factorial * ∏ j ∈ Finset.range i, (C + j)) := by
  have h : ‖(ascPochhammer ℂ i).eval (C : ℂ)‖ = ∏ j ∈ Finset.range i, (C + j) := by
    rw [ascPochhammer_eval_eq_prod, norm_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← ofReal_natCast, ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [gaussCoeff, norm_div, norm_mul _ (i.factorial : ℂ), h, norm_natCast, mul_comm (i.factorial : ℝ)]

/-- The sum tends to its first term for a large third parameter. -/
lemma tendsto_sum_one (hC : 0 < C) (h : 0 < (C - A - B).re) : Tendsto (fun n : ℕ => ∑' i, gaussCoeff A B (C + n : ℝ) i) atTop (𝓝 1) := by
  have h1 : ∑' i : ℕ, (if i = 0 then (1 : ℂ) else 0) = 1 := tsum_ite_eq 0 _
  rw [← h1]
  refine tendsto_tsum_of_dominated_convergence (summable_coeff hC h) (fun i => ?_) (Eventually.of_forall fun n i => ?_)
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [gaussCoeff]
    · rw [ite_eq_right hi.ne']
      obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      set N := ‖(ascPochhammer ℂ (i + 1)).eval A * (ascPochhammer ℂ (i + 1)).eval B‖ with hN
      have hP : 0 < ∏ j ∈ Finset.range i, (C + (j + 1 : ℕ)) := Finset.prod_pos fun j _ => by positivity
      refine squeeze_zero_norm (a := fun n : ℕ => N / (∏ j ∈ Finset.range i, (C + (j + 1 : ℕ))) * (C + n)⁻¹) (fun n => ?_) ?_
      · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        rw [norm_coeff (by linarith), ← hN, Finset.prod_range_succ', ← div_eq_mul_inv, div_div]
        refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
        have h2 : ∏ j ∈ Finset.range i, (C + (j + 1 : ℕ)) ≤ ∏ j ∈ Finset.range i, (C + n + (j + 1 : ℕ)) := by
          gcongr with j _
          linarith
        have h3 : (1 : ℝ) ≤ (i + 1).factorial := by exact_mod_cast (i + 1).factorial_pos
        calc (∏ j ∈ Finset.range i, (C + (j + 1 : ℕ))) * (C + n) ≤ (∏ j ∈ Finset.range i, (C + n + (j + 1 : ℕ))) * (C + n + (0 : ℕ)) := by
              rw [Nat.cast_zero, add_zero]; exact mul_le_mul_of_nonneg_right h2 (by linarith)
          _ ≤ _ := le_mul_of_one_le_left (mul_nonneg (hP.le.trans h2) (by simp; linarith)) h3
      · have h4 : Tendsto (fun n : ℕ => (C + n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
        simpa using h4.const_mul (N / (∏ j ∈ Finset.range i, (C + (j + 1 : ℕ))))
  · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [norm_coeff (by linarith), norm_coeff hC]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos (by positivity) (Finset.prod_pos fun j _ => by positivity)) ?_
    gcongr with j _
    linarith

/-- **Gauss's theorem.** -/
theorem gauss_sum (hC : 0 < C) (h : 0 < (C - A - B).re) :
    ∑' i, gaussCoeff A B C i = Gamma C * Gamma (C - A - B) / (Gamma (C - A) * Gamma (C - B)) := by
  have hD : ∀ n : ℕ, (C : ℂ) - A - B ≠ -n := fun n hn => by
    rw [hn] at h
    simp only [neg_re, natCast_re] at h
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have l1 := ((tendsto_ratio (A := C - A) (ne_neg_of_pos hC)).mul (tendsto_ratio (A := C - B) hD)).mul (tendsto_sum_one hC h)
  rw [mul_one, div_mul_div_comm] at l1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) l1
  have hn : ((n + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have p1 := ascPochhammer_ne_zero (ne_neg_of_pos hC) n
  have p2 := ascPochhammer_ne_zero hD n
  have e : ((n + 1 : ℝ) : ℂ) ^ ((C : ℂ) - (C - A)) * ((n + 1 : ℝ) : ℂ) ^ ((C : ℂ) - A - B - (C - B)) = 1 := by
    rw [← cpow_add _ _ hn, show (C : ℂ) - (C - A) + (C - A - B - (C - B)) = 0 by ring, cpow_zero]
  rw [PhaseRule.Series.ratio, PhaseRule.Series.ratio, mul_mul_mul_comm, e, mul_one, div_mul_div_comm, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero p1 p2)]
  linear_combination gauss_steps (A := A) (B := B) hC h n

end TwoReflections.Left
