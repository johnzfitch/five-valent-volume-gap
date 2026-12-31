/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 3.4 at the right end: the solution of the
finite recurrence started at the right, `Z = 0`, `Y = 1`, and its distance from `G, F`.
-/
import SharpHalfGap.PhaseRight

namespace SharpHalfGap

open Finset

/-- The recurrence run backwards, `k` steps from the right end. -/
def bk (ρ μ : ℕ → ℝ) (w : ℝ) (M : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 => ((bk ρ μ w M k).1 + w * μ (M - 1 - k) * (bk ρ μ w M k).2,
      (bk ρ μ w M k).2 - w * ρ (M - 1 - k) *
        ((bk ρ μ w M k).1 + w * μ (M - 1 - k) * (bk ρ μ w M k).2))

def zR (ρ μ : ℕ → ℝ) (w : ℝ) (M i : ℕ) : ℝ := (bk ρ μ w M (M - i)).1
def yR (ρ μ : ℕ → ℝ) (w : ℝ) (M i : ℕ) : ℝ := (bk ρ μ w M (M - i)).2

section

variable (ρ μ : ℕ → ℝ) (w : ℝ) (M : ℕ)

lemma zR_last : zR ρ μ w M M = 0 := by simp [zR, bk]
lemma yR_last : yR ρ μ w M M = 1 := by simp [yR, bk]

lemma back_step {i : ℕ} (hi : i < M) : zR ρ μ w M i = zR ρ μ w M (i + 1) + w * μ i * yR ρ μ w M (i + 1) ∧
    yR ρ μ w M i = yR ρ μ w M (i + 1) - w * ρ i * zR ρ μ w M i := by
  have h1 : M - i = (M - (i + 1)) + 1 := by omega
  have h2 : M - 1 - (M - (i + 1)) = i := by omega
  unfold zR yR
  rw [h1, bk, h2]
  exact ⟨rfl, rfl⟩

end

/-- The right data, uniformly. -/
theorem right_data {W : ℝ} (hW : 0 ≤ W) : ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → r ≤ W →
    ∃ C : ℂ, RightData r K C ∧ ‖C‖ ≤ K ∧ 1 ≤ K * ‖C‖ ∧
      ∀ n, ‖vI 1 r n - C * pP r n‖ ≤ K / ((n : ℝ) + 1) := by
  obtain ⟨K, hK, h⟩ := right_solution hW
  refine ⟨K, hK, fun r hr hrW => ?_⟩
  obtain ⟨C, h1, h2, h3, h4⟩ := h r hr hrW
  exact ⟨C, ⟨hr, hK, fun t a b => (h4 t a b).1, fun t a b => (h4 t a b).2.1,
    fun t a b => (h4 t a b).2.2.1, fun t a b => (h4 t a b).2.2.2⟩, h1, h2, h3⟩

lemma one_le_hn {M : ℕ} (hM : 1 ≤ M) : 1 ≤ hn M := by
  have := hn_mono hM
  simpa [hn] using this

/-- The sums of the residual bounds. -/
lemma residual_sum {n M : ℕ} (hn1 : 1 ≤ n) (h : n ≤ M) :
    ∑ i ∈ Ico n M, (1 / (i : ℝ) ^ 2 + 1 / (i * ((M : ℝ) - i))) ≤ 4 / n + 3 * hn M / M := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · have h1 := sum_inv_sq_tail hn1 h
    have h2 : ∑ i ∈ Ico n M, 1 / (i : ℝ) ^ 2 ≤ 4 * ∑ i ∈ Ico n M, 1 / ((i : ℝ) + 1) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hi : (1 : ℝ) ≤ i := by exact_mod_cast hn1.trans (mem_Ico.1 hi).1
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : 0 < 1 / (M : ℝ) := by positivity
    have e : 4 / (n : ℝ) = 4 * (1 / n) := by ring
    rw [e]; linarith
  · have h1 : ∑ i ∈ Ico n M, 1 / ((i : ℝ) * (M - i)) ≤
        ∑ i ∈ Ico n M, 1 / (M : ℝ) * (2 * (1 / ((i : ℝ) + 1)) + 1 / (M - i)) := by
      refine sum_le_sum fun i hi => ?_
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hn1.trans (mem_Ico.1 hi).1
      have h0 := sub_pos' (mem_Ico.1 hi).2
      have e : 1 / ((i : ℝ) * (M - i)) = 1 / M * (1 / i + 1 / (M - i)) := by field_simp; ring
      rw [e]
      gcongr
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    refine h1.trans ?_
    have h2 : ∑ i ∈ Ico n M, 1 / (M : ℝ) * (2 * (1 / ((i : ℝ) + 1)) + 1 / (M - i)) ≤
        ∑ i ∈ range M, 1 / (M : ℝ) * (2 * (1 / ((i : ℝ) + 1)) + 1 / (M - i)) :=
      sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ico.1 hi).2) fun i hi _ => by
        have := sub_pos' (mem_range.1 hi); positivity
    refine h2.trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_reflect_hn, ← hn]; ring

/-- **The right solution is close to `G, F`.** -/
theorem right_close {W : ℝ} (hW : 0 ≤ W) {K : ℝ} (hK : 1 ≤ K) : ∃ K' : ℝ, 0 ≤ K' ∧
    ∀ (d M n : ℕ) (w : ℝ) (C : ℂ), d = 1 ∨ d = 2 → 0 ≤ w → w ≤ W → 1 ≤ n → 2 * n ≤ M →
      RightData (w / d) K C →
      ‖cv (zR (phRho d M) (phMu d M) w M n) (yR (phRho d M) (phMu d M) w M n) -
        cv (ggS d M w n) (ffS d M w n)‖ ≤ K' * (hn M / n + hn M ^ 2 / M) := by
  have hc := cW_nonneg hW
  have hK0 : 0 < K := by linarith
  refine ⟨(1 + W * 3) * (Real.exp (cW W * 63) *
    (12 * (1 + W) * K + 128 * (cW W * (K * (1 + W) ^ 2)))), by positivity,
    fun d M n w C hd hw hwW hn1 hn h => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hM : (0 : ℝ) < M := by exact_mod_cast hM1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hH := one_le_hn hM1
  obtain ⟨H, hHd⟩ : ∃ H, H = SharpHalfGap.hn M := ⟨_, rfl⟩
  rw [← hHd] at hH ⊢
  have hH0 : 0 < H := by linarith
  set z := zR (phRho d M) (phMu d M) w M with hz
  set y := yR (phRho d M) (phMu d M) w M with hy
  have h1 := stab_bwd (k := n) (n := M) (Z := fun i => z i - ggS d M w i) (Y := fun i => y i - ffS d M w i)
    (e := fun i => -(ffS d M w (i + 1) - ffS d M w i - w * phRho d M i * ggS d M w i))
    (f := fun i => -(ggS d M w (i + 1) - ggS d M w i + w * phMu d M i * ffS d M w (i + 1)))
    hw hwW (by omega) (dF_succ d M) (phMu_unit d M)
    (fun i _ hi => by
      have e1 : y i = y (i + 1) - w * phRho d M i * z i := (back_step _ _ w M hi).2
      push_cast; linear_combination -e1)
    (fun i _ hi => by
      have e1 : z i = z (i + 1) + w * phMu d M i * y (i + 1) := (back_step _ _ w M hi).1
      push_cast; linear_combination -e1)
  -- the right end
  have hD : ∀ i ≤ M, |dF d M i| ≤ 1 + 2 * H := fun i hi => by rw [hHd]; exact abs_dF_crude d M hi
  have hend : ‖cv (z M - ggS d M w M) (y M - ffS d M w M - w * dF d M M * (z M - ggS d M w M))‖ ≤
      12 * (1 + W) * K * (H / n + H ^ 2 / M) := by
    have a1 := (cv_shear_le (Z := z M - ggS d M w M) (Y := y M - ffS d M w M) (D := dF d M M) hw).1
    have a2 := cv_le (z M - ggS d M w M) (y M - ffS d M w M)
    have ez : z M = 0 := zR_last _ _ w M
    have ey : y M = 1 := yR_last _ _ w M
    obtain ⟨t0, t1, t2⟩ := tT_mem (d := d) (M := M) (s := M) hM (by linarith)
    rw [show (2 : ℝ) * (M + 1 - M) / (M + 1) = 2 / (M + 1) by ring] at t2
    have g1 : |ggS d M w M| ≤ K * (2 / (M + 1)) := (h.hG _ t0 t1).trans (by gcongr)
    have g2 : |ffS d M w M - 1| ≤ K * (2 / (M + 1)) := (h.hF1 _ t0 t1).trans (by gcongr)
    have a3 : ‖cv (z M - ggS d M w M) (y M - ffS d M w M)‖ ≤ 4 * K * (1 / (M + 1)) := by
      refine a2.trans ?_
      rw [ez, ey, zero_sub, abs_neg, abs_sub_comm 1]
      calc _ ≤ K * (2 / (M + 1)) + K * (2 / (M + 1)) := add_le_add g1 g2
        _ = _ := by ring
    have a4 : 1 + w * |dF d M M| ≤ 3 * (1 + W) * H := by
      have : w * |dF d M M| ≤ W * (1 + 2 * H) := by have := hD M le_rfl; gcongr
      nlinarith
    calc _ ≤ _ := a1
      _ ≤ 3 * (1 + W) * H * (4 * K * (1 / (M + 1))) := by gcongr
      _ = 12 * (1 + W) * K * (H * (1 / (M + 1))) := by ring
      _ ≤ _ := by
          gcongr
          have b1 : 1 / ((M : ℝ) + 1) ≤ 1 / M := one_div_le_one_div_of_le hM (by linarith)
          have b2 : H * (1 / ((M : ℝ) + 1)) ≤ H ^ 2 / M := by
            calc _ ≤ H * (1 / M) := by gcongr
              _ = H * 1 / M := by ring
              _ ≤ H * H / M := by gcongr
              _ = _ := by ring
          have b3 : 0 < H / n := by positivity
          linarith
  -- the residuals
  have hs : ∑ i ∈ Ico n M, cW W * ((1 + |dF d M (i + 1)|) *
      (|-(ffS d M w (i + 1) - ffS d M w i - w * phRho d M i * ggS d M w i)| +
        |-(ggS d M w (i + 1) - ggS d M w i + w * phMu d M i * ffS d M w (i + 1))|)) ≤
      128 * (cW W * (K * (1 + W) ^ 2)) * (H / n + H ^ 2 / M) := by
    have h2 : ∀ i ∈ Ico n M, cW W * ((1 + |dF d M (i + 1)|) *
        (|-(ffS d M w (i + 1) - ffS d M w i - w * phRho d M i * ggS d M w i)| +
        |-(ggS d M w (i + 1) - ggS d M w i + w * phMu d M i * ffS d M w (i + 1))|)) ≤
        cW W * (4 * H * (8 * K * (1 + W) ^ 2)) * (1 / (i : ℝ) ^ 2 + 1 / (i * (M - i))) := fun i hi => by
      obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
      have r := residual hd hw hwW h (show 1 ≤ i by omega) hi2
      have hD1 := hD (i + 1) hi2
      rw [abs_neg, abs_neg]
      calc _ ≤ cW W * (4 * H * (8 * K * (1 + W) ^ 2 * (1 / (i : ℝ) ^ 2 + 1 / (i * (M - i))))) := by
            gcongr; linarith
        _ = _ := by ring
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum]
    have h3 := residual_sum hn1 (show n ≤ M by omega)
    rw [← hHd] at h3
    calc _ ≤ cW W * (4 * H * (8 * K * (1 + W) ^ 2)) * (4 / n + 3 * H / M) := by gcongr
      _ = 32 * (cW W * (K * (1 + W) ^ 2)) * (4 * (H / n) + 3 * (H ^ 2 / M)) := by ring
      _ ≤ 32 * (cW W * (K * (1 + W) ^ 2)) * (4 * (H / n) + 4 * (H ^ 2 / M)) := by gcongr; norm_num
      _ = _ := by ring
  have hg : Real.exp (cW W * ∑ i ∈ Ico n M, gg' (phMu d M i) (dF d M (i + 1))) ≤ Real.exp (cW W * 63) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_gg_finite d M le_rfl) hc)
  have h3 := (cv_shear_le (Z := z n - ggS d M w n) (Y := y n - ffS d M w n) (D := dF d M n) hw).2
  have h4 : w * |dF d M n| ≤ W * 3 := by have := abs_dF_half (d := d) hn; gcongr
  rw [cv_sub]
  have hq : 0 ≤ H / n + H ^ 2 / M := by positivity
  calc _ ≤ _ := h3
    _ ≤ (1 + W * 3) * (Real.exp (cW W * 63) * (12 * (1 + W) * K * (H / n + H ^ 2 / M) +
        128 * (cW W * (K * (1 + W) ^ 2)) * (H / n + H ^ 2 / M))) := by
        gcongr
        refine h1.trans (mul_le_mul hg (add_le_add hend hs) ?_ (Real.exp_pos _).le)
        exact add_nonneg (norm_nonneg _) (sum_nonneg fun i _ => by positivity)
    _ = _ := by ring

end SharpHalfGap
