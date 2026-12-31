/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section A.3: the first family has no zero up to
`ω = π M / (2 p log M)` for `M ≥ 50000`. The cells are numbered from `0`.
-/
import SharpHalfGap.PhaseFinite

namespace SharpHalfGap

open Finset

variable {M : ℕ}

/-- `1/(p - j) + 1/(p + j)` at `j = i + 1`. -/
noncomputable def fB (M i : ℕ) : ℝ := 1 / ((M : ℝ) - i) + 1 / (M + 2 + i)

/-- `D_i = ∑_{j ≤ i} (ρ_j - μ_j)`. -/
noncomputable def fD (M n : ℕ) : ℝ := ∑ i ∈ range n, fB M i

/-- `u_i = ∑_{j ≤ i} μ_j`. -/
noncomputable def fU (M n : ℕ) : ℝ := ∑ i ∈ range n, phMu 1 M i

/-- The length to the right of the first `i` cells. -/
noncomputable def fT (M n : ℕ) : ℝ := fU M M - fU M n

lemma fMu_eq (M i : ℕ) : phMu 1 M i = 1 / ((i : ℝ) + 1) - 1 / (M + 2 + i) := by
  rw [phMu, ite_eq_left rfl]; field_simp; ring

lemma fMu_le (M i : ℕ) : phMu 1 M i ≤ 1 / ((i : ℝ) + 1) := by
  rw [fMu_eq]; have : 0 < 1 / ((M : ℝ) + 2 + i) := by positivity
  linarith

lemma sub_pos' {i : ℕ} (hi : i < M) : (0 : ℝ) < M - i := sub_pos.2 (by exact_mod_cast hi)

lemma fRho_eq {i : ℕ} (hi : i < M) : phRho 1 M i = phMu 1 M i + fB M i := by
  have := sub_pos' hi
  rw [phRho, phMu, fB, ite_eq_left rfl, ite_eq_left rfl]; field_simp; ring

lemma fB_pos {i : ℕ} (hi : i < M) : 0 < fB M i := by
  have := sub_pos' hi
  unfold fB; positivity

lemma fD_succ (M n : ℕ) : fD M (n + 1) = fD M n + fB M n := sum_range_succ _ _
lemma fU_succ (M n : ℕ) : fU M (n + 1) = fU M n + phMu 1 M n := sum_range_succ _ _
lemma fT_succ (M n : ℕ) : fT M n = fT M (n + 1) + phMu 1 M n := by unfold fT; rw [fU_succ]; ring

lemma fD_nonneg {n : ℕ} (hn : n ≤ M) : 0 ≤ fD M n :=
  sum_nonneg fun i hi => (fB_pos (by have := mem_range.1 hi; omega)).le

lemma fU_nonneg (M n : ℕ) : 0 ≤ fU M n := sum_nonneg fun i _ => (phMu_pos _ _ _).le

lemma fU_le (M n : ℕ) : fU M n ≤ hn n := sum_le_sum fun i _ => fMu_le M i

lemma fT_eq {n : ℕ} (hn : n ≤ M) : fT M n = ∑ i ∈ Ico n M, phMu 1 M i := by
  unfold fT fU; rw [← sum_range_add_sum_Ico _ hn]; ring

lemma fT_nonneg {n : ℕ} (hn : n ≤ M) : 0 ≤ fT M n := by
  rw [fT_eq hn]; exact sum_nonneg fun i _ => (phMu_pos _ _ _).le

lemma fT_le_hn {n : ℕ} : fT M n ≤ hn M := by
  have := fU_nonneg M n; have := fU_le M M; unfold fT; linarith

/-- `T_{i} ≤ (p - i)/i`, at `i + 1`. -/
lemma fT_le {i : ℕ} (hi : i < M) : fT M i ≤ (M - i) / (i + 1) := by
  rw [fT_eq hi.le]
  refine (sum_le_card_nsmul _ _ (1 / ((i : ℝ) + 1)) fun j hj => ?_).trans (le_of_eq ?_)
  · refine (fMu_le M j).trans ?_
    have : (i : ℝ) ≤ j := by exact_mod_cast (mem_Ico.1 hj).1
    gcongr
  · rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hi.le]; ring

lemma fB_eq {i : ℕ} (hi : i < M) : fB M i = 2 * (M + 1) / ((M - i) * (M + 2 + i)) := by
  have := sub_pos' hi
  unfold fB; field_simp; ring

/-- `D_i ≤ 2 i / (p - i)`, at `i + 1`. -/
lemma fD_le {i : ℕ} (hi : i < M) : fD M (i + 1) ≤ 2 * (i + 1) / (M - i) := by
  have h0 := sub_pos' hi
  refine (sum_le_card_nsmul _ _ (2 / ((M : ℝ) - i)) fun j hj => ?_).trans (le_of_eq ?_)
  · have hj : j ≤ i := by have := mem_range.1 hj; omega
    have hj' : (j : ℝ) ≤ i := by exact_mod_cast hj
    have h1 := sub_pos' (hj.trans_lt hi)
    rw [fB_eq (hj.trans_lt hi), div_le_div_iff₀ (by positivity) h0]
    have h2 : (2 * (M + 1) : ℝ) * (M - i) ≤ 2 * ((M + 2 + j) * (M - j)) := by
      nlinarith [j.cast_nonneg (α := ℝ)]
    linarith
  · rw [card_range, nsmul_eq_mul]; push_cast; ring

/-- `D_i T_i ≤ 2`. -/
lemma fD_mul_fT_le {i : ℕ} (hi : i < M) : fD M (i + 1) * fT M i ≤ 2 := by
  have h0 := sub_pos' hi
  refine (mul_le_mul (fD_le hi) (fT_le hi) (fT_nonneg hi.le) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- `D_{i-1} ≤ b(T_i)`. -/
lemma fD_le_log {i : ℕ} (hi : i < M) : fD M (i - 1) ≤ -Real.log (1 - Real.exp (-fT M i)) := by
  have hT : 0 < fT M i := by
    rw [fT_succ]; have := fT_nonneg (M := M) (n := i + 1) hi; have := phMu_pos 1 M i; linarith
  have he : Real.exp (-fT M i) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have he0 := Real.exp_pos (-fT M i)
  rcases i with _ | i
  · have : Real.log (1 - Real.exp (-fT M 0)) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    simp [fD]; linarith
  rw [Nat.add_sub_cancel]
  have hM0 : (0 : ℝ) < M := by have := sub_pos' hi; have := (i + 1).cast_nonneg (α := ℝ); linarith
  -- the bound for `T`
  have h1 : ∀ n, i + 1 ≤ n → n ≤ M → fT M (i + 1) - fT M n ≤
      Real.log (((M : ℝ) + 1 + (i + 1)) / (i + 1)) - Real.log (((M : ℝ) + 1 + n) / n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; push_cast; simp
    | succ n hn ih =>
      intro hnM
      have h2 := ih (by omega)
      have h3 := fT_succ M n
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h4 : phMu 1 M n ≤ Real.log (((M : ℝ) + 1 + n) / n) -
          Real.log (((M : ℝ) + 1 + (n + 1 : ℕ)) / (n + 1 : ℕ)) := by
        push_cast
        rw [← Real.log_div (by positivity) (by positivity)]
        refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
        rw [phMu, ite_eq_left rfl]
        have e : 1 - ((((M : ℝ) + 1 + n) / n) / ((M + 1 + (n + 1)) / (n + 1)))⁻¹ =
            (M + 1) / ((n + 1) * (M + 1 + n)) := by field_simp; ring
        rw [e]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      linarith
  have h2 := h1 M (by omega) le_rfl
  rw [show fT M M = 0 by unfold fT; ring, sub_zero] at h2
  have h3 : Real.log 2 ≤ Real.log (((M : ℝ) + 1 + M) / M) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hM0]; linarith
  have h4 : 2 * ((i : ℝ) + 1) / (M + 1 + (i + 1)) ≤ Real.exp (-fT M (i + 1)) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    have : Real.log (2 * ((i : ℝ) + 1) / (M + 1 + (i + 1))) =
        Real.log 2 - Real.log (((M : ℝ) + 1 + (i + 1)) / (i + 1)) := by
      rw [← Real.log_div (by norm_num) (by positivity)]; congr 1; field_simp
    rw [this]; linarith
  have hi' : (0 : ℝ) < M - i - 1 := by have := sub_pos' hi; push_cast at this; linarith
  have h5 : Real.log (1 - Real.exp (-fT M (i + 1))) ≤ Real.log ((M - i) / (M + 1 + (i + 1))) := by
    refine Real.log_le_log (by linarith) ?_
    have : ((M : ℝ) - i) / (M + 1 + (i + 1)) = 1 - 2 * ((i : ℝ) + 1) / (M + 1 + (i + 1)) := by
      field_simp; ring
    rw [this]; linarith
  -- the bound for `D`
  have h6 : ∀ n, n ≤ i → fD M n ≤ Real.log (M * (M + 1 + n) / ((M - n) * (M + 1))) := by
    intro n
    induction n with
    | zero => intro _; simp [fD]
    | succ n ih =>
      intro hn
      have h7 := ih (by omega)
      have h8 : (0 : ℝ) < M - (n + 1) := by
        have : ((n + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hn
        push_cast at this; linarith
      have h9 : (0 : ℝ) < M - n := by linarith
      rw [fD_succ, fB]
      push_cast
      have a1 := Real.one_sub_inv_le_log_of_pos (show 0 < ((M : ℝ) - n) / (M - (n + 1)) by positivity)
      have a2 := Real.one_sub_inv_le_log_of_pos (show 0 < ((M : ℝ) + 2 + n) / (M + 1 + n) by positivity)
      have e1 : 1 - (((M : ℝ) - n) / (M - (n + 1)))⁻¹ = 1 / (M - n) := by field_simp; ring
      have e2 : 1 - (((M : ℝ) + 2 + n) / (M + 1 + n))⁻¹ = 1 / (M + 2 + n) := by field_simp; ring
      rw [e1] at a1
      rw [e2] at a2
      have e3 : Real.log (M * (M + 1 + (n + 1)) / ((M - (n + 1)) * (M + 1))) =
          Real.log (M * (M + 1 + n) / ((M - n) * (M + 1))) + Real.log (((M : ℝ) - n) / (M - (n + 1))) +
            Real.log (((M : ℝ) + 2 + n) / (M + 1 + n)) := by
        rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp; ring
      rw [e3]; linarith
  have hi2 : (0 : ℝ) < M - i := by linarith
  have h7 : Real.log (M * (M + 1 + i) / ((M - i) * (M + 1))) ≤
      Real.log ((M + 1 + (i + 1)) / (M - i)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) hi2]
    have : (M : ℝ) * (M + 1 + i) ≤ (M + 1 + (i + 1)) * (M + 1) := by nlinarith [i.cast_nonneg (α := ℝ)]
    nlinarith
  have h8 : Real.log (((M : ℝ) + 1 + (i + 1)) / (M - i)) = -Real.log ((M - i) / (M + 1 + (i + 1))) := by
    rw [← Real.log_inv, inv_div]
  linarith [h6 i le_rfl]

/-! ### The five sums -/

lemma sum_reflect_hn (M : ℕ) : ∑ i ∈ range M, 1 / ((M : ℝ) - i) = hn M := by
  rw [hn, ← sum_range_reflect (fun j : ℕ => 1 / ((j : ℝ) + 1))]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have : (((M - 1 - i : ℕ) : ℝ)) + 1 = M - i := by
    have : M - 1 - i + 1 + i = M := by omega
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast at this; linarith
  rw [this]

lemma sum_split (M : ℕ) : ∑ i ∈ range M, 1 / (((M : ℝ) - i) * (i + 1)) = 2 * hn M / (M + 1) := by
  have h : ∀ i ∈ range M, 1 / (((M : ℝ) - i) * (i + 1)) =
      (1 / ((M : ℝ) - i) + 1 / ((i : ℝ) + 1)) / (M + 1) := fun i hi => by
    have := sub_pos' (mem_range.1 hi)
    field_simp; ring
  rw [sum_congr rfl h, ← sum_div, sum_add_distrib, sum_reflect_hn, hn]; ring

lemma sum_S1 (hM : 30 ≤ M) : ∑ i ∈ range M, (fU M (i + 1) * phMu 1 M i ^ 2 - phMu 1 M i ^ 3 / 3) ≤
    2.0061 := by
  refine (sum_le_sum fun i _ => ?_).trans (harmonic_sum_le hM)
  have h1 := fMu_le M i
  have h2 := phMu_pos 1 M i
  have h3 := fU_le M (i + 1)
  have h4 : 1 / ((i : ℝ) + 1) ≤ hn (i + 1) := by
    rw [hn_succ]; have : 0 ≤ hn i := by simpa using hn_mono i.zero_le
    linarith
  have e : hn (i + 1) / ((i : ℝ) + 1) ^ 2 - 1 / (3 * ((i : ℝ) + 1) ^ 3) =
      hn (i + 1) * (1 / ((i : ℝ) + 1)) ^ 2 - (1 / ((i : ℝ) + 1)) ^ 3 / 3 := by field_simp
  rw [e]
  generalize 1 / ((i : ℝ) + 1) = a at *
  generalize phMu 1 M i = m at *
  generalize hn (i + 1) = H at *
  have h5 : fU M (i + 1) * m ^ 2 ≤ H * m ^ 2 := by gcongr
  have h6 : 0 ≤ (a - m) * (H * (a + m) - (a ^ 2 + a * m + m ^ 2) / 3) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith
  nlinarith

lemma sum_S2 (M : ℕ) : ∑ i ∈ range M, phMu 1 M i ^ 2 ≤ 1.645 := by
  refine le_trans ?_ zeta_two_le
  have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  refine le_trans (sum_le_sum fun i _ => ?_) (hs.sum_le_tsum (range M) fun i _ => by positivity)
  have := pow_le_pow_left₀ (phMu_pos 1 M i).le (fMu_le M i) 2
  rwa [div_pow, one_pow] at this

lemma sum_S3 (M : ℕ) : ∑ i ∈ range M, fD M (i + 1) * phMu 1 M i ^ 2 ≤ 4 * hn M / (M + 1) := by
  have h : ∀ i ∈ range M, fD M (i + 1) * phMu 1 M i ^ 2 ≤ 2 * (1 / (((M : ℝ) - i) * (i + 1))) :=
    fun i hi => by
      have h0 := sub_pos' (mem_range.1 hi)
      refine (mul_le_mul (fD_le (mem_range.1 hi)) (pow_le_pow_left₀ (phMu_pos 1 M i).le (fMu_le M i) 2)
        (by positivity) (by positivity)).trans (le_of_eq ?_)
      field_simp
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [← mul_sum, sum_split]; ring

lemma fD_step (M : ℕ) {i : ℕ} (hi : i < M) : fD M (i + 1) ≤ fD M (i - 1) + 2 * fB M i := by
  rcases i with _ | i
  · rw [fD_succ]; have := fB_pos hi; simp only [Nat.zero_sub]; linarith
  · rw [fD_succ, fD_succ, Nat.add_sub_cancel]
    have h1 := sub_pos' hi
    have h2 := sub_pos' (show i < M by omega)
    have : fB M i ≤ fB M (i + 1) := by
      rw [fB_eq hi, fB_eq (by omega)]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      push_cast; nlinarith [i.cast_nonneg (α := ℝ)]
    linarith

lemma fT_anti {i : ℕ} : fT M (i + 1) < fT M i := by
  rw [fT_succ M i]; linarith [phMu_pos 1 M i]

lemma fT_last (M : ℕ) : fT M M = 0 := by unfold fT; ring

lemma sum_S5 (M : ℕ) : ∑ i ∈ range M, fD M (i + 1) * phMu 1 M i ≤ 1.645 + 8 * hn M / (M + 1) := by
  have h1 := (sum_log_le (T := fT M) (M := M) (fun i _ => fT_anti) (fT_last M)).1.trans zeta_two_le
  have h : ∀ i ∈ range M, fD M (i + 1) * phMu 1 M i ≤
      -Real.log (1 - Real.exp (-fT M i)) * (fT M i - fT M (i + 1)) +
        4 * (1 / (((M : ℝ) - i) * (i + 1))) := fun i hi => by
    have hi := mem_range.1 hi
    have h0 := sub_pos' hi
    have m := phMu_pos 1 M i
    have e : fT M i - fT M (i + 1) = phMu 1 M i := by rw [fT_succ M i]; ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_right (fD_step M hi) m.le
    have h3 := mul_le_mul_of_nonneg_right (fD_le_log hi) m.le
    have h4 : fB M i * phMu 1 M i ≤ 2 * (1 / (((M : ℝ) - i) * (i + 1))) := by
      refine (mul_le_mul_of_nonneg_left (fMu_le M i) (fB_pos hi).le).trans ?_
      rw [fB_eq hi, div_mul_div_comm, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ ((M : ℝ) - i) * (i + 1) := by positivity
      nlinarith [mul_nonneg this (show (0 : ℝ) ≤ i + 1 by positivity)]
    linarith
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_split]
  have : 4 * (2 * hn M / ((M : ℝ) + 1)) = 8 * hn M / (M + 1) := by ring
  linarith

lemma fB_mul_fT {i : ℕ} (hi : i < M) : fB M i * fT M i ≤ 8 / 3 * hn M / (M + 1) := by
  have h0 := sub_pos' hi
  have hH := hn_pos (show 0 < M by omega)
  have hH1 : 1 ≤ hn M := by
    have := hn_mono (show 0 + 1 ≤ M by omega); rw [hn_succ] at this; simpa using this
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  rw [fB_eq hi]
  rcases le_total (2 * ((i : ℝ) + 1)) (M + 1) with h | h
  · refine (mul_le_mul_of_nonneg_left fT_le_hn (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * ((M : ℝ) + 1) ^ 2 ≤ 8 / 3 * ((M - i) * (M + 2 + i)) := by nlinarith
    nlinarith
  · refine (mul_le_mul_of_nonneg_left (fT_le hi) (by positivity)).trans ?_
    have e : 2 * ((M : ℝ) + 1) / ((M - i) * (M + 2 + i)) * ((M - i) / (i + 1)) =
      2 * (M + 1) / ((M + 2 + i) * (i + 1)) := by field_simp
    rw [e]
    refine le_trans ?_ (show 8 / 3 * 1 / ((M : ℝ) + 1) ≤ 8 / 3 * hn M / (M + 1) by gcongr)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma sum_S4 (M : ℕ) : ∑ i ∈ range M, fD M (i + 1) * (fT M (i + 1) * phMu 1 M i + phMu 1 M i ^ 2 / 2) ≤
    1.2021 + 16 / 3 * hn M ^ 2 / (M + 1) := by
  have h1 := (sum_log_le (T := fT M) (M := M) (fun i _ => fT_anti) (fT_last M)).2.trans zeta_three_le
  have h : ∀ i ∈ range M, fD M (i + 1) * (fT M (i + 1) * phMu 1 M i + phMu 1 M i ^ 2 / 2) ≤
      -Real.log (1 - Real.exp (-fT M i)) * ((fT M i ^ 2 - fT M (i + 1) ^ 2) / 2) +
        16 / 3 * hn M / (M + 1) * phMu 1 M i := fun i hi => by
    have hi := mem_range.1 hi
    have m := phMu_pos 1 M i
    have t1 := fT_nonneg (M := M) (n := i + 1) hi
    have e : (fT M i ^ 2 - fT M (i + 1) ^ 2) / 2 =
      fT M (i + 1) * phMu 1 M i + phMu 1 M i ^ 2 / 2 := by rw [fT_succ M i]; ring
    rw [e]
    set X := fT M (i + 1) * phMu 1 M i + phMu 1 M i ^ 2 / 2 with hX
    have hX0 : 0 ≤ X := by positivity
    have hX1 : X ≤ fT M i * phMu 1 M i := by rw [fT_succ M i, hX]; nlinarith
    have h2 := mul_le_mul_of_nonneg_right (fD_step M hi) hX0
    have h3 := mul_le_mul_of_nonneg_right (fD_le_log hi) hX0
    have h4 := mul_le_mul_of_nonneg_left hX1 (fB_pos hi).le
    have h5 := mul_le_mul_of_nonneg_right (fB_mul_fT hi) m.le
    have e2 : 16 / 3 * hn M / ((M : ℝ) + 1) * phMu 1 M i =
      2 * (8 / 3 * hn M / (M + 1) * phMu 1 M i) := by ring
    rw [e2]; linarith
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h6 : ∑ i ∈ range M, phMu 1 M i ≤ hn M := fU_le M M
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 16 / 3 * hn M / ((M : ℝ) + 1) by
    have : 0 ≤ hn M := by simpa using hn_mono M.zero_le
    positivity)
  have e : 16 / 3 * hn M / ((M : ℝ) + 1) * hn M = 16 / 3 * hn M ^ 2 / (M + 1) := by ring
  linarith

end SharpHalfGap
