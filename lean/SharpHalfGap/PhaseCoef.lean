/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 3.3: the coefficients of the recurrence,
their limits as `p → ∞` at a fixed site, and bounds for the difference `D_i = ∑ (ρ_j - μ_j) - h` that do
not depend on `M`.
-/
import SharpHalfGap.PhaseStable
import SharpHalfGap.PhaseFirst

namespace SharpHalfGap

open Finset

/-- The limit `1/i` of the resistances. -/
noncomputable def rI (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

/-- The limit of the masses. -/
noncomputable def mI (d i : ℕ) : ℝ :=
  if d = 1 then 1 / ((i : ℝ) + 1) else (2 * i + 3) / (2 * ((i + 1) * (i + 2)))

/-- `-h`: the starting value of `D`. -/
noncomputable def dh (d : ℕ) : ℝ := if d = 1 then 0 else -(1 / 2)

/-- `D` for the family with finite `M`. -/
noncomputable def dF (d M n : ℕ) : ℝ := dh d + ∑ i ∈ range n, (phRho d M i - phMu d M i)

/-- `D` in the limit. -/
noncomputable def dI (d n : ℕ) : ℝ := dh d + ∑ i ∈ range n, (rI i - mI d i)

lemma dF_succ (d M n : ℕ) : dF d M (n + 1) = dF d M n + phRho d M n - phMu d M n := by
  unfold dF; rw [sum_range_succ]; ring

lemma dI_succ (d n : ℕ) : dI d (n + 1) = dI d n + rI n - mI d n := by
  unfold dI; rw [sum_range_succ]; ring

lemma mI_le (d i : ℕ) : 0 < mI d i ∧ mI d i ≤ 1 / ((i : ℝ) + 1) := by
  unfold mI
  split_ifs
  · exact ⟨by positivity, le_rfl⟩
  · refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [i.cast_nonneg (α := ℝ)]

lemma one_div_succ_le (i : ℕ) : 1 / ((i : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [i.cast_nonneg (α := ℝ)]

lemma mI_unit (d i : ℕ) : 0 ≤ mI d i ∧ mI d i ≤ 1 :=
  ⟨(mI_le d i).1.le, (mI_le d i).2.trans (one_div_succ_le i)⟩

lemma phMu_le (d M i : ℕ) : phMu d M i ≤ 1 / ((i : ℝ) + 1) := by
  unfold phMu
  split_ifs
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [i.cast_nonneg (α := ℝ), M.cast_nonneg (α := ℝ)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [i.cast_nonneg (α := ℝ)]

lemma phMu_unit (d M i : ℕ) : 0 ≤ phMu d M i ∧ phMu d M i ≤ 1 :=
  ⟨(phMu_pos d M i).le, (phMu_le d M i).trans (one_div_succ_le i)⟩

/-- In the limit `D = 0` or `D = -1/(2(i + 1))`. -/
lemma dI_eq (d n : ℕ) : dI d n = if d = 1 then 0 else -(1 / (2 * ((n : ℝ) + 1))) := by
  induction n with
  | zero => unfold dI dh; split_ifs <;> norm_num
  | succ n ih =>
    rw [dI_succ, ih]; unfold rI mI
    split_ifs
    · ring
    · push_cast; field_simp; ring

lemma abs_dI_le (d n : ℕ) : |dI d n| ≤ 1 / ((n : ℝ) + 1) := by
  rw [dI_eq]
  split_ifs
  · rw [abs_zero]; positivity
  · rw [abs_neg, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])

/-! ### The logarithmic part at the right end -/

/-- `A_i = ∑_{j ≤ i} 1/(p - j)`. -/
noncomputable def aA (M i : ℕ) : ℝ := ∑ j ∈ range (i + 1), 1 / ((M : ℝ) - j)

lemma aA_nonneg {M i : ℕ} (hi : i < M) : 0 ≤ aA M i := sum_nonneg fun j hj => by
  have := sub_pos' (M := M) (i := j) (by have := mem_range.1 hj; omega); positivity

lemma aA_le {M i : ℕ} (hi : i < M) : aA M i ≤ (i + 1) / (M - i) := by
  have h0 := sub_pos' hi
  refine (sum_le_card_nsmul _ _ (1 / ((M : ℝ) - i)) fun j hj => ?_).trans (le_of_eq ?_)
  · have hj' : (j : ℝ) ≤ i := by exact_mod_cast (by have := mem_range.1 hj; omega : j ≤ i)
    exact one_div_le_one_div_of_le h0 (by linarith)
  · rw [card_range, nsmul_eq_mul]; push_cast; ring

lemma aA_succ (M i : ℕ) : aA (M + 1) (i + 1) = aA M i + 1 / ((M : ℝ) + 1) := by
  unfold aA
  rw [sum_range_succ' _ (i + 1)]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    push_cast; congr 1; ring
  · push_cast; ring

lemma sum_aA (M : ℕ) : ∑ i ∈ range M, aA M i = M ∧ ∑ i ∈ range M, aA M i ^ 2 ≤ 2 * M := by
  induction M with
  | zero => simp
  | succ M ih =>
    obtain ⟨h1, h2⟩ := ih
    have h0 : aA (M + 1) 0 = 1 / ((M : ℝ) + 1) := by simp [aA]
    have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [sum_range_succ', sum_range_succ', h0]
    simp only [aA_succ, add_sq, sum_add_distrib, h1, sum_const, card_range, nsmul_eq_mul,
      ← sum_mul, ← mul_sum]
    push_cast
    constructor
    · field_simp; ring
    · have e : ∑ i ∈ range M, aA M i ^ 2 + 2 * (M : ℝ) * (1 / (M + 1)) + M * (1 / ((M : ℝ) + 1)) ^ 2 +
          (1 / ((M : ℝ) + 1)) ^ 2 = ∑ i ∈ range M, aA M i ^ 2 + (2 * M + 1) / (M + 1) := by
        field_simp; ring
      have e2 : (2 * (M : ℝ) + 1) / (M + 1) ≤ 2 := by rw [div_le_iff₀ hM]; linarith
      linarith

/-- The two cases: far from the right end `A` is small, near it `1/(i + 1)` is. -/
lemma aA_mul_le {M i : ℕ} (hi : i < M) : 1 / ((i : ℝ) + 1) * aA M i ≤ (2 + 2 * aA M i) / (M + 1) ∧
    1 / ((i : ℝ) + 1) * aA M i ^ 2 ≤ (2 + 2 * aA M i ^ 2) / (M + 1) ∧
    (1 / ((i : ℝ) + 1)) ^ 2 * aA M i ≤ (2 * (1 / ((i : ℝ) + 1)) + 4 * aA M i) / (M + 1) := by
  have h0 := sub_pos' hi
  have hA := aA_nonneg hi
  have hA1 := aA_le hi
  have hi0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / ((i : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by rw [ha]; exact one_div_succ_le i
  rw [← ha]
  set A := aA M i
  rcases le_total (2 * ((i : ℝ) + 1)) (M + 1) with h | h
  · have h1 : A ≤ 2 * (i + 1) / (M + 1) := hA1.trans (by
      rw [div_le_div_iff₀ h0 hM]; nlinarith)
    have h2 : a * A ≤ 2 / (M + 1) := by
      calc a * A ≤ a * (2 * (i + 1) / (M + 1)) := by gcongr
        _ = _ := by rw [ha]; field_simp
    have h3 : A ≤ 1 := h1.trans (by rw [div_le_one hM]; exact h)
    have h4 : 2 / ((M : ℝ) + 1) ≤ (2 + 2 * A) / (M + 1) := by gcongr; linarith
    have h5 : 2 / ((M : ℝ) + 1) ≤ (2 + 2 * A ^ 2) / (M + 1) := by gcongr; nlinarith
    refine ⟨h2.trans h4, le_trans ?_ (h2.trans h5), ?_⟩
    · nlinarith [mul_nonneg ha0.le hA]
    · calc a ^ 2 * A = a * (a * A) := by ring
        _ ≤ a * (2 / (M + 1)) := by gcongr
        _ = 2 * a / (M + 1) := by ring
        _ ≤ _ := by gcongr; linarith
  · have h1 : a ≤ 2 / (M + 1) := by
      rw [ha, div_le_div_iff₀ hi0 hM]; linarith
    refine ⟨?_, ?_, ?_⟩
    · calc a * A ≤ 2 / (M + 1) * A := by gcongr
        _ = 2 * A / (M + 1) := by ring
        _ ≤ _ := by gcongr; linarith
    · calc a * A ^ 2 ≤ 2 / (M + 1) * A ^ 2 := by gcongr
        _ = 2 * A ^ 2 / (M + 1) := by ring
        _ ≤ _ := by gcongr; linarith
    · calc a ^ 2 * A = a * (a * A) := by ring
        _ ≤ 1 * (2 / (M + 1) * A) := by gcongr
        _ = 2 * A / (M + 1) := by ring
        _ ≤ _ := by gcongr; linarith

/-- The resistances exceed their limits by at most `1/(p - i)`. -/
lemma rho_sub {d M i : ℕ} (hi : i < M) : 0 ≤ phRho d M i - rI i ∧
    phRho d M i - rI i ≤ 1 / ((M : ℝ) - i) := by
  have h0 := sub_pos' hi
  have hi0 := i.cast_nonneg (α := ℝ)
  unfold phRho rI
  split_ifs
  · have e : ((M : ℝ) + 1) / ((i + 1) * (M - i)) - 1 / (i + 1) = 1 / (M - i) := by field_simp; ring
    rw [e]; exact ⟨by positivity, le_rfl⟩
  · have e : ((M : ℝ) + 1) ^ 2 / ((i + 1) * ((M - i) * (M + 2 + i))) - 1 / (i + 1) =
        (i + 1) / (M + 2 + i) * (1 / (M - i)) := by field_simp; ring
    rw [e]
    refine ⟨by positivity, mul_le_of_le_one_left (by positivity) ?_⟩
    rw [div_le_one (by positivity)]; linarith [M.cast_nonneg (α := ℝ)]

lemma mu_sub (d M i : ℕ) : 0 ≤ mI d i - phMu d M i ∧ mI d i - phMu d M i ≤ 1 / ((M : ℝ) + 1) := by
  unfold phMu mI
  split_ifs
  · have e : 1 / ((i : ℝ) + 1) - (M + 1) / ((i + 1) * (M + 2 + i)) = 1 / (M + 2 + i) := by
      field_simp; ring
    rw [e]
    exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by linarith [i.cast_nonneg (α := ℝ)])⟩
  · rw [sub_self]; exact ⟨le_rfl, by positivity⟩

/-- `|D_{i+1}| ≤ 1/(i + 1) + 2 A_i`. -/
lemma abs_dF_le {d M i : ℕ} (hi : i < M) : |dF d M (i + 1)| ≤ 1 / ((i : ℝ) + 1) + 2 * aA M i := by
  have e : dF d M (i + 1) = dI d (i + 1) +
      ∑ j ∈ range (i + 1), ((phRho d M j - rI j) + (mI d j - phMu d M j)) := by
    unfold dF dI
    rw [add_assoc, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun j _ => by ring
  have h1 : |∑ j ∈ range (i + 1), ((phRho d M j - rI j) + (mI d j - phMu d M j))| ≤ 2 * aA M i := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [aA, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hjM : j < M := by have := mem_range.1 hj; omega
    have h0 := sub_pos' hjM
    obtain ⟨a1, a2⟩ := rho_sub (d := d) hjM
    obtain ⟨b1, b2⟩ := mu_sub d M j
    have : 1 / ((M : ℝ) + 1) ≤ 1 / (M - j) :=
      one_div_le_one_div_of_le h0 (by linarith [j.cast_nonneg (α := ℝ)])
    rw [abs_of_nonneg (by linarith)]; linarith
  have h2 := abs_dI_le d (i + 1)
  have h3 : 1 / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add (h2.trans h3) h1)

/-- **The total correction is bounded, uniformly in `M`.** -/
lemma sum_gg_finite (d M : ℕ) {k n : ℕ} (hn : n ≤ M) :
    ∑ i ∈ Ico k n, gg' (phMu d M i) (dF d M (i + 1)) ≤ 63 := by
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have h : ∀ i ∈ range M, gg' (phMu d M i) (dF d M (i + 1)) ≤ 4 * (1 / ((i : ℝ) + 1) ^ 2) +
      2 * ((2 + 2 * aA M i) / (M + 1)) + 8 * ((2 + 2 * aA M i ^ 2) / (M + 1)) := by
    intro i hi
    have hi := mem_range.1 hi
    obtain ⟨h1, h2, -⟩ := aA_mul_le hi
    have hA := aA_nonneg hi
    have hD := abs_dF_le (d := d) hi
    have hm := phMu_le d M i
    have hm0 := phMu_pos d M i
    have e : 1 / ((i : ℝ) + 1) ^ 2 = (1 / ((i : ℝ) + 1)) ^ 2 := by rw [div_pow, one_pow]
    have ha1 := one_div_succ_le i
    rw [e]
    unfold gg'
    rw [← sq_abs (dF d M (i + 1))]
    have ha0 : 0 < 1 / ((i : ℝ) + 1) := by positivity
    set a := 1 / ((i : ℝ) + 1)
    set A := aA M i
    have hx := abs_nonneg (dF d M (i + 1))
    set x := |dF d M (i + 1)|
    have g1 : x ^ 2 ≤ 2 * a ^ 2 + 8 * A ^ 2 := by nlinarith [sq_nonneg (a - 2 * A)]
    calc phMu d M i * (phMu d M i + x + x ^ 2) ≤ a * (a + (a + 2 * A) + (2 * a ^ 2 + 8 * A ^ 2)) := by
          gcongr
      _ = 2 * a ^ 2 + 2 * a ^ 2 * a + 2 * (a * A) + 8 * (a * A ^ 2) := by ring
      _ ≤ 2 * a ^ 2 + 2 * a ^ 2 * 1 + 2 * ((2 + 2 * A) / (M + 1)) + 8 * ((2 + 2 * A ^ 2) / (M + 1)) := by
          gcongr
      _ = _ := by ring
  have h1 : ∑ i ∈ Ico k n, gg' (phMu d M i) (dF d M (i + 1)) ≤
      ∑ i ∈ range M, gg' (phMu d M i) (dF d M (i + 1)) :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (by have := (mem_Ico.1 hi).2; omega))
      fun i _ _ => gg'_nonneg (phMu_pos _ _ _).le
  refine (h1.trans (sum_le_sum h)).trans ?_
  obtain ⟨s1, s2⟩ := sum_aA M
  have s3 : ∑ i ∈ range M, 1 / ((i : ℝ) + 1) ^ 2 ≤ 1.645 := by
    refine le_trans ?_ zeta_two_le
    have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
      exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    exact hs.sum_le_tsum (range M) fun i _ => by positivity
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div,
    sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, s1]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have q1 : ((M : ℝ) * 2 + 2 * M) / (M + 1) ≤ 4 := by rw [div_le_iff₀ hM]; linarith
  have q2 : ((M : ℝ) * 2 + 2 * ∑ i ∈ range M, aA M i ^ 2) / (M + 1) ≤ 6 := by
    rw [div_le_iff₀ hM]; linarith
  linarith

/-- The same in the limit. -/
lemma sum_gg_limit (d k n : ℕ) : ∑ i ∈ Ico k n, gg' (mI d i) (dI d (i + 1)) ≤ 63 := by
  have h : ∀ i ∈ range n, gg' (mI d i) (dI d (i + 1)) ≤ 3 * (1 / ((i : ℝ) + 1) ^ 2) := by
    intro i _
    obtain ⟨hm0, hm⟩ := mI_le d i
    have hD := abs_dI_le d (i + 1)
    have h3 : 1 / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    have hD := hD.trans h3
    have ha1 := one_div_succ_le i
    have e : 1 / ((i : ℝ) + 1) ^ 2 = (1 / ((i : ℝ) + 1)) ^ 2 := by rw [div_pow, one_pow]
    rw [e]; unfold gg'; rw [← sq_abs (dI d (i + 1))]
    have ha0 : 0 < 1 / ((i : ℝ) + 1) := by positivity
    set a := 1 / ((i : ℝ) + 1)
    have hx := abs_nonneg (dI d (i + 1))
    set x := |dI d (i + 1)|
    calc mI d i * (mI d i + x + x ^ 2) ≤ a * (a + a + a ^ 2) := by gcongr
      _ = 2 * a ^ 2 + a ^ 2 * a := by ring
      _ ≤ 2 * a ^ 2 + a ^ 2 * 1 := by gcongr
      _ = _ := by ring
  have h1 : ∑ i ∈ Ico k n, gg' (mI d i) (dI d (i + 1)) ≤ ∑ i ∈ range n, gg' (mI d i) (dI d (i + 1)) :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ico.1 hi).2)
      fun i _ _ => gg'_nonneg (mI_unit d i).1
  have s3 : ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 1.645 := by
    refine le_trans ?_ zeta_two_le
    have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
      exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    exact hs.sum_le_tsum (range n) fun i _ => by positivity
  refine (h1.trans (sum_le_sum h)).trans ?_
  rw [← mul_sum]; linarith

lemma sum_inv_sq_tail {n M : ℕ} (hn : 1 ≤ n) (h : n ≤ M) :
    ∑ i ∈ Ico n M, 1 / ((i : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / M := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [sum_Ico_succ_top hM]
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have : 1 / ((M : ℝ) + 1) ^ 2 ≤ 1 / M - 1 / ((M + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- A crude bound, enough for the inhomogeneous terms. -/
lemma abs_dF_crude (d M : ℕ) {n : ℕ} (hn : n ≤ M) : |dF d M n| ≤ 1 + 2 * SharpHalfGap.hn M := by
  have h0 : 0 ≤ SharpHalfGap.hn M := by unfold SharpHalfGap.hn; positivity
  rcases n with _ | i
  · unfold dF dh; split_ifs <;> norm_num [abs_of_nonneg] <;> linarith
  · refine (abs_dF_le (by omega)).trans ?_
    have h1 : aA M i ≤ SharpHalfGap.hn M := by
      rw [← sum_reflect_hn]
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hn) fun j hj _ => by
        have := sub_pos' (mem_range.1 hj); positivity
    linarith [one_div_succ_le i]

end SharpHalfGap
