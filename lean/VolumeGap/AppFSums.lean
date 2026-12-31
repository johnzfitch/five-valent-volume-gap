/-
"The Volume Gap at Five-Valent Vertices", Appendix F (`appE_jtwo.tex`): the constants `S(m)`, `Θ₀` and the count-form
sums of Lemma F.5.
-/
import VolumeGap.AppFLinks
import VolumeGap.AppFPoly
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Harmonic.Defs

namespace VolumeGap

open Finset

/-- `S(m) = ∑_{i ≥ 1} 1 / (i (i + 2m))`. -/
noncomputable def sumS (m : ℕ) : ℝ := ∑' i : ℕ, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 1 + 2 * m))

/-- `φ(k) = (2k + 1)(2k + 3) / ((k + 2)(2k - 1))`. -/
noncomputable def phiT (k : ℝ) : ℝ := (2 * k + 1) * (2 * k + 3) / ((k + 2) * (2 * k - 1))

/-- `Θ₀ = ∑_{k ≥ 1} φ(k) / (k + 1)²`. -/
noncomputable def theta0 : ℝ := ∑' i : ℕ, phiT ((i : ℝ) + 1) / ((i : ℝ) + 1 + 1) ^ 2

lemma summable_sq_shift (a : ℕ) : Summable fun i : ℕ => 1 / ((i : ℝ) + a) ^ 2 := by
  have h := (summable_nat_add_iff a).2 (Real.summable_one_div_nat_pow (p := 2) |>.2 one_lt_two)
  simpa using h

lemma summable_sumS (m : ℕ) : Summable fun i : ℕ => 1 / (((i : ℝ) + 1) * ((i : ℝ) + 1 + 2 * m)) := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (summable_sq_shift 1)
  have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Nat.cast_one]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- `S(0) = π² / 6`. -/
theorem sumS_zero : sumS 0 = Real.pi ^ 2 / 6 := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [sum_range_one, Nat.cast_zero] at h
  norm_num at h
  unfold sumS
  rw [← h.tsum_eq]
  refine tsum_congr fun i => ?_
  push_cast
  rw [mul_zero, add_zero, one_div, pow_two]

lemma hasSum_shift (M : ℕ) : HasSum (fun i : ℕ => 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 1 + M)) (harmonic M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h : HasSum (fun i : ℕ => 1 / ((i : ℝ) + 1 + M) - 1 / (((i + 1 : ℕ) : ℝ) + 1 + M)) (1 / ((M : ℝ) + 1)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have e : ∀ n : ℕ, ∑ i ∈ range n, (1 / ((i : ℝ) + 1 + M) - 1 / (((i + 1 : ℕ) : ℝ) + 1 + M)) =
            1 / ((M : ℝ) + 1) - 1 / ((n : ℝ) + 1 + M) := fun n => by
          rw [sum_range_sub' (fun i : ℕ => 1 / ((i : ℝ) + 1 + M))]
          push_cast; rw [zero_add, add_comm (1 : ℝ) M]
        simp only [e]
        have h2 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 + M)) Filter.atTop (nhds 0) := by
          have h3 := (Filter.tendsto_add_atTop_iff_nat (1 + M)).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          refine h3.congr fun n => ?_
          push_cast; rw [add_assoc]
        simpa using h2.const_sub (1 / ((M : ℝ) + 1))
      · intro i
        refine sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) ?_)
        push_cast; linarith
    have h4 := ih.add h
    rw [harmonic_succ]
    convert h4 using 1
    · funext i; push_cast; ring
    · push_cast; rw [one_div]

/-- `S(m) = H_{2m} / (2m)` for `m ≥ 1`. -/
theorem sumS_pos {m : ℕ} (hm : 1 ≤ m) : sumS m = (harmonic (2 * m) : ℝ) / (2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := (hasSum_shift (2 * m)).div_const (2 * m : ℝ)
  rw [← h.tsum_eq]
  refine tsum_congr fun i => ?_
  have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  push_cast
  field_simp
  ring

lemma sumS_nonneg (m : ℕ) : 0 ≤ sumS m := tsum_nonneg fun i => by positivity

/-- A piece of the series `S(m)`. -/
lemma piece_sumS {m lo j : ℕ} (h : m ≤ lo) :
    ∑ k ∈ Ico lo j, 1 / (((k : ℝ) + 1 - m) * ((k : ℝ) + 1 + m)) ≤ sumS m := by
  have h1 : ∑ k ∈ Ico lo j, 1 / (((k : ℝ) + 1 - m) * ((k : ℝ) + 1 + m)) ≤
      ∑ k ∈ Ico m (m + j), 1 / (((k : ℝ) + 1 - m) * ((k : ℝ) + 1 + m)) := by
    refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico h (by omega)) fun k hk _ => ?_
    have h2 : (m : ℝ) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
    have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact one_div_nonneg.2 (mul_nonneg (by linarith) (by linarith))
  refine h1.trans ?_
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    ((summable_sumS m).sum_le_tsum (range j) fun i _ => by positivity)
  push_cast; congr 2 <;> ring

lemma phiT_pos {k : ℝ} (hk : 1 ≤ k) : 0 < phiT k := by
  unfold phiT; exact div_pos (by nlinarith) (mul_pos (by linarith) (by linarith))

lemma phiT_anti {i k : ℝ} (h1 : 1 ≤ i) (h2 : i ≤ k) : phiT k ≤ phiT i := by
  unfold phiT
  rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
  obtain ⟨a, rfl⟩ : ∃ a, i = 1 + a := ⟨i - 1, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = 1 + a + b := ⟨k - (1 + a), by ring⟩
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have h : 0 ≤ 4 * a ^ 2 * b + 4 * a * b ^ 2 + 36 * a * b + 18 * b ^ 2 + 67 * b := by positivity
  nlinarith

lemma summable_theta : Summable fun i : ℕ => phiT ((i : ℝ) + 1) / ((i : ℝ) + 1 + 1) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) ((summable_sq_shift 2).mul_left 5)
  · have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact div_nonneg (phiT_pos (by linarith)).le (sq_nonneg _)
  · have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h1 := phiT_anti (i := 1) (k := (i : ℝ) + 1) le_rfl (by linarith)
    have h2 : phiT 1 = 5 := by unfold phiT; norm_num
    rw [h2] at h1
    push_cast
    rw [show (i : ℝ) + 1 + 1 = i + 2 by ring, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The comparison function of the tail of `Θ₀`. -/
noncomputable def thetaTail (w : ℝ) : ℝ := 2 / w + 3 / 2 / w ^ 2 + 11 / 6 / w ^ 3 + 3 / w ^ 4

lemma theta_step {v : ℝ} (hv : 0 ≤ v) : phiT (v + 30) / (v + 30 + 1) ^ 2 ≤ thetaTail (v + 31) - thetaTail (v + 32) := by
  have h : thetaTail (v + 31) - thetaTail (v + 32) - phiT (v + 30) / (v + 30 + 1) ^ 2 =
      (24 * v ^ 4 + 2758 * v ^ 3 + 117799 * v ^ 2 + 2211947 * v + 15364538) /
        (6 * (v + 31) ^ 4 * (v + 32) ^ 4 * (2 * v + 59)) := by
    unfold thetaTail phiT
    have h1 : v + 31 ≠ 0 := by positivity
    have h2 : v + 32 ≠ 0 := by positivity
    have h3 : 2 * v + 59 ≠ 0 := by positivity
    rw [show v + 30 + 1 = v + 31 by ring, show v + 30 + 2 = v + 32 by ring,
      show 2 * (v + 30) - 1 = 2 * v + 59 by ring]
    field_simp
    ring
  have h2 : 0 ≤ (24 * v ^ 4 + 2758 * v ^ 3 + 117799 * v ^ 2 + 2211947 * v + 15364538) /
        (6 * (v + 31) ^ 4 * (v + 32) ^ 4 * (2 * v + 59)) := by positivity
  linarith

/-- `Θ₀ ≤ 2.21190`. -/
theorem theta0_le : theta0 ≤ 2.21190 := by
  refine summable_theta.tsum_le_of_sum_range_le fun N => ?_
  have h1 : ∑ i ∈ range N, phiT ((i : ℝ) + 1) / ((i : ℝ) + 1 + 1) ^ 2 ≤
      ∑ i ∈ range (29 + N), phiT ((i : ℝ) + 1) / ((i : ℝ) + 1 + 1) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i _ _ =>
      div_nonneg (phiT_pos (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])).le (sq_nonneg _)
  refine h1.trans ?_
  rw [sum_range_add]
  have h2 : ∑ i ∈ range N, phiT (((29 + i : ℕ) : ℝ) + 1) / (((29 + i : ℕ) : ℝ) + 1 + 1) ^ 2 ≤ thetaTail 31 := by
    have h3 : ∀ i ∈ range N, phiT (((29 + i : ℕ) : ℝ) + 1) / (((29 + i : ℕ) : ℝ) + 1 + 1) ^ 2 ≤
        thetaTail ((i : ℝ) + 31) - thetaTail (((i + 1 : ℕ) : ℝ) + 31) := fun i _ => by
      have h4 := theta_step (v := (i : ℝ)) (Nat.cast_nonneg i)
      push_cast
      rw [show 29 + (i : ℝ) + 1 = i + 30 by ring, show (i : ℝ) + 1 + 31 = i + 32 by ring]
      exact h4
    refine (sum_le_sum h3).trans ?_
    rw [sum_range_sub' (fun i : ℕ => thetaTail ((i : ℝ) + 31))]
    have h5 : 0 ≤ thetaTail ((N : ℝ) + 31) := by unfold thetaTail; positivity
    push_cast
    rw [zero_add]
    linarith
  have h6 : ∑ i ∈ range 29, phiT ((i : ℝ) + 1) / ((i : ℝ) + 1 + 1) ^ 2 + thetaTail 31 ≤ 2.21190 := by
    unfold phiT thetaTail
    simp only [sum_range_succ, sum_range_zero]
    push_cast
    norm_num
  linarith

/-- A piece of the series `Θ₀`, with `k = m + i`. -/
lemma piece_theta {m lo j : ℕ} (h : m + 1 ≤ lo) :
    ∑ k ∈ Ico lo j, phiT k / (((k : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) ≤ theta0 := by
  have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : ∑ k ∈ Ico lo j, phiT k / (((k : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) ≤
      ∑ k ∈ Ico (m + 1) (m + 1 + j), phiT k / (((k : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) := by
    refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico h (by omega)) fun k hk _ => ?_
    have h2 : (m : ℝ) + 1 ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
    exact div_nonneg (phiT_pos (by linarith)).le (by nlinarith)
  refine h1.trans ?_
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine le_trans (sum_le_sum fun i _ => ?_) (summable_theta.sum_le_tsum (range j) fun i _ => ?_)
  · have h4 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    push_cast
    refine div_le_div₀ (phiT_pos (by linarith)).le (phiT_anti (by linarith) (by linarith)) (by positivity) ?_
    nlinarith [mul_nonneg h3 h4]
  · have h4 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact div_nonneg (phiT_pos (by linarith)).le (sq_nonneg _)

/-- The partial fractions `∑_{k < n} 1 / ((k + 1)(n - k)) = 2 H_n / (n + 1)`. -/
lemma sum_partial_fractions (n : ℕ) :
    ∑ k ∈ range n, 1 / (((k : ℝ) + 1) * ((n : ℝ) - k)) = 2 * (harmonic n : ℝ) / (n + 1) := by
  have e1 : (harmonic n : ℝ) = ∑ k ∈ range n, 1 / ((k : ℝ) + 1) := by
    unfold harmonic; push_cast; exact sum_congr rfl fun k _ => by rw [one_div]
  have e2 : (harmonic n : ℝ) = ∑ k ∈ range n, 1 / ((n : ℝ) - k) := by
    rw [e1, ← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have : ((n - 1 - k : ℕ) : ℝ) = n - 1 - k := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; congr 1; ring
  have e3 : 2 * (harmonic n : ℝ) / (n + 1) = ∑ k ∈ range n, (1 / ((k : ℝ) + 1) + 1 / ((n : ℝ) - k)) / (n + 1) := by
    rw [← sum_div, sum_add_distrib, ← e1, ← e2]; ring
  rw [e3]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have h1 : (0 : ℝ) < (n : ℝ) - k := sub_pos.2 (by exact_mod_cast hk)
  have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  ring

end VolumeGap
