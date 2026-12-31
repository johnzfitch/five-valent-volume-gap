/-
"The Sharp Five-Valent Gap at Common Spin One Half", Lemma A.2 with its printed constants.
-/
import SharpHalfGap.LemmaCells
import SharpHalfGap.PhaseTail

namespace SharpHalfGap

open Finset MeasureTheory

variable {M : ℕ}

/-- `ω = π M / (2 p log M)`, `p = M + 1`. -/
noncomputable def finW (M : ℕ) : ℝ := Real.pi * M / (2 * ((M : ℝ) + 1) * Real.log M)

/-- `E_* = π/(2ω) - L`. -/
noncomputable def finE (M : ℕ) : ℝ := Real.pi / (2 * finW M) - lenL 1 M

/-- `A(x) = u_i - x` on `I_i`. -/
noncomputable def finA (M : ℕ) : ℝ → ℝ := cellFn (uF 1 M) M fun i x => uF 1 M (i + 1) - x

/-- `B_i = ∑_{j ≤ i} (1/(p - j) + 1/(p + j))`. -/
noncomputable def finBi (M i : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 i, (1 / (((M : ℝ) + 1) - j) + 1 / (((M : ℝ) + 1) + j))

/-- `B(x) = B_i` on `I_i`. -/
noncomputable def finB (M : ℕ) : ℝ → ℝ := cellFn (uF 1 M) M fun i _ => finBi M (i + 1)

lemma finBi_eq (M n : ℕ) : finBi M n = fD M n := by
  unfold finBi fD fB
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  push_cast; congr 2 <;> ring

/-! ### The sums -/

/-- The partial sums stay below `5 ζ(3)/3 = 2.0034…`, here with `50` exact terms. -/
lemma harmonic_sum_le' (hM : 50 ≤ M) :
    ∑ i ∈ range M, (hn (i + 1) / ((i : ℝ) + 1) ^ 2 - 1 / (3 * ((i : ℝ) + 1) ^ 3)) ≤ 2.0045 := by
  have h0 : ∑ i ∈ range 50, (hn (i + 1) / ((i : ℝ) + 1) ^ 2 - 1 / (3 * ((i : ℝ) + 1) ^ 3)) +
      (hn 50 + 1) / 50 ≤ 2.0045 := by
    have : ∑ i ∈ range 50, ((∑ j ∈ range (i + 1), 1 / ((j : ℚ) + 1)) / ((i : ℚ) + 1) ^ 2 -
        1 / (3 * ((i : ℚ) + 1) ^ 3)) + ((∑ j ∈ range 50, 1 / ((j : ℚ) + 1)) + 1) / 50 ≤ (20045 / 10000 : ℚ) := by
      decide +kernel
    have h := (Rat.cast_le (K := ℝ)).2 this
    push_cast at h
    refine le_trans (le_of_eq ?_) (h.trans (by norm_num))
    simp only [hn]
  suffices h : ∀ n : ℕ, ∑ i ∈ range (50 + n), (hn (i + 1) / ((i : ℝ) + 1) ^ 2 -
      1 / (3 * ((i : ℝ) + 1) ^ 3)) + (hn (50 + n) + 1) / ((50 + n : ℕ) : ℝ) ≤ 2.0045 by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hM
    have h1 := h n
    have h2 : 0 ≤ (hn (50 + n) + 1) / ((50 + n : ℕ) : ℝ) := by
      have := hn_pos (show 0 < 50 + n by omega)
      positivity
    linarith
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    refine le_trans ?_ ih
    rw [show 50 + (n + 1) = 50 + n + 1 by ring, sum_range_succ, hn_succ]
    generalize hk : 50 + n = k at *
    have hk0 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have hH := hn_pos (show 0 < k by omega)
    generalize hn k = H at *
    have e : 0 ≤ (H + 1) / (k : ℝ) - (H + 1 / ((k : ℝ) + 1) + 1) / ((k + 1 : ℕ) : ℝ) -
        (H + 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 := by
      push_cast
      rw [show (H + 1) / (k : ℝ) - (H + 1 / ((k : ℝ) + 1) + 1) / ((k : ℝ) + 1) -
        (H + 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 =
          (H * (k + 1) + 1) / (k * (k + 1) ^ 3) by field_simp; ring]
      positivity
    have e2 : 0 ≤ 1 / (3 * ((k : ℝ) + 1) ^ 3) := by positivity
    linarith

lemma sum_S1' (hM : 50 ≤ M) : ∑ i ∈ range M, (fU M (i + 1) * phMu 1 M i ^ 2 - phMu 1 M i ^ 3 / 3) ≤
    2.0045 := by
  refine (sum_le_sum fun i _ => ?_).trans (harmonic_sum_le' hM)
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

lemma fB_mul_fT' {i : ℕ} (hi : i < M) (hH : 4 ≤ hn M) : fB M i * fT M i ≤ 25 / 12 * hn M / (M + 1) := by
  have h0 := sub_pos' hi
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [fB_eq hi]
  rcases le_total (5 * ((i : ℝ) + 1)) (M + 1) with h | h
  · refine (mul_le_mul_of_nonneg_left fT_le_hn (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * ((M : ℝ) + 1) ^ 2 ≤ 25 / 12 * ((M - i) * (M + 2 + i)) := by nlinarith
    nlinarith
  · refine (mul_le_mul_of_nonneg_left (fT_le hi) (by positivity)).trans ?_
    have e : 2 * ((M : ℝ) + 1) / ((M - i) * (M + 2 + i)) * ((M - i) / (i + 1)) =
      2 * (M + 1) / ((M + 2 + i) * (i + 1)) := by field_simp
    rw [e]
    refine le_trans ?_ (show 25 / 12 * 4 / ((M : ℝ) + 1) ≤ 25 / 12 * hn M / (M + 1) by gcongr)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma sum_S4' (hH : 4 ≤ hn M) :
    ∑ i ∈ range M, fD M (i + 1) * (fT M (i + 1) * phMu 1 M i + phMu 1 M i ^ 2 / 2) ≤
    1.2021 + 25 / 6 * hn M ^ 2 / (M + 1) := by
  have h1 := (sum_log_le (T := fT M) (M := M) (fun i _ => fT_anti) (fT_last M)).2.trans zeta_three_le
  have h : ∀ i ∈ range M, fD M (i + 1) * (fT M (i + 1) * phMu 1 M i + phMu 1 M i ^ 2 / 2) ≤
      -Real.log (1 - Real.exp (-fT M i)) * ((fT M i ^ 2 - fT M (i + 1) ^ 2) / 2) +
        25 / 6 * hn M / (M + 1) * phMu 1 M i := fun i hi => by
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
    have h5 := mul_le_mul_of_nonneg_right (fB_mul_fT' hi hH) m.le
    have e2 : 25 / 6 * hn M / ((M : ℝ) + 1) * phMu 1 M i =
      2 * (25 / 12 * hn M / (M + 1) * phMu 1 M i) := by ring
    rw [e2]; linarith
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h6 : ∑ i ∈ range M, phMu 1 M i ≤ hn M := fU_le M M
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 25 / 6 * hn M / ((M : ℝ) + 1) by positivity)
  have e : 25 / 6 * hn M / ((M : ℝ) + 1) * hn M = 25 / 6 * hn M ^ 2 / (M + 1) := by ring
  linarith

/-- `H_M - log M` is within `0.0006` of Euler's constant. -/
lemma hn_sub_log' (hM : 1024 ≤ M) : 0.5767 ≤ hn M - Real.log M ∧ hn M - Real.log M ≤ 0.57771 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hq : 7.50917 ≤ hn 1024 ∧ hn 1024 ≤ 7.50918 := by
    have h1 : (750917 / 100000 : ℚ) ≤ ∑ j ∈ range 1024, 1 / ((j : ℚ) + 1) ∧
        ∑ j ∈ range 1024, 1 / ((j : ℚ) + 1) ≤ (750918 / 100000 : ℚ) := by decide +kernel
    have h2 := (Rat.cast_le (K := ℝ)).2 h1.1
    have h3 := (Rat.cast_le (K := ℝ)).2 h1.2
    push_cast at h2 h3
    unfold hn
    constructor
    · exact le_trans (by norm_num) h2
    · exact h3.trans (by norm_num)
  have h1024 : Real.log ((1024 : ℕ) : ℝ) = 10 * Real.log 2 := by
    rw [show ((1024 : ℕ) : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  constructor
  · have h := Real.strictMono_eulerMascheroniSeq.monotone (show 1023 ≤ M by omega)
    unfold Real.eulerMascheroniSeq at h
    rw [← hn_eq, ← hn_eq] at h
    have h1 : Real.log ((1023 : ℕ) + 1) = 10 * Real.log 2 := by
      rw [show ((1023 : ℕ) : ℝ) + 1 = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
    have h2 : hn 1024 = hn 1023 + 1 / ((1023 : ℕ) + 1) := hn_succ 1023
    have h3 : Real.log M ≤ Real.log ((M : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [h1] at h
    norm_num at h2
    linarith [hq.1]
  · have h := Real.strictAnti_eulerMascheroniSeq'.antitone hM
    unfold Real.eulerMascheroniSeq' at h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ← hn_eq, ← hn_eq, h1024] at h
    linarith [hq.2]

/-! ### The integrals -/

lemma uF_first_zero (M : ℕ) : uF 1 M 0 = 0 := by simp [uF]

lemma finA_cell {i : ℕ} (hi : i < M) {x : ℝ} (hx : x ∈ Set.Ioo (uF 1 M i) (uF 1 M (i + 1))) :
    finA M x = uF 1 M (i + 1) - x := cellFn_eq (uF_mono 1 M) hi hx

lemma finB_cell {i : ℕ} (hi : i < M) {x : ℝ} (hx : x ∈ Set.Ioo (uF 1 M i) (uF 1 M (i + 1))) :
    finB M x = fD M (i + 1) := (cellFn_eq (uF_mono 1 M) hi hx).trans (finBi_eq _ _)

/-- `D = A + B`. -/
theorem coefD_eq_add (M : ℕ) (x : ℝ) : coefD 1 M x = finA M x + finB M x := by
  unfold coefD finA finB cellFn
  rw [uF_first_zero, Set.Ioo_self, Set.indicator_empty, zero_add, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  by_cases hx : x ∈ Set.Ioo (uF 1 M i) (uF 1 M (i + 1))
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    dsimp only
    have e : ∑ j ∈ range (i + 1), phRho 1 M j = fU M (i + 1) + fD M (i + 1) := by
      rw [fD, fU, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => fRho_eq ?_
      have := mem_range.1 hj; omega
    rw [finBi_eq, uF_first, e]; ring
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, add_zero]

/-- The integral of a polynomial over a cell. -/
lemma cell_int (α β γ u m : ℝ) : ∫ x in u..u + m, (α + β * (u + m - x) + γ * (u + m - x) ^ 2) =
    α * m + β * (m ^ 2 / 2) + γ * (m ^ 3 / 3) := by
  have h : ∀ x ∈ Set.uIcc u (u + m), HasDerivAt
      (fun x => -(α * (u + m - x) + β * ((u + m - x) ^ 2 / 2) + γ * ((u + m - x) ^ 3 / 3)))
      (α + β * (u + m - x) + γ * (u + m - x) ^ 2) x := fun x _ => by
    have h1 : HasDerivAt (fun x => u + m - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub (u + m)
    refine (((h1.const_mul α).add (((h1.pow 2).div_const 2).const_mul β)).add
      (((h1.pow 3).div_const 3).const_mul γ)).neg.congr_deriv ?_
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Integrals over `(0, L)` of functions that are quadratic on every cell. -/
lemma quad_integral {g : ℝ → ℝ} {α β γ : ℕ → ℝ} (h : ∀ i < M, ∀ x ∈ Set.Ioo (uF 1 M i) (uF 1 M (i + 1)),
    g x = α i + β i * (uF 1 M (i + 1) - x) + γ i * (uF 1 M (i + 1) - x) ^ 2) :
    IntervalIntegrable g volume 0 (lenL 1 M) ∧ ∫ x in 0..lenL 1 M, g x =
      ∑ i ∈ range M, (α i * phMu 1 M i + β i * (phMu 1 M i ^ 2 / 2) + γ i * (phMu 1 M i ^ 3 / 3)) := by
  have h1 := cells_integral (uF_mono 1 M) (g := g) (m := 0) (n := M) (Nat.zero_le _)
    (G := fun i x => α i + β i * (uF 1 M (i + 1) - x) + γ i * (uF 1 M (i + 1) - x) ^ 2)
    (fun i _ _ => by fun_prop) fun i _ hi => h i hi
  rw [uF_first_zero] at h1
  refine ⟨h1.1, h1.2.trans ?_⟩
  rw [Nat.Ico_zero_eq_range]
  refine sum_congr rfl fun i _ => ?_
  rw [uF_succ]; exact cell_int _ _ _ _ _

/-- **Lemma A.2.** For `M ≥ 50000`, `ω = π M/(2 p log M)` and `E_* = π/(2ω) - L`. All integrals run over
`(0, L)`, and `y = L - x`. -/
theorem lemma_finite (hM : 50000 ≤ M) :
    (0.115 < finE M ∧ finE M < 0.117) ∧ finW M < 0.146 ∧ finW M ^ 2 * (2 + finE M * finBi M M) < 0.077 ∧
    2 * ∫ x in 0..lenL 1 M, finA M x ≤ 1.65 ∧
    ∫ x in 0..lenL 1 M, (2 * x * finA M x + finA M x ^ 2) < 2.005 ∧
    2 * ∫ x in 0..lenL 1 M, finA M x * finB M x < 0.002 ∧
    ∫ x in 0..lenL 1 M, finB M x < 1.66 ∧
    2 * ∫ x in 0..lenL 1 M, (lenL 1 M - x) * finB M x < 2.43 ∧
    ∀ x ∈ Set.Icc 0 (lenL 1 M), (lenL 1 M - x) * finB M x ≤ 2 := by
  have hM' : (50000 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hpi := Real.pi_pos
  obtain ⟨s, hs⟩ : ∃ s, s = Real.log M := ⟨_, rfl⟩
  have hs1 : 10.813 ≤ s := by
    rw [hs]; exact log_bounds.1.trans (Real.log_le_log (by norm_num) hM')
  have hs0 : 0 < s := by linarith
  have hsq := log_sq_le hM
  obtain ⟨a1, a2⟩ := hn_sub_log' (show 1024 ≤ M by omega)
  obtain ⟨b1, b2⟩ := tail_sum_bounds M
  have hH1 := hn_le (show 1 ≤ M by omega)
  rw [← hs] at hsq a1 a2 hH1
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i ∈ range M, 1 / ((M : ℝ) + 2 + i) := ⟨_, rfl⟩
  rw [← hQ] at b1 b2
  have hU : lenL 1 M = hn M - Q := by
    rw [lenL, uF_first, fU, hQ, hn, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => fMu_eq M i
  have hD : finBi M M = hn M + Q := by
    rw [finBi_eq, fD, hQ, ← sum_reflect_hn, ← sum_add_distrib]; rfl
  have hsM : 0 < s / M ∧ s / M ≤ 0.0003 := by
    refine ⟨by positivity, (div_le_iff₀ hM0).2 ?_⟩
    nlinarith
  have hM1 : 1 / ((M : ℝ) + 1) ≤ s / M := by
    rw [div_le_div_iff₀ (by positivity) hM0]; nlinarith
  have hw0 : 0 < finW M := by unfold finW; rw [← hs]; positivity
  have hE : finE M = s + s / M - (hn M - Q) := by
    unfold finE finW; rw [hU, ← hs]; field_simp
  have hE1 : 0.115 < finE M := by rw [hE]; linarith
  have hE2 : finE M < 0.117 := by rw [hE]; linarith
  have hw1 : finW M * s ≤ 1.5708 := by
    have : finW M * s = Real.pi / 2 * (M / (M + 1)) := by unfold finW; rw [← hs]; field_simp
    rw [this]
    have h2 : (M : ℝ) / (M + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := Real.pi_lt_d6
    nlinarith [div_nonneg hM0.le (show (0 : ℝ) ≤ M + 1 by positivity)]
  have hw2 : finW M ^ 2 * s ^ 2 ≤ 2.4675 := by
    have := pow_le_pow_left₀ (by positivity) hw1 2
    rw [mul_pow] at this; linarith
  have hw3 : finW M ^ 2 * s ≤ 0.228199 := by
    have h1 : finW M ^ 2 * s * 10.813 ≤ finW M ^ 2 * s * s := by gcongr
    nlinarith
  have hw4 : finW M ^ 2 ≤ 0.021105 := by
    have h1 : finW M ^ 2 * 10.813 ≤ finW M ^ 2 * s := by gcongr
    nlinarith
  have hH0 : 10.8 ≤ hn M := by linarith
  have c1 : hn M ^ 2 / ((M : ℝ) + 1) ≤ 0.002863 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by linarith) hH1 2
    linarith
  have c2 : hn M / ((M : ℝ) + 1) ≤ 0.000266 := by
    rw [div_le_iff₀ (by positivity)] at c1 ⊢
    nlinarith
  refine ⟨⟨hE1, hE2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · have h1 : finE M * finBi M M ≤ 0.117 * (1.2709 + s) := by
      rw [hD]; exact mul_le_mul hE2.le (by linarith) (by linarith) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (finW M))
    linarith
  · rw [(quad_integral (α := fun _ => 0) (β := fun _ => 1) (γ := fun _ => 0) fun i hi x hx => by
      rw [finA_cell hi hx]; ring).2]
    have h2 := sum_S2 M
    have e : 2 * ∑ i ∈ range M, (0 * phMu 1 M i + 1 * (phMu 1 M i ^ 2 / 2) + 0 * (phMu 1 M i ^ 3 / 3)) =
        ∑ i ∈ range M, phMu 1 M i ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e]; linarith
  · rw [(quad_integral (α := fun _ => 0) (β := fun i => 2 * uF 1 M (i + 1)) (γ := fun _ => -1)
      fun i hi x hx => by rw [finA_cell hi hx]; ring).2]
    have h2 := sum_S1' (show 50 ≤ M by omega)
    refine lt_of_le_of_lt (le_of_eq (sum_congr rfl fun i _ => ?_)) (h2.trans_lt (by norm_num))
    rw [uF_first]; ring
  · rw [(quad_integral (α := fun _ => 0) (β := fun i => fD M (i + 1)) (γ := fun _ => 0)
      fun i hi x hx => by rw [finA_cell hi hx, finB_cell hi hx]; ring).2]
    have h2 := sum_S3 M
    have e : 2 * ∑ i ∈ range M, (0 * phMu 1 M i + fD M (i + 1) * (phMu 1 M i ^ 2 / 2) +
        0 * (phMu 1 M i ^ 3 / 3)) = ∑ i ∈ range M, fD M (i + 1) * phMu 1 M i ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have e1 : 4 * hn M / ((M : ℝ) + 1) = 4 * (hn M / (M + 1)) := by ring
    rw [e]; linarith
  · rw [(quad_integral (α := fun i => fD M (i + 1)) (β := fun _ => 0) (γ := fun _ => 0)
      fun i hi x hx => by rw [finB_cell hi hx]; ring).2]
    have h2 := sum_S5 M
    have e1 : 8 * hn M / ((M : ℝ) + 1) = 8 * (hn M / (M + 1)) := by ring
    refine lt_of_le_of_lt (le_of_eq (sum_congr rfl fun i _ => ?_)) (h2.trans_lt (by linarith))
    ring
  · rw [(quad_integral (α := fun i => fD M (i + 1) * fT M (i + 1)) (β := fun i => fD M (i + 1))
      (γ := fun _ => 0) fun i hi x hx => by
        rw [finB_cell hi hx, lenL, fT, uF_first, uF_first]; ring).2]
    have h2 := sum_S4' (show 4 ≤ hn M by linarith)
    have e : ∑ i ∈ range M, (fD M (i + 1) * fT M (i + 1) * phMu 1 M i + fD M (i + 1) * (phMu 1 M i ^ 2 / 2) +
        0 * (phMu 1 M i ^ 3 / 3)) =
        ∑ i ∈ range M, fD M (i + 1) * (fT M (i + 1) * phMu 1 M i + phMu 1 M i ^ 2 / 2) :=
      sum_congr rfl fun i _ => by ring
    have e1 : 25 / 6 * hn M ^ 2 / ((M : ℝ) + 1) = 25 / 6 * (hn M ^ 2 / (M + 1)) := by ring
    rw [e]; linarith
  · rintro x ⟨h1, h2⟩
    rcases exists_cell (v := uF 1 M) (Nat.zero_le M) (by rwa [uF_first_zero]) h2 with ⟨i, -, hi, hx⟩ | ⟨i, -, -, hx⟩
    · rw [finB_cell hi hx]
      have h3 := fD_mul_fT_le hi
      have h4 := fD_nonneg (M := M) (n := i + 1) hi
      have h5 : lenL 1 M - x ≤ fT M i := by
        have := hx.1
        rw [lenL, fT, uF_first]; rw [uF_first] at this; linarith
      calc _ ≤ fT M i * fD M (i + 1) := mul_le_mul_of_nonneg_right h5 h4
        _ ≤ 2 := by linarith
    · have : finB M x = 0 := cellFn_zero fun j _ hj => by
        rw [hx] at hj
        have a := (uF_strictMono 1 M).lt_iff_lt.1 hj.1
        have b := (uF_strictMono 1 M).lt_iff_lt.1 hj.2
        omega
      rw [this]; norm_num

end SharpHalfGap
