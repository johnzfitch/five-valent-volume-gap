/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section A.3, the conclusion: for `M ≥ 50000` the
first family has no zero up to `ω = π M / (2 p log M)`.
-/
import SharpHalfGap.PhaseFirst
import Mathlib.NumberTheory.Harmonic.Bounds

namespace SharpHalfGap

open Finset

variable {M : ℕ}

/-- **The angle bound.** If the total of the corrections is less than the spare length `E`, there is no
zero up to `w`. -/
lemma no_zero_of_sums {w E K : ℝ} (hw : 0 < w) (hE : 0 ≤ E) (hL : w * (fU M M + E) = Real.pi / 2)
    (hK : 2 + E * fD M M ≤ K)
    (h : w ^ 2 * (2.0061 + E * 1.645 + 4 * hn M / (M + 1) + (2 + w ^ 2 * K) *
      (1.2021 + 16 / 3 * hn M ^ 2 / (M + 1) + E * (1.645 + 8 * hn M / (M + 1)))) < E)
    (hM : 30 ≤ M) {v : ℝ} (hv : 0 < v) (hvw : v ≤ w) : 0 < sZ (phRho 1 M) (phMu 1 M) v M := by
  have hK0 : 0 ≤ K := le_trans (by have := fD_nonneg (le_refl M); positivity) hK
  set c := 2 + w ^ 2 * K with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨I, hI⟩ : ∃ I : ℕ → ℝ, I = fun j =>
    cellInc E c (fU M (j + 1)) (phMu 1 M j) (fD M (j + 1)) (fT M (j + 1)) := ⟨_, rfl⟩
  have hInn : ∀ j < M, 0 ≤ I j := fun j hj => by
    have m := phMu_pos 1 M j
    have d := fD_nonneg (M := M) (n := j + 1) hj
    have t := fT_nonneg (M := M) (n := j + 1) hj
    have u : phMu 1 M j ≤ fU M (j + 1) := by rw [fU_succ]; linarith [fU_nonneg M j]
    have : 0 ≤ (fU M (j + 1) + E) * phMu 1 M j ^ 2 - phMu 1 M j ^ 3 / 3 := by
      have := mul_le_mul_of_nonneg_right u (sq_nonneg (phMu 1 M j))
      have h3 : 0 < phMu 1 M j ^ 3 := by positivity
      nlinarith [mul_nonneg hE (sq_nonneg (phMu 1 M j))]
    have h2 : 0 ≤ fD M (j + 1) * phMu 1 M j ^ 2 + c * fD M (j + 1) *
      ((fT M (j + 1) + E) * phMu 1 M j + phMu 1 M j ^ 2 / 2) := by positivity
    rw [hI]; unfold cellInc; linarith
  have htot : w ^ 2 * ∑ j ∈ range M, I j < E := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (sq_nonneg w)) h
    have e : ∑ j ∈ range M, I j =
        ∑ i ∈ range M, (fU M (i + 1) * phMu 1 M i ^ 2 - phMu 1 M i ^ 3 / 3) +
        E * ∑ i ∈ range M, phMu 1 M i ^ 2 + ∑ i ∈ range M, fD M (i + 1) * phMu 1 M i ^ 2 +
        c * (∑ i ∈ range M, fD M (i + 1) * (fT M (i + 1) * phMu 1 M i + phMu 1 M i ^ 2 / 2) +
          E * ∑ i ∈ range M, fD M (i + 1) * phMu 1 M i) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hI]; unfold cellInc; ring
    rw [e]
    have := sum_S1 hM
    have := sum_S2 M
    have := sum_S3 M
    have := sum_S4 M
    have := sum_S5 M
    gcongr
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun i => w * fU M i + w ^ 3 * ∑ j ∈ range i, I j := ⟨_, rfl⟩
  have hbs : ∀ i, b (i + 1) = b i + w * phMu 1 M i + w ^ 3 * cellInc E (2 + w ^ 2 * K)
      (fU M i + phMu 1 M i) (phMu 1 M i) (fD M (i + 1)) (fT M (i + 1)) := fun i => by
    rw [hb]; dsimp only; rw [sum_range_succ, fU_succ, hI]; dsimp only; rw [fU_succ]; ring
  have hsum : ∀ i ≤ M, 0 ≤ ∑ j ∈ range i, I j ∧ w ^ 2 * ∑ j ∈ range i, I j < E := fun i hi =>
    ⟨sum_nonneg fun j hj => hInn j (by have := mem_range.1 hj; omega),
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 hi) fun j hj _ => hInn j (mem_range.1 hj)) (sq_nonneg w)) htot⟩
  have hup : ∀ i ≤ M, b i < w * (fU M i + E) := fun i hi => by
    have := mul_lt_mul_of_pos_left (hsum i hi).2 hw
    rw [hb]; dsimp only; linarith
  refine pos_of_barrier (T := fun i => Real.tan (b i) + w * fD M i) (fun i hi => phRho_pos hi)
    (fun i _ => phMu_pos _ _ _) (by simp [hb, fD, fU]) (fun i hi => ?_) hv hvw
  have t := fT_nonneg (M := M) (n := i + 1) hi
  have hDpos : 0 < fD M (i + 1) := by
    rw [fD_succ]; linarith [fB_pos hi, fD_nonneg (M := M) (n := i) hi.le]
  have hcell := cell_barrier (w := w) (m := phMu 1 M i) (B := fD M (i + 1)) (E := E) (x := fU M i)
    (y := fT M (i + 1)) (K := K) (b := b i) hw (phMu_pos _ _ _).le hDpos hE (fU_nonneg _ _) t
    (by
      have h1 := fD_mul_fT_le hi
      have h2 : fD M (i + 1) ≤ fD M M := sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 hi) fun j hj _ => (fB_pos (mem_range.1 hj)).le
      have h3 := mul_le_mul_of_nonneg_left h2 hE
      rw [fT_succ M i] at h1
      linarith)
    (by rw [← hL, fT, fU_succ]; ring)
    (by
      have := mul_nonneg (pow_pos hw 3).le (hsum i hi.le).1
      rw [hb]; dsimp only; linarith)
    (by
      rw [← hbs, ← fU_succ]; exact (hup (i + 1) hi).le)
    (by
      rw [← hbs, ← hL]
      refine (hup (i + 1) hi).trans_le (mul_le_mul_of_nonneg_left ?_ hw.le)
      rw [fT] at t; linarith)
  rw [← hbs] at hcell
  have e : Real.tan (b i) + w * fD M i + w * phRho 1 M i =
      Real.tan (b i) + w * (fD M (i + 1) + phMu 1 M i) := by
    rw [fRho_eq hi, fD_succ]; ring
  rw [e]
  exact hcell

/-! ### The numbers -/

lemma log_bounds : 10.813 ≤ Real.log 50000 ∧ Real.log 50000 ≤ 10.96 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have e : 5 * Real.log 50000 = Real.log (50000 ^ 5) := by rw [Real.log_pow]; norm_num
  have h3 : Real.log (2 ^ 78) ≤ Real.log (50000 ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
  have h4 : Real.log (50000 ^ 5) ≤ Real.log (2 ^ 79) := Real.log_le_log (by norm_num) (by norm_num)
  rw [← e, Real.log_pow] at h3
  rw [← e, Real.log_pow] at h4
  push_cast at h3 h4
  constructor <;> linarith

/-- `(1 + log M)² ≤ 0.002863 M`. -/
lemma log_sq_le (hM : 50000 ≤ M) : (1 + Real.log M) ^ 2 ≤ 0.002863 * M := by
  have hM' : (50000 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  obtain ⟨-, h2⟩ := log_bounds
  have hs0 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  obtain ⟨x, hx⟩ : ∃ x, x = √((M : ℝ) / 50000) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_sqrt.2 (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hx2 : x ^ 2 = M / 50000 := by rw [hx]; exact Real.sq_sqrt (by positivity)
  have h3 : Real.log M = Real.log 50000 + 2 * Real.log x := by
    have : 2 * Real.log x = Real.log (x ^ 2) := by rw [Real.log_pow]; norm_num
    rw [this, hx2, ← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
  have h4 := Real.log_le_sub_one_of_pos (show 0 < x by linarith)
  have h5 : 1 + Real.log M ≤ 11.96 * x := by rw [h3]; linarith
  have h6 := pow_le_pow_left₀ (by linarith) h5 2
  rw [mul_pow, hx2] at h6
  linarith

lemma hn_le (hM : 1 ≤ M) : hn M ≤ 1 + Real.log M := by
  rw [hn_eq]; exact harmonic_le_one_add_log M

lemma tail_sum_bounds (M : ℕ) : Real.log 2 - 1 / (M + 1) ≤ ∑ i ∈ range M, 1 / ((M : ℝ) + 2 + i) ∧
    ∑ i ∈ range M, 1 / ((M : ℝ) + 2 + i) ≤ Real.log 2 := by
  constructor
  · have h : ∀ i ∈ range M, Real.log ((M : ℝ) + 2 + (i + 1 : ℕ)) - Real.log ((M : ℝ) + 2 + i) ≤
        1 / ((M : ℝ) + 2 + i) := fun i _ => by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      push_cast; field_simp; ring
    refine le_trans ?_ (sum_le_sum h)
    rw [sum_range_sub (fun i : ℕ => Real.log ((M : ℝ) + 2 + i)), Nat.cast_zero, add_zero]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((M : ℝ) + 2) / (M + 1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 : Real.log ((M : ℝ) + 2 + M) = Real.log 2 + Real.log (M + 1) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h3 : ((M : ℝ) + 2) / (M + 1) - 1 = 1 / (M + 1) := by field_simp; ring
    rw [h2]; linarith
  · have h : ∀ i ∈ range M, 1 / ((M : ℝ) + 2 + i) ≤
        Real.log ((M : ℝ) + 1 + (i + 1 : ℕ)) - Real.log ((M : ℝ) + 1 + i) := fun i _ => by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
      push_cast; field_simp; ring
    refine (sum_le_sum h).trans ?_
    rw [sum_range_sub (fun i : ℕ => Real.log ((M : ℝ) + 1 + i)), Nat.cast_zero, add_zero,
      ← Real.log_div (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]; linarith

lemma hn_sub_log (hM : 128 ≤ M) : 0.5455 ≤ hn M - Real.log M ∧ hn M - Real.log M ≤ 0.58114 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor
  · have h := Real.strictMono_eulerMascheroniSeq.monotone (show 15 ≤ M by omega)
    unfold Real.eulerMascheroniSeq at h
    rw [← hn_eq, ← hn_eq] at h
    have h1 : Real.log ((15 : ℕ) + 1) = 4 * Real.log 2 := by
      rw [show ((15 : ℕ) : ℝ) + 1 = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have h2 : (3.3182 : ℝ) ≤ hn 15 := by norm_num [hn, sum_range_succ]
    have h3 : Real.log M ≤ Real.log ((M : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [h1] at h
    linarith
  · have h := Real.strictAnti_eulerMascheroniSeq'.antitone hM
    unfold Real.eulerMascheroniSeq' at h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ← hn_eq, ← hn_eq] at h
    have h1 : Real.log ((128 : ℕ) : ℝ) = 7 * Real.log 2 := by
      rw [show ((128 : ℕ) : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
    have h2 : hn 128 ≤ 5.43315 := by
      have : ∑ j ∈ range 128, 1 / ((j : ℚ) + 1) ≤ (543315 / 100000 : ℚ) := by decide +kernel
      have h := (Rat.cast_le (K := ℝ)).2 this
      push_cast at h
      exact le_trans (le_of_eq rfl) (h.trans (by norm_num))
    rw [h1] at h
    linarith

set_option maxHeartbeats 800000 in
/-- **Section A.3.** No zero up to `π M / (2 p log M)` for `M ≥ 50000`. -/
theorem no_zero_tail (hM : 50000 ≤ M) {v : ℝ} (hv : 0 < v)
    (hvw : v ≤ Real.pi * M / (2 * (M + 1) * Real.log M)) :
    0 < sZ (phRho 1 M) (phMu 1 M) v M := by
  have hM' : (50000 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hpi := Real.pi_pos
  obtain ⟨s, hs⟩ : ∃ s, s = Real.log M := ⟨_, rfl⟩
  have hs1 : 10.813 ≤ s := by
    rw [hs]; exact log_bounds.1.trans (Real.log_le_log (by norm_num) hM')
  have hs0 : 0 < s := by linarith
  have hsq := log_sq_le hM
  obtain ⟨a1, a2⟩ := hn_sub_log (show 128 ≤ M by omega)
  obtain ⟨b1, b2⟩ := tail_sum_bounds M
  have hH1 := hn_le (show 1 ≤ M by omega)
  rw [← hs] at hvw hsq a1 a2 hH1
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i ∈ range M, 1 / ((M : ℝ) + 2 + i) := ⟨_, rfl⟩
  rw [← hQ] at b1 b2
  have hU : fU M M = hn M - Q := by
    rw [fU, hQ, hn, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => fMu_eq M i
  have hD : fD M M = hn M + Q := by
    rw [fD, hQ, ← sum_reflect_hn, ← sum_add_distrib]; rfl
  obtain ⟨H, hHd⟩ : ∃ H, H = hn M := ⟨_, rfl⟩
  rw [← hHd] at a1 a2 hH1 hU hD
  have hsM : 0 < s / M ∧ s / M ≤ 0.0003 := by
    refine ⟨by positivity, (div_le_iff₀ hM0).2 ?_⟩
    nlinarith
  have hM1 : 1 / ((M : ℝ) + 1) ≤ s / M := by
    rw [div_le_div_iff₀ (by positivity) hM0]; nlinarith
  obtain ⟨E, hE⟩ : ∃ E, E = s + s / M - (H - Q) := ⟨_, rfl⟩
  have hE1 : 0.112 ≤ E := by rw [hE]; linarith
  have hE2 : E ≤ 0.149 := by rw [hE]; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = Real.pi * M / (2 * (M + 1) * s) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hL : w * (fU M M + E) = Real.pi / 2 := by
    rw [hU, hE, hw]; field_simp; ring
  have hw1 : w * s ≤ 1.5708 := by
    have : w * s = Real.pi / 2 * (M / (M + 1)) := by rw [hw]; field_simp
    rw [this]
    have h2 : (M : ℝ) / (M + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := Real.pi_lt_d6
    nlinarith [div_nonneg hM0.le (show (0 : ℝ) ≤ M + 1 by positivity)]
  have hw2 : w ^ 2 * s ^ 2 ≤ 2.4675 := by
    have := pow_le_pow_left₀ (by positivity) hw1 2
    rw [mul_pow] at this; linarith
  have hw3 : w ^ 2 * s ≤ 0.228199 := by
    have h1 : w ^ 2 * s * 10.813 ≤ w ^ 2 * s * s := by gcongr
    nlinarith
  have hw4 : w ^ 2 ≤ 0.021105 := by
    have h1 : w ^ 2 * 10.813 ≤ w ^ 2 * s := by gcongr
    nlinarith
  have hH0 : 10.8 ≤ H := by linarith
  -- the small terms
  have c1 : H ^ 2 / ((M : ℝ) + 1) ≤ 0.002863 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by linarith) hH1 2
    linarith
  have c2 : H / ((M : ℝ) + 1) ≤ 0.000266 := by
    rw [div_le_iff₀ (by positivity)] at c1 ⊢
    nlinarith
  have c20 : 0 ≤ H / ((M : ℝ) + 1) := by positivity
  refine no_zero_of_sums (E := E) (K := 2 + E * fD M M) hw0 (by linarith) hL le_rfl ?_ (by omega) hv
    (hw ▸ hvw)
  have hK : w ^ 2 * (2 + E * fD M M) ≤ 0.0817 := by
    have h1 : E * fD M M ≤ 0.149 * (1.7 + s) := by
      rw [hD]; exact mul_le_mul hE2 (by linarith) (by linarith) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg w)
    linarith
  rw [← hHd]
  have e1 : 4 * H / ((M : ℝ) + 1) = 4 * (H / (M + 1)) := by ring
  have e2 : 16 / 3 * H ^ 2 / ((M : ℝ) + 1) = 16 / 3 * (H ^ 2 / (M + 1)) := by ring
  have e3 : 8 * H / ((M : ℝ) + 1) = 8 * (H / (M + 1)) := by ring
  rw [e1, e2, e3]
  have f1 : E * (1.645 + 8 * (H / ((M : ℝ) + 1))) ≤ E * 1.6472 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have f2 : (2 + w ^ 2 * (2 + E * fD M M)) * (1.2021 + 16 / 3 * (H ^ 2 / ((M : ℝ) + 1)) +
      E * (1.645 + 8 * (H / (M + 1)))) ≤ 2.0817 * (1.2174 + E * 1.6472) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  calc _ ≤ w ^ 2 * (2.0072 + E * 1.645 + 2.0817 * (1.2174 + E * 1.6472)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w); linarith
    _ ≤ 0.021105 * (2.0072 + E * 1.645 + 2.0817 * (1.2174 + E * 1.6472)) :=
        mul_le_mul_of_nonneg_right hw4 (by positivity)
    _ < E := by linarith

end SharpHalfGap
