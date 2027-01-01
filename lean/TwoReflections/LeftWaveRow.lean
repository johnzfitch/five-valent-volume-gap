/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the growth of the moments on the grid, from the first moment.

If the larger one of the two numbers `J + m`, `n` is positive, `wave_tendsto` applies as it is; if it is negative, the moments are divided first by the
quotient `(2 T + 1)_k / k!`.
-/
import TwoReflections.LeftFirstRow

namespace TwoReflections.Left

open Complex Filter Topology PhaseRule PhaseRule.Series PhaseRule.Connection

variable {S : ℕ} {m dn k₀ u v : ℤ}

lemma fourGamma_swap (T K L : ℝ) (z : ℂ) : fourGamma T K L z = fourGamma T L K z := by
  rw [fourGamma, fourGamma, show (1 + T + K + L : ℂ) = 1 + T + L + K by ring, show (1 + T - K - L : ℂ) = 1 + T - L - K by ring,
    show (1 + T + K - L : ℂ) = 1 + T - L + K by ring, show (1 + T - K + L : ℂ) = 1 + T + L - K by ring]
  ring

/-- The quotient `(2 T + 1)_k / k!`. -/
noncomputable def quot (T : ℝ) (k : ℕ) : ℂ := (ascPochhammer ℂ k).eval (2 * T + 1 : ℂ) / (ascPochhammer ℂ k).eval 1

lemma quot_succ (T : ℝ) (k : ℕ) : (k + 1) * quot T (k + 1) = (2 * T + k + 1) * quot T k := by
  have h : (1 + k : ℂ) ≠ 0 := by exact_mod_cast (by omega : 1 + k ≠ 0)
  simp only [quot, ascPochhammer_succ_eval, mul_div_mul_comm]
  field_simp
  ring

lemma quot_ne {T : ℝ} (hT : 0 ≤ T) (k : ℕ) : quot T k ≠ 0 := by
  induction k with
  | zero => simp [quot]
  | succ k ih =>
    intro h
    have e := quot_succ T k
    rw [h, mul_zero] at e
    have h1 : (2 * T + k + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * T + k + 1 ≠ 0)
    exact mul_ne_zero h1 ih e.symm

/-- **The growth of the moments.** -/
theorem wave_row (hS : 0 < S) (hpar : (dn - S) % 2 = 0) (hm : m ≤ 0) (R : Row S m dn u v k₀) : ∃ C : ℂ, C ≠ 0 ∧ ∀ (p : ℝ) (g : Fun) (s : ℂ), (s = 1 ∨ s = -1) →
    IsLeft S m dn S (p * I) g → Tendsto (fun k : ℕ => moment s g (k₀ + k) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (u + 1 + s * (p * I))) atTop
      (𝓝 (C * moment s g k₀ * (Gamma (S / 2 - s * (p * I)) / (pairGamma (S / 2) (-|(u : ℝ)|) (S / 2 - s * (p * I)) * pairGamma (S / 2) (-|(v : ℝ)|) (S / 2 - s * (p * I)))))) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨gr1, gr2⟩ := R.grid hm
  have cu : (2 : ℂ) * u = S + 2 * m + dn := by exact_mod_cast R.hu
  have cv : (2 : ℂ) * v = S + 2 * m - dn := by exact_mod_cast R.hv
  set T : ℝ := (|(u : ℝ)| + |(v : ℝ)|) / 2 with hT
  have T0 : 0 ≤ T := by positivity
  have hTk : off S + k₀ = T := by
    have : ((|u| + |v| : ℤ) : ℂ) = ((|(u : ℝ)| + |(v : ℝ)| : ℝ) : ℂ) := by
      have h := congrArg (fun r : ℝ => (r : ℂ)) (show ((|u| + |v| : ℤ) : ℝ) = |(u : ℝ)| + |(v : ℝ)| by push_cast; ring)
      rw [← h]; exact (ofReal_intCast _).symm
    rw [snd_eq (S := S) R.hk, hT, this]; push_cast; rfl
  have hS2 : ((S / 2 : ℝ) : ℂ) = S / 2 := by push_cast; rfl
  have REC : ∀ (p : ℝ) (g : Fun) (s : ℂ), (s = 1 ∨ s = -1) → IsLeft S m dn S (p * I) g → ∀ k : ℕ,
      lower (S / 2) m (dn / 2) (T + k) * moment s g (k₀ + k - 1) + middle (S / 2) m (dn / 2) (T + k) * moment s g (k₀ + k) +
        upper (S / 2) m (dn / 2) (T + k) * moment s g (k₀ + (k + 1 : ℕ)) = (2 * ((S / 2 - s * (p * I)) / 2)) ^ 2 * moment s g (k₀ + k) := fun p g s hs hg k => by
    have := mom_rec (s := s) (k := k₀ + k) hpar hg hm (by rcases hs with rfl | rfl <;> norm_num) (by omega) (by omega)
    rw [show off S + ((k₀ + k : ℤ) : ℂ) = T + k by push_cast; rw [← hTk]; ring] at this
    rw [mul_div_cancel₀ _ two_ne_zero, show k₀ + ((k + 1 : ℕ) : ℤ) = k₀ + k + 1 by push_cast; ring]
    exact this
  have re : ∀ (p : ℝ) (s : ℂ), (s = 1 ∨ s = -1) → 0 < ((S / 2 - s * (p * I)) / 2 : ℂ).re := fun p s hs => by
    have : ((S / 2 - s * (p * I)) / 2 : ℂ) = ((S / 4 : ℝ) : ℂ) + ((-(if s = 1 then p else -p) / 2 : ℝ) : ℂ) * I := by
      rcases hs with rfl | rfl
      · rw [ite_eq_left rfl]; push_cast; ring
      · rw [ite_eq_right (by norm_num)]; push_cast; ring
    rw [this]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    positivity
  have pos : ∀ {a : ℝ}, 0 < a → Gamma (a : ℂ) ≠ 0 := fun ha => Gamma_ne_zero_of_re_pos (by simpa using ha)
  -- the other number, if the larger one is positive or negative
  rcases le_or_gt 0 u with hu | hu
  · set K : ℝ := u - T with hK
    have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
    have k1 : 1 + T + K = 1 + |(u : ℝ)| := by rw [hK, abs_of_nonneg hu']; ring
    have k2 : 1 + T - K = 1 + |(v : ℝ)| := by rw [hK, hT, abs_of_nonneg hu']; ring
    have hKT : ((T : ℂ) = dn / 2 ∧ (K : ℂ) = S / 2 + m) ∨ ((T : ℂ) = S / 2 + m ∧ (K : ℂ) = dn / 2) := by
      rw [hK, hT, abs_of_nonneg hu']
      rcases le_total 0 v with hv0 | hv0
      · right
        rw [abs_of_nonneg (by exact_mod_cast hv0 : (0 : ℝ) ≤ v)]
        push_cast
        constructor
        · linear_combination (cu + cv) / 4
        · linear_combination (cu - cv) / 4
      · left
        rw [abs_of_nonpos (by exact_mod_cast hv0 : (v : ℝ) ≤ 0)]
        push_cast
        constructor
        · linear_combination (cu - cv) / 4
        · linear_combination (cu + cv) / 4
    refine ⟨Gamma ((1 + T : ℝ) : ℂ) * Gamma ((1 + T + K : ℝ) : ℂ) * Gamma ((1 + T + S / 2 : ℝ) : ℂ),
      mul_ne_zero (mul_ne_zero (pos (by linarith)) (pos (by rw [k1]; positivity))) (pos (by positivity)), fun p g s hs hg => ?_⟩
    have W := wave_tendsto (T := T) (K := K) (L := S / 2) (z := (S / 2 - s * (p * I)) / 2) (S := fun k => moment s g (k₀ + k)) T0 (by rw [k1]; positivity) (by rw [k2]; positivity)
      (by positivity) (re p s hs) (fun k => by
        have E := REC p g s hs hg k
        rw [lower, middle, upper] at E
        push_cast at E ⊢
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0
          rw [ite_eq_left rfl]
          rcases hKT with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2] at E; rw [← E]; push_cast; ring
          · rw [← h1, ← h2] at E; rw [← E]; push_cast; ring
        · rw [ite_eq_right h0.ne', show k₀ + ((k - 1 : ℕ) : ℤ) = k₀ + k - 1 by omega]
          rcases hKT with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2] at E; rw [← E]; ring
          · rw [← h1, ← h2] at E; rw [← E]; ring)
    have g1 := fourGamma_eq T (S / 2) K (S / 2 - s * (p * I))
    rw [← fourGamma_swap, show T + K = |(u : ℝ)| by linarith, show T - K = |(v : ℝ)| by linarith] at g1
    rw [g1, mul_div_cancel₀ _ (two_ne_zero' ℂ)] at W
    refine ((congrArg (fun x => Tendsto _ atTop (𝓝 x)) ?_).mp W).congr fun k => ?_
    · push_cast; ring
    · congr 2
      rw [hK]; push_cast; ring
  · set K : ℝ := u + T with hK
    have hu' : (u : ℝ) ≤ 0 := by exact_mod_cast hu.le
    have k1 : 1 + T + K = 1 + |(v : ℝ)| := by rw [hK, hT, abs_of_nonpos hu']; ring
    have k2 : 1 + T - K = 1 + |(u : ℝ)| := by rw [hK, abs_of_nonpos hu']; ring
    have hKT : (-(T : ℂ) = dn / 2 ∧ (K : ℂ) = S / 2 + m) ∨ (-(T : ℂ) = S / 2 + m ∧ (K : ℂ) = dn / 2) := by
      rw [hK, hT, abs_of_nonpos hu']
      rcases le_total 0 v with hv0 | hv0
      · left
        rw [abs_of_nonneg (by exact_mod_cast hv0 : (0 : ℝ) ≤ v)]
        push_cast
        constructor
        · linear_combination (cu - cv) / 4
        · linear_combination (cu + cv) / 4
      · right
        rw [abs_of_nonpos (by exact_mod_cast hv0 : (v : ℝ) ≤ 0)]
        push_cast
        constructor
        · linear_combination (cu + cv) / 4
        · linear_combination (cu - cv) / 4
    have G1 : Gamma ((1 + 2 * T : ℝ) : ℂ) ≠ 0 := pos (by linarith)
    refine ⟨Gamma ((1 + T : ℝ) : ℂ) * Gamma ((1 + T + K : ℝ) : ℂ) * Gamma ((1 + T + S / 2 : ℝ) : ℂ) / Gamma ((1 + 2 * T : ℝ) : ℂ),
      div_ne_zero (mul_ne_zero (mul_ne_zero (pos (by linarith)) (pos (by rw [k1]; positivity))) (pos (by positivity))) G1, fun p g s hs hg => ?_⟩
    have W := wave_tendsto (T := T) (K := K) (L := S / 2) (z := (S / 2 - s * (p * I)) / 2) (S := fun k => moment s g (k₀ + k) / quot T k) T0 (by rw [k1]; positivity) (by rw [k2]; positivity)
      (by positivity) (re p s hs) (fun k => by
        have E := REC p g s hs hg k
        rw [lower, middle, upper] at E
        have q0 := quot_ne T0 k
        have q1 := quot_ne T0 (k + 1)
        have q2 := quot_succ T k
        have d : (2 * (T + k) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * (T + k) + 1 ≠ 0)
        have e2 : (2 * T + k + 1) * (moment s g (k₀ + (k + 1 : ℕ)) / quot T (k + 1)) = (k + 1) * moment s g (k₀ + (k + 1 : ℕ)) / quot T k := by
          field_simp
          linear_combination -moment s g (k₀ + (k + 1 : ℕ)) * q2
        have e1 : (if k = 0 then 0 else 2 * (k * (T + k - K) * (T + k - (S / 2 : ℝ))) / (2 * (T + k) + 1) * (moment s g (k₀ + (k - 1 : ℕ)) / quot T (k - 1)) : ℂ) =
            2 * ((T + k - S / 2) * (T + k + T) * (T + k - K)) / (2 * (T + k) + 1) * moment s g (k₀ + k - 1) / quot T k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · rw [ite_eq_left h0, R.below hg.support hm hu (by omega)]; simp
          · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            rw [ite_eq_right h0.ne', Nat.add_sub_cancel, show k₀ + ((j + 1 : ℕ) : ℤ) - 1 = k₀ + j by push_cast; ring]
            have q3 := quot_succ T j
            have q4 := quot_ne T0 j
            have e3 : ((j + 1 : ℕ) : ℂ) * (moment s g (k₀ + j) / quot T j) = (T + (j + 1 : ℕ) + T) * moment s g (k₀ + j) / quot T (j + 1) := by
              push_cast
              field_simp
              linear_combination moment s g (k₀ + j) * q3
            rw [hS2]
            linear_combination 2 * ((T + (j + 1 : ℕ) - K) * (T + (j + 1 : ℕ) - S / 2)) / (2 * (T + (j + 1 : ℕ)) + 1) * e3
        have e4 : 2 * ((2 * T + k + 1) * (T + k + 1 + K) * (T + k + 1 + (S / 2 : ℝ))) / (2 * (T + k) + 1) * (moment s g (k₀ + (k + 1 : ℕ)) / quot T (k + 1)) =
            2 * ((T + k + 1 + S / 2) * (T + k + 1 - T) * (T + k + 1 + K)) / (2 * (T + k) + 1) * moment s g (k₀ + (k + 1 : ℕ)) / quot T k := by
          rw [hS2]
          linear_combination 2 * ((T + k + 1 + K) * (T + k + 1 + S / 2)) / (2 * (T + k) + 1) * e2
        simp only
        rw [e1, e4, hS2]
        rcases hKT with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2] at E; linear_combination (1 / quot T k) * E
        · rw [← h1, ← h2] at E; linear_combination (1 / quot T k) * E)
    have g1 := fourGamma_eq T (S / 2) K (S / 2 - s * (p * I))
    rw [← fourGamma_swap, show T + K = |(v : ℝ)| by linarith, show T - K = |(u : ℝ)| by linarith] at g1
    have Q := tendsto_ratio (A := (2 * T + 1 : ℂ)) (C := 1) (fun n h => by
      have : ((1 + n : ℕ) : ℂ) = 0 := by push_cast; rw [h]; ring
      exact absurd (Nat.cast_eq_zero.1 this) (by omega))
    have quot0 : moment s g k₀ / quot T 0 = moment s g k₀ := by simp [quot]
    have X := W.mul Q
    simp only [Nat.cast_zero, add_zero] at X
    rw [quot0, g1, mul_div_cancel₀ _ (two_ne_zero' ℂ), Gamma_one] at X
    refine ((congrArg (fun x => Tendsto _ atTop (𝓝 x)) ?_).mp X).congr fun k => ?_
    · push_cast
      rw [show (2 * T + 1 : ℂ) = 1 + 2 * T by ring]
      ring
    · have hn : (((k : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (k : ℝ) + 1 ≠ 0)
      have q0 := quot_ne T0 k
      rw [PhaseRule.Series.ratio, ← quot, show (u + 1 + s * (p * I) : ℂ) = (1 + T + K + (S / 2 : ℝ) - (S / 2 - s * (p * I))) + (1 - (2 * T + 1)) by rw [hK]; push_cast; ring, cpow_add _ _ hn]
      field_simp

end TwoReflections.Left
