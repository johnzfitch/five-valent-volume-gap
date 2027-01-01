/-
"Two Reflections at Fixed Common Spin", the left problem: the moments of a regular joint eigenfunction, solved.

`moment_eq` is the three-term equation of the moments of a joint eigenfunction, `wave_solve` solves it from the first row on, `wave_tendsto` gives
the amplitude of the growing wave. The limit is symmetric in the two numbers `K`, `L`.
-/
import TwoReflections.LeftMoment
import TwoReflections.LeftConv

namespace TwoReflections.Left

open Complex Filter Topology PhaseRule PhaseRule.Series PhaseRule.Connection

/-- The moments of a joint eigenfunction satisfy the three-term equation with the eigenvalue `(r - s x)²`. -/
theorem moment_eq {β J m n r x s : ℂ} {g : Fun} {k : ℤ} (hs : s * s = 1) (hg : RowFinite g) (t0 : 2 * (β + k) + 1 ≠ 0)
    (hC : ∀ i, opC β J m n g i k = (r ^ 2 + x ^ 2) * g i k) (hM : ∀ i, opM β J m n g i k = 2 * r * x * g i k) :
    lower J m n (β + k) * moment s g (k - 1) + middle J m n (β + k) * moment s g k + upper J m n (β + k) * moment s g (k + 1) =
      (r - s * x) ^ 2 * moment s g k := by
  rw [← moment_three hs hg t0, moment, moment, ← smul_eq_mul ((r - s * x) ^ 2), smul_finsum]
  refine finsum_congr fun i => ?_
  rw [hC, hM, smul_eq_mul]
  linear_combination -(s ^ (i + k) * (2 * i + 1) * x ^ 2 * g i k) * hs

/-- The three-term equation in the rows `t = T + k`, `k ≥ 0`, with nothing below the first row. -/
def ThreeTerm (T K L z : ℂ) (S : ℕ → ℂ) : Prop := ∀ k : ℕ,
  (if k = 0 then 0 else 2 * (k * (T + k - K) * (T + k - L)) / (2 * (T + k) + 1) * S (k - 1)) +
    (T ^ 2 + K ^ 2 + L ^ 2 - 2 * (T + k) * (T + k + 1) - 1) * S k +
    2 * ((2 * T + k + 1) * (T + k + 1 + K) * (T + k + 1 + L)) / (2 * (T + k) + 1) * S (k + 1) = (2 * z) ^ 2 * S k

/-- The factor between the solution and the convolution. -/
noncomputable def fac (T K L : ℂ) (k : ℕ) : ℂ :=
  (ascPochhammer ℂ k).eval (1 + T - K) / (ascPochhammer ℂ k).eval (1 + T + L) * ((ascPochhammer ℂ k).eval 1 / (ascPochhammer ℂ k).eval (1 + T))

lemma fac_succ (T K L : ℂ) (k : ℕ) : fac T K L (k + 1) = (1 + T - K + k) / (1 + T + L + k) * ((1 + k) / (1 + T + k)) * fac T K L k := by
  simp only [fac, ascPochhammer_succ_eval, mul_div_mul_comm]
  ring

theorem wave_solve {T K L : ℝ} {z : ℂ} {S : ℕ → ℂ} (hT : 0 ≤ T) (hK : 0 < 1 + T + K) (hK' : 0 < 1 + T - K) (hL : 0 < 1 + T + L)
    (h : ThreeTerm T K L z S) (k : ℕ) : S k = S 0 * (fac T K L k * conv T K L z k) := by
  have cast_ne : ∀ {a : ℝ} {b : ℂ}, 0 < a → (a : ℂ) = b → b ≠ 0 := fun ha e => by rw [← e]; exact_mod_cast ha.ne'
  have he : ∀ n : ℕ, (1 + T + K + n : ℂ) ≠ 0 := fun n => cast_ne (by positivity : 0 < 1 + T + K + n) (by push_cast; ring)
  have hf : ∀ n : ℕ, (1 + T - K + n : ℂ) ≠ 0 := fun n => cast_ne (by positivity : 0 < 1 + T - K + n) (by push_cast; ring)
  have hl : ∀ n : ℕ, (1 + T + L + n : ℂ) ≠ 0 := fun n => cast_ne (by positivity : 0 < 1 + T + L + n) (by push_cast; ring)
  have ht : ∀ n : ℕ, (1 + T + n : ℂ) ≠ 0 := fun n => cast_ne (by positivity : 0 < 1 + T + n) (by push_cast; ring)
  have h2 : ∀ n : ℕ, (2 * (T + n) + 1 : ℂ) ≠ 0 := fun n => cast_ne (by positivity : 0 < 2 * (T + n) + 1) (by push_cast; ring)
  have h3 : ∀ n : ℕ, (2 * T + n + 1 : ℂ) ≠ 0 := fun n => cast_ne (by positivity : 0 < 2 * T + n + 1) (by push_cast; ring)
  have f0 : fac T K L 0 = 1 := by simp [fac]
  -- one step
  have step : ∀ k : ℕ, S k = S 0 * (fac T K L k * conv T K L z k) → (k ≠ 0 → S (k - 1) = S 0 * (fac T K L (k - 1) * conv T K L z (k - 1))) →
      S (k + 1) = S 0 * (fac T K L (k + 1) * conv T K L z (k + 1)) := fun k h0 h1 => by
    have R := conv_rec (L := (L : ℂ)) z he hf k
    have E := h k
    have hU : (2 * ((2 * T + k + 1) * (T + k + 1 + K) * (T + k + 1 + L)) / (2 * (T + k) + 1) : ℂ) ≠ 0 := by
      refine div_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero (h3 k) ?_) ?_)) (h2 k)
      · convert he k using 1; ring
      · convert hl k using 1; ring
    refine mul_left_cancel₀ hU ?_
    have hup : 2 * ((2 * T + k + 1) * (T + k + 1 + K) * (T + k + 1 + L)) / (2 * (T + k) + 1) * fac T K L (k + 1) =
        recUp T K k / ((1 + T + k) * (2 * (T + k) + 1)) * fac T K L k := by
      have a1 := hl k
      have a2 := ht k
      have a3 := h2 k
      rw [fac_succ, recUp]
      field_simp
      ring
    have hmid : (T ^ 2 + K ^ 2 + L ^ 2 - 2 * (T + k) * (T + k + 1) - 1 - (2 * z) ^ 2 : ℂ) = recMid T K L z k / ((1 + T + k) * (2 * (T + k) + 1)) := by
      rw [recMid, eq_div_iff (mul_ne_zero (ht k) (h2 k))]
      ring
    have hdown : (if k = 0 then 0 else 2 * (k * (T + k - K) * (T + k - L)) / (2 * (T + k) + 1) * S (k - 1)) =
        S 0 * fac T K L k / ((1 + T + k) * (2 * (T + k) + 1)) * (if k = 0 then 0 else recDown T L k * conv T K L z (k - 1)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        rw [ite_eq_right hk.ne', ite_eq_right hk.ne', h1 hk.ne', Nat.add_sub_cancel, fac_succ, recDown]
        have a1 := hl i
        have a2 := ht i
        have a3 := h2 (i + 1)
        have a4 := ht (i + 1)
        push_cast at a3 a4 ⊢
        field_simp
        ring
    rw [hdown] at E
    have a5 : ((1 + T + k) * (2 * (T + k) + 1) : ℂ) ≠ 0 := mul_ne_zero (ht k) (h2 k)
    have R' : recUp T K k / ((1 + T + k) * (2 * (T + k) + 1)) * conv T K L z (k + 1) +
        recMid T K L z k / ((1 + T + k) * (2 * (T + k) + 1)) * conv T K L z k +
        (if k = 0 then 0 else recDown T L k * conv T K L z (k - 1)) / ((1 + T + k) * (2 * (T + k) + 1)) = 0 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, R, zero_div]
    rw [← hmid] at R'
    rw [h0] at E
    linear_combination E - S 0 * conv T K L z (k + 1) * hup - S 0 * fac T K L k * R'
  have main : ∀ k : ℕ, S k = S 0 * (fac T K L k * conv T K L z k) ∧ S (k + 1) = S 0 * (fac T K L (k + 1) * conv T K L z (k + 1)) := fun k => by
    induction k with
    | zero =>
      have h0 : S 0 = S 0 * (fac T K L 0 * conv T K L z 0) := by rw [f0, conv_zero]; ring
      exact ⟨h0, step 0 h0 fun h => absurd rfl h⟩
    | succ k ih => exact ⟨ih.2, step (k + 1) ih.2 fun _ => ih.1⟩
  exact (main k).1

/-- **The growing wave of the moments.** -/
theorem wave_tendsto {T K L : ℝ} {z : ℂ} {S : ℕ → ℂ} (hT : 0 ≤ T) (hK : 0 < 1 + T + K) (hK' : 0 < 1 + T - K) (hL : 0 < 1 + T + L)
    (hz : 0 < z.re) (h : ThreeTerm T K L z S) :
    Tendsto (fun k : ℕ => S k * ((k + 1 : ℝ) : ℂ) ^ (1 + T + K + L - 2 * z)) atTop
      (𝓝 (S 0 * (Gamma (1 + T) * Gamma (1 + T + K) * Gamma (1 + T + L) * Gamma (2 * z) / fourGamma T K L z))) := by
  have c1 : ((1 + T + L : ℝ) : ℂ) = 1 + T + L := by push_cast; ring
  have c2 : ((1 + T : ℝ) : ℂ) = 1 + T := by push_cast; ring
  have c3 : ((1 + T - K : ℝ) : ℂ) = 1 + T - K := by push_cast; ring
  have l1 := tendsto_ratio (A := 1 + T - K) (ne_neg_of_pos hL)
  have l2 := tendsto_ratio (A := 1) (ne_neg_of_pos (by linarith : 0 < 1 + T))
  have l3 := conv_tendsto (L : ℂ) hK hK' hz
  rw [c1] at l1
  rw [c2, Gamma_one] at l2
  have hG : Gamma (1 + T - K : ℂ) ≠ 0 := by rw [← c3]; exact Gamma_ne_zero (ne_neg_of_pos hK')
  have l4 := ((l1.mul l2).mul l3).const_mul (S 0)
  refine ((congrArg (fun x => Tendsto _ atTop (𝓝 x)) ?_).mp l4).congr fun k => ?_
  · field_simp
  · have hn : ((k + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    rw [wave_solve hT hK hK' hL h k, fac, PhaseRule.Series.ratio, PhaseRule.Series.ratio,
      show (1 + T + K + L - 2 * z : ℂ) = (1 + T + L - (1 + T - K)) + ((1 + T) - 1) + (1 - 2 * z) by ring, cpow_add _ _ hn, cpow_add _ _ hn]
    ring

end TwoReflections.Left
