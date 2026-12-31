/-
"Square-root growth for four outer spins of bounded diameter", Section 2: the size of the regular homogeneous solutions,
and the comparison of the variations of two conjugate arrays.
-/
import SquareRootGrowth.DiamFirstBasis

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

/-! ### Conjugate arrays have comparable variations -/

lemma Lad.dstep {P : ℕ} {V U : ℕ → ℝ[X]} (hU : Lad P V U) {p : ℕ} (hp : P ≤ p) :
    nrm (V (p + 1) - X * V (p - 1)) = (2 * p + 1) * nrm ((1 - X) * U p) := by
  rw [← hU p hp, nrm_C_mul, abs_of_nonneg (by positivity)]

lemma Lad.conv' {m P : ℕ} {V U : ℕ → ℝ[X]} (hV : Sol (m + 1) P V) (hU : Lad P V U) {p : ℕ} (hp : P + 1 ≤ p) :
    C (2 * (p : ℝ) + 1) * ((1 - X) * V p) = C (4 * (((p : ℝ) - m) * (p - m + 1))) * (U (p + 1) - X * U (p - 1)) -
      C (8 * (m : ℝ) * (2 * p + 1)) * (X * U (p - 1)) := by
  rw [hU.conv hV p hp, show 4 * (((p : ℝ) + m + 1) * (p + m)) = 4 * (((p : ℝ) - m) * (p - m + 1)) + 8 * (m : ℝ) * (2 * p + 1) by ring,
    C_add]
  ring

lemma prev_nrm {U : ℕ → ℝ[X]} (hr : ∀ k, IsRow k (U k)) (p : ℕ) : nrm (U (p - 1)) ≤ p * (nrm ((1 - X) * U (p - 1)) / 2) := by
  refine (hr (p - 1)).nrm_le.trans ?_
  have : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have := nrm_nonneg ((1 - X) * U (p - 1))
  gcongr

lemma Lad.up {m P : ℕ} {V U : ℕ → ℝ[X]} (hr : ∀ k, IsRow k (U k)) (hV : Sol (m + 1) P V) (hU : Lad P V U) {p : ℕ}
    (hp : P + 1 ≤ p) (hm : m ≤ p) :
    nrm ((1 - X) * V p) ≤ 2 * (p + 1) * nrm (U (p + 1) - X * U (p - 1)) + 4 * m * p * nrm ((1 - X) * U (p - 1)) := by
  have hm' : (m : ℝ) ≤ p := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h0 : 0 ≤ 4 * (((p : ℝ) - m) * (p - m + 1)) := by
    have := mul_nonneg (sub_nonneg.2 hm') (by linarith : 0 ≤ (p : ℝ) - m + 1); linarith
  have h1 := congrArg nrm (hU.conv' hV hp)
  rw [nrm_C_mul, abs_of_nonneg (by positivity)] at h1
  have h2 := nrm_sub_le (C (4 * (((p : ℝ) - m) * (p - m + 1))) * (U (p + 1) - X * U (p - 1)))
    (C (8 * (m : ℝ) * (2 * p + 1)) * (X * U (p - 1)))
  rw [← h1, nrm_C_mul, nrm_C_mul, nrm_X_mul, abs_of_nonneg h0, abs_of_nonneg (by positivity)] at h2
  have h3 := prev_nrm hr p
  have t0 := nrm_nonneg (U (p + 1) - X * U (p - 1))
  have h4 : 4 * (((p : ℝ) - m) * (p - m + 1)) ≤ (2 * p + 1) * (2 * (p + 1)) := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 t0
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * (m : ℝ) * (2 * p + 1) by positivity)
  refine le_of_mul_le_mul_left (a := 2 * (p : ℝ) + 1) ?_ (by positivity)
  refine h2.trans ((add_le_add h5 h6).trans (le_of_eq (by ring)))

lemma Lad.down {m P : ℕ} {V U : ℕ → ℝ[X]} (hr : ∀ k, IsRow k (U k)) (hV : Sol (m + 1) P V) (hU : Lad P V U) {p : ℕ}
    (hp : P + 1 ≤ p) (hm : m + 1 ≤ p) :
    p * nrm (U (p + 1) - X * U (p - 1)) ≤
      (m + 1) ^ 2 * (nrm ((1 - X) * V p) + 4 * m * p * nrm ((1 - X) * U (p - 1))) := by
  have hm' : (m : ℝ) + 1 ≤ p := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp0 : (0 : ℝ) < p := by linarith
  have h0 : 0 ≤ 4 * (((p : ℝ) - m) * (p - m + 1)) := by
    have := mul_nonneg (by linarith : 0 ≤ (p : ℝ) - m) (by linarith : 0 ≤ (p : ℝ) - m + 1); linarith
  have h1 : C (4 * (((p : ℝ) - m) * (p - m + 1))) * (U (p + 1) - X * U (p - 1)) = C (2 * (p : ℝ) + 1) * ((1 - X) * V p) +
      C (8 * (m : ℝ) * (2 * p + 1)) * (X * U (p - 1)) := by rw [hU.conv' hV hp]; ring
  have h2 := nrm_add_le (C (2 * (p : ℝ) + 1) * ((1 - X) * V p)) (C (8 * (m : ℝ) * (2 * p + 1)) * (X * U (p - 1)))
  rw [← h1, nrm_C_mul, nrm_C_mul, nrm_C_mul, nrm_X_mul, abs_of_nonneg h0, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at h2
  have h3 := prev_nrm hr p
  have t0 := nrm_nonneg (U (p + 1) - X * U (p - 1))
  have t1 := nrm_nonneg ((1 - X) * V p)
  have t2 := nrm_nonneg ((1 - X) * U (p - 1))
  have h4 : 4 * (p : ℝ) ^ 2 ≤ (m + 1) ^ 2 * (4 * (((p : ℝ) - m) * (p - m + 1))) := by
    have k1 : (p : ℝ) ≤ (m + 1) * (p - m) := by nlinarith
    have k2 : (p : ℝ) * p ≤ ((m + 1) * (p - m)) * ((m + 1) * (p - m)) := mul_le_mul k1 k1 hp0.le (by linarith)
    have k3 : 0 ≤ ((m : ℝ) + 1) ^ 2 * (p - m) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 t0
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * (m : ℝ) * (2 * p + 1) by positivity)
  set A := nrm ((1 - X) * V p) + 4 * m * p * nrm ((1 - X) * U (p - 1)) with hA
  have hA0 : 0 ≤ A := by positivity
  have h7 : 4 * (((p : ℝ) - m) * (p - m + 1)) * nrm (U (p + 1) - X * U (p - 1)) ≤ (2 * p + 1) * A := by
    refine h2.trans (le_trans (by linarith) (le_of_eq (show (2 * (p : ℝ) + 1) * nrm ((1 - X) * V p) +
      8 * (m : ℝ) * (2 * p + 1) * (p * (nrm ((1 - X) * U (p - 1)) / 2)) = _ by rw [hA]; ring)))
  have h8 : (2 * (p : ℝ) + 1) * A ≤ 4 * p * A := by gcongr; linarith
  have h9 := mul_le_mul_of_nonneg_left (h7.trans h8) (sq_nonneg ((m : ℝ) + 1))
  refine le_of_mul_le_mul_left (a := 4 * (p : ℝ)) ?_ (by positivity)
  nlinarith

/-! ### The basic solution -/

/-- The difference of the sums of two consecutive rows. -/
noncomputable def ev (V : ℕ → ℝ[X]) (p : ℕ) : ℝ := (V p).eval 1 - (V (p - 1)).eval 1

lemma Sol.ev_step {m P : ℕ} {V : ℕ → ℝ[X]} (h : Sol m P V) {p : ℕ} (hp : P ≤ p) :
    ((p : ℝ) - m + 1) * ev V (p + 1) = (p + m) * ev V p := by
  have h1 := congrArg (eval 1) (h p hp)
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one] at h1
  unfold ev; rw [Nat.add_sub_cancel]
  linarith

lemma ev_Bs (m : ℕ) {p : ℕ} (hp : m + 1 ≤ p) :
    ev (Bs (m + 1)) p * ((2 * m + 1).factorial : ℝ) = ((p + m).descFactorial (2 * m + 1) : ℝ) := by
  induction p, hp using Nat.le_induction with
  | base =>
    unfold ev
    rw [Bs_self, Bs_lt (by omega), show m + 1 + m = 2 * m + 1 by ring, Nat.descFactorial_self]; simp
  | succ p hp ih =>
    have h1 := (Bs_sol (m := m + 1) (by omega)).ev_step hp
    have h2 := Nat.succ_descFactorial (p + m) (2 * m + 1)
    have h3 : (((p + m + 1 - (2 * m + 1) : ℕ)) : ℝ) = (p : ℝ) - m := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h4 : ((p : ℝ) - m) * ((p + m + 1).descFactorial (2 * m + 1) : ℝ) = (p + m + 1) * ((p + m).descFactorial (2 * m + 1) : ℝ) := by
      rw [← h3]; exact_mod_cast h2
    have h5 : (0 : ℝ) < (p : ℝ) - m := by
      have : (m : ℝ) + 1 ≤ p := by exact_mod_cast hp
      linarith
    push_cast at h1
    rw [show p + 1 + m = p + m + 1 by ring]
    refine mul_left_cancel₀ h5.ne' ?_
    rw [h4, ← ih]
    linear_combination ((2 * m + 1).factorial : ℝ) * h1

lemma ev_Bs_bounds (m : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, m + 1 ≤ p →
    c * (p : ℝ) ^ (2 * m + 1) ≤ ev (Bs (m + 1)) p ∧ ev (Bs (m + 1)) p ≤ C * (p : ℝ) ^ (2 * m + 1) := by
  have hf : (0 : ℝ) < (2 * m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine ⟨(1 / (m + 1)) ^ (2 * m + 1) / (2 * m + 1).factorial, 2 ^ (2 * m + 1) / (2 * m + 1).factorial, by positivity,
    by positivity, fun p hp => ?_⟩
  have e := ev_Bs m hp
  have hm' : (m : ℝ) + 1 ≤ p := by exact_mod_cast hp
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (((p + m + 1 - (2 * m + 1)) ^ (2 * m + 1) : ℕ) : ℝ) ≤ ((p + m).descFactorial (2 * m + 1) : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial (p + m) (2 * m + 1)
  have h2 : ((p + m).descFactorial (2 * m + 1) : ℝ) ≤ (((p + m) ^ (2 * m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_le_pow (p + m) (2 * m + 1)
  rw [← e] at h1 h2
  have h3 : (((p + m + 1 - (2 * m + 1) : ℕ)) : ℝ) = (p : ℝ) - m := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [Nat.cast_pow, h3] at h1
  push_cast at h2
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hf, ← mul_pow]
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) h1
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hf, ← mul_pow]
    exact h2.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

lemma Bs_var (m : ℕ) {p : ℕ} (hp : m + 1 ≤ p) : nrm ((1 - X) * Bs (m + 1) p) ≤ 2 * ev (Bs (m + 1)) p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = m + 1 + n := ⟨p - (m + 1), by omega⟩
  set B := Bs (m + 1) with hB
  have c0 : ∀ a, 0 ≤ cg (m + 1) a := fun a => (cg_pos _ a).le
  have h1 : ∀ i, 0 ≤ (B (m + 1 + n) - B (m + 1 + n - 1)).coeff i := by
    intro i
    rcases n with _ | n
    · rw [hB, Bs_lt (show m + 1 + 0 - 1 < m + 1 by omega), sub_zero]; exact Bs_nonneg _ _ _
    · rw [show m + 1 + (n + 1) - 1 = m + 1 + n by omega, hB, Bs_add, Bs_add, ← mul_sub]
      rcases i with _ | a
      · simp
      · rw [coeff_X_mul, coeff_sub]
        by_cases ha : a ≤ n
        · obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
          rw [show a + b + 1 = a + (b + 1) by ring, Cf_coeff_add, Cf_coeff_add, ← mul_sub]
          exact mul_nonneg (c0 _) (sub_nonneg.2 (cg_mono (by omega) b))
        · rw [Cf_coeff_lt (m + 1) (show n < a by omega), sub_zero]; exact Cf_nonneg _ _ _
  have h2 : ∀ i, 0 ≤ (B (m + 1 + n) - X * B (m + 1 + n - 1)).coeff i := by
    intro i
    rcases n with _ | n
    · rw [hB, Bs_lt (show m + 1 + 0 - 1 < m + 1 by omega), mul_zero, sub_zero]; exact Bs_nonneg _ _ _
    · rw [show m + 1 + (n + 1) - 1 = m + 1 + n by omega, hB, Bs_add, Bs_add, ← mul_sub]
      rcases i with _ | a
      · simp
      · rw [coeff_X_mul, coeff_sub]
        rcases a with _ | a
        · rw [mul_coeff_zero, coeff_X_zero, zero_mul, sub_zero]; exact Cf_nonneg _ _ _
        · rw [coeff_X_mul]
          by_cases ha : a ≤ n
          · obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
            rw [show a + b + 1 = a + 1 + b by ring, Cf_coeff_add, Cf_coeff_add, ← sub_mul]
            exact mul_nonneg (sub_nonneg.2 (cg_mono (by omega) a)) (c0 _)
          · rw [Cf_coeff_lt (m + 1) (show n < a by omega), sub_zero]; exact Cf_nonneg _ _ _
  have e1 := nrm_of_nonneg h1
  have e2 := nrm_of_nonneg h2
  rw [show (1 - X) * B (m + 1 + n) = (B (m + 1 + n) - X * B (m + 1 + n - 1)) - X * (B (m + 1 + n) - B (m + 1 + n - 1)) by ring]
  refine (nrm_sub_le _ _).trans (le_of_eq ?_)
  rw [nrm_X_mul, e1, e2]; unfold ev; simp; ring

lemma Bs_dstep (m : ℕ) {p : ℕ} (hp : m + 1 ≤ p) :
    nrm (Bs (m + 1) (p + 1) - X * Bs (m + 1) (p - 1)) = ev (Bs (m + 1)) (p + 1) + ev (Bs (m + 1)) p := by
  rw [nrm_of_nonneg fun i => ?_]
  · unfold ev; simp
  · have hm : (0 : ℝ) < 2 * m + 1 := by positivity
    have h := congrArg (fun Q => Q.coeff i) (Bs_lad m hp)
    simp only [coeff_C_mul] at h
    have h2 := mul_nonneg (show (0 : ℝ) ≤ 2 * p + 1 by positivity) (Bs_nonneg m p i)
    rw [← h] at h2
    exact nonneg_of_mul_nonneg_right h2 hm

end SquareRootGrowth.Diam.First
