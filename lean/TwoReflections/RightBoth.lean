/-
"Two Reflections at Fixed Common Spin", Lemma 4.1 (the high end): the solution, its waves, and the waves of its output `G = B F` (`CAP.md`, Section 5).
-/
import TwoReflections.RightEnd

namespace TwoReflections.Right

open Complex Matrix Set Sph Vec Amp

/-- The equation (D) is linear. -/
theorem eqD_smul {S : ℕ} {k t σ : ℝ} {a a' : ℕ → ℂ} (h : EqD S k t σ a a') (c : ℂ) : EqD S k t σ (fun n => c * a n) (fun n => c * a' n) := fun n => by
  have h' := h n
  rcases n with _ | n <;> simp only [sh] at h' ⊢ <;> linear_combination c * h'

/-- **The high end, solved**, together with the output. `e` is the profile of the waves in the sources, `g` in the outputs. -/
theorem right_solution_both {S R : ℕ} {lam : ℤ} (hpar : (lam - S) % 2 = 0) (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) :
    ∃ (e : Src S → ℝ) (g : Out S → ℝ), e ≠ 0 ∧ (capC S)ᵀ *ᵥ (capC S *ᵥ e) = (R : ℝ) ^ 2 • e ∧ capC S *ᵥ e = (R : ℝ) • g ∧
      ∃ K : ℝ, ∀ p ∈ Ioc (0 : ℝ) 1, ∃ F G, IsCap S lam (R * p) F G ∧
        ∀ t > 0, (∀ l, ‖F t l‖ ≤ K) ∧ (∀ j, ‖G t j‖ ≤ K) ∧
          (∀ l, ‖F t l - e l * (((1 / Real.cosh t : ℝ) : ℂ) ^ (p * I) + reflRight S lam R p * ((1 / Real.cosh t : ℝ) : ℂ) ^ (-(p * I)))‖ ≤ K * Real.exp (-t / 2)) ∧
          ∀ j, ‖G t j - I * (R * p : ℝ) * g j * (((1 / Real.cosh t : ℝ) : ℂ) ^ (p * I) - reflRight S lam R p * ((1 / Real.cosh t : ℝ) : ℂ) ^ (-(p * I)))‖ ≤ K * Real.exp (-t / 2) := by
  obtain ⟨be, hbe⟩ : ∃ be, S = R + 2 * be := ⟨(S - R) / 2, by omega⟩
  have hS : S = R + be + be := by omega
  obtain ⟨K, hK0, hK⟩ := cap_waves hbe hpar hR0
  have hw : ∀ n, ‖(ww S n : ℂ)‖ ≤ 1 := fun n => by rw [norm_real, Real.norm_of_nonneg (ww_le n).1]; exact (ww_le n).2
  have sgn : ∀ n : ℕ, ‖((-1 : ℂ) ^ n)‖ = 1 := fun n => by simp
  have hC : capC S *ᵥ (fun l : Src S => ev S (R + be) be l) = (R : ℝ) • fun j : Out S => eo S (R + be) be j := funext fun j => by
    have h := mul_ev hS j
    have h' := RingHom.map_mulVec ofRealHom (capC S) (fun l : Src S => ev S (R + be) be l) j
    refine ofReal_injective ?_
    rw [Pi.smul_apply, smul_eq_mul, ofReal_mul, show ((R : ℝ) : ℂ) = ((R + be : ℕ) : ℂ) - be by push_cast; ring, ← h]; exact h'
  refine ⟨fun l => ev S (R + be) be l, fun j => eo S (R + be) be j, ev_ne hS rfl hR0, ev_eigen hS rfl, hC, K + R * K, fun p hp => ?_⟩
  obtain ⟨c, hc⟩ := hK p hp
  have hRp : ‖(-I * ((R * p : ℝ) : ℂ))‖ ≤ R := by
    rw [norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.1.le)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hp.2
  have hRK : 0 ≤ R * K := by positivity
  have hcap := isCap_of (S := S) lam (R * p) (a := fun t n => c * psi (R + be) be (lam / 2) p t n) (a' := fun t n => c * psiT (R + be) be (lam / 2) p t n)
    (fun n t => (hasDerivAt_psi p n t).const_mul c) (fun t n hn => by rw [psi_zero p t n (by omega), mul_zero]) (fun t ht => by
      have h := psi_eqD (al := R + be) (be := be) (k := lam / 2) (by rw [← hS]; exact parity hpar) p ht
      rw [← hS, show (((R + be : ℕ) : ℝ) - be) * p = R * p by push_cast; ring] at h
      exact eqD_smul h c)
  refine ⟨_, _, hcap, fun t ht => ⟨fun l => ?_, fun j => ?_, fun l => ?_, fun j => ?_⟩⟩
  all_goals have he := Real.exp_pos (-t / 2)
  · obtain ⟨h1, -⟩ := hc t ht (2 * l + 1)
    simp only [capF]
    rw [norm_mul, norm_mul, sgn, one_mul]
    exact (mul_le_mul (hw _) h1 (norm_nonneg _) zero_le_one).trans (by linarith)
  · obtain ⟨h1, -⟩ := hc t ht (2 * j)
    simp only [capG]
    rw [norm_mul (-I * _), norm_mul ((-1) ^ _ * _), norm_mul ((-1) ^ _), sgn, one_mul]
    have := mul_le_mul hRp ((mul_le_mul (hw (2 * j)) h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul K)) (by positivity) (Nat.cast_nonneg R)
    linarith
  · obtain ⟨-, h1⟩ := hc t ht (2 * l + 1)
    have s : (-(-1) ^ (2 * (l : ℕ) + 1) : ℂ) = 1 := by rw [pow_succ, pow_mul]; norm_num
    rw [s, one_mul] at h1
    simp only [capF, ev]
    push_cast at h1 ⊢
    rw [show ∀ a b x y w : ℂ, a * b * x - a * b * y * w = a * (b * (x - y * w)) from fun a b x y w => by ring, norm_mul, norm_mul, sgn, one_mul]
    refine (mul_le_mul (hw _) h1 (norm_nonneg _) zero_le_one).trans ?_
    have := mul_nonneg hRK he.le
    linarith
  · obtain ⟨-, h1⟩ := hc t ht (2 * j)
    have s : (-(-1) ^ (2 * (j : ℕ)) : ℂ) = -1 := by rw [pow_mul]; norm_num
    rw [s] at h1
    simp only [capG, eo]
    have e : ∀ r a b x y u v q : ℂ, -I * r * (a * b * x) - I * r * (a * b * y) * (u - q * v) = (-I * r) * (a * (b * (x - y * (-1 * u + q * v)))) :=
      fun r a b x y u v q => by ring
    rw [show ((((-1) ^ (j : ℕ) * ww S (2 * j) * xe (R + be) be (2 * j) : ℝ)) : ℂ) = (-1) ^ (j : ℕ) * ww S (2 * j) * xe (R + be) be (2 * j) by push_cast; rfl, e,
      norm_mul (-I * _), norm_mul ((-1) ^ _), norm_mul (ww S _ : ℂ), sgn, one_mul]
    have := mul_le_mul hRp ((mul_le_mul (hw (2 * j)) h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) (by positivity) (Nat.cast_nonneg R)
    have := mul_nonneg hK0 he.le
    linarith

end TwoReflections.Right
