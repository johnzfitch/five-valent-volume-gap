/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the solution `y = e^(z w / 2) (1 + a₁ e^w + a₂ e^(2w) + ...)` of `y'' = (z² / 4 + v₁ e^w + v₂ e^(2w) + ...) y`
with a bound for its coefficients.
-/
import PhaseRule.ConnectionPower
import PhaseRule.LinearTestSol

namespace LevelCrossing.ThirdSer

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

/-- The coefficients. -/
noncomputable def sc (v : ℕ → ℝ) (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), (v (n + 1 - i) : ℂ) * sc v z i) / ((n + 1) * (n + 1 + z))
decreasing_by exact i.2

theorem sc_zero (v : ℕ → ℝ) (z : ℂ) : sc v z 0 = 1 := by rw [sc]

theorem sc_succ (v : ℕ → ℝ) (z : ℂ) (n : ℕ) : sc v z (n + 1) = (∑ i ∈ Finset.range (n + 1), (v (n + 1 - i) : ℂ) * sc v z i) / ((n + 1) * (n + 1 + z)) := by
  rw [sc, Finset.sum_range]

/-- The size of the coefficients of the equation. -/
def Sized (v : ℕ → ℝ) (K : ℝ) : Prop := 1 ≤ K ∧ v 0 = 0 ∧ (∀ d, |v d| ≤ 3 * K ^ d) ∧ ∀ d, 1 ≤ d → ∑ i ∈ Finset.range d, |v (d - i)| * K ^ i ≤ d / 4 * K ^ d

/-- The exponent is far from the resonances. -/
def Far (z : ℂ) : Prop := ∀ d : ℕ, 1 / 2 ≤ ‖(d + z : ℂ)‖

variable {v : ℕ → ℝ} {K : ℝ} {z : ℂ}

theorem sc_bound (hv : Sized v K) (hz : Far z) (d : ℕ) : ‖sc v z d‖ ≤ K ^ d ∧ (1 ≤ d → ‖(d + z : ℂ) * sc v z d‖ ≤ 1 / 4 * K ^ d ∧ ‖sc v z d‖ ≤ 1 / 2 * K ^ d) := by
  have hK : 0 < K := by linarith [hv.1]
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | n
    · simp [sc_zero]
    · have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hf := hz (n + 1)
      have hne : (((n + 1 : ℕ) : ℂ) + z) ≠ 0 := fun h => by rw [h, norm_zero] at hf; norm_num at hf
      have hdC : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hd.ne'
      have h1 : ((n + 1 : ℕ) + z : ℂ) * sc v z (n + 1) = (∑ i ∈ Finset.range (n + 1), (v (n + 1 - i) : ℂ) * sc v z i) / (n + 1) := by
        rw [sc_succ]
        push_cast at hne ⊢
        field_simp
      have h2 : ‖∑ i ∈ Finset.range (n + 1), (v (n + 1 - i) : ℂ) * sc v z i‖ ≤ (n + 1 : ℕ) / 4 * K ^ (n + 1) := by
        refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i hi => ?_) (hv.2.2.2 (n + 1) (by omega)))
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ih i (Finset.mem_range.1 hi)).1 (abs_nonneg _)
      have h3 : ‖((n + 1 : ℕ) + z : ℂ) * sc v z (n + 1)‖ ≤ 1 / 4 * K ^ (n + 1) := by
        rw [h1, norm_div, show ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 by rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg hd.le],
          div_le_iff₀ hd]
        refine h2.trans (le_of_eq ?_)
        push_cast; ring
      have h4 : ‖sc v z (n + 1)‖ ≤ 1 / 2 * K ^ (n + 1) := by
        rw [norm_mul] at h3
        nlinarith [mul_le_mul_of_nonneg_right hf (norm_nonneg (sc v z (n + 1)))]
      exact ⟨h4.trans (by nlinarith [pow_pos hK (n + 1)]), fun _ => ⟨h3, h4⟩⟩

theorem conv_of {a : ℕ → ℂ} {B : ℝ} (hK : 0 < K) (h : ∀ n, ‖a n‖ ≤ B * K ^ n) : Conv a (1 / K) := fun r h0 hr => by
  rw [lt_div_iff₀ hK] at hr
  have hB : 0 ≤ B := by have := (norm_nonneg _).trans (h 0); simpa using this
  refine ⟨B, fun n => ?_⟩
  calc ‖a n‖ * r ^ n ≤ B * K ^ n * r ^ n := mul_le_mul_of_nonneg_right (h n) (pow_nonneg h0 n)
    _ = B * (r * K) ^ n := by rw [mul_pow]; ring
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hr.le) hB
    _ = B := mul_one B

theorem conv_sc (hv : Sized v K) (hz : Far z) : Conv (sc v z) (1 / K) :=
  conv_of (B := 1) (by linarith [hv.1]) fun n => by rw [one_mul]; exact (sc_bound hv hz n).1

theorem conv_v (hv : Sized v K) : Conv (fun n => (v n : ℂ)) (1 / K) :=
  conv_of (B := 3) (by linarith [hv.1]) fun n => by rw [norm_real, Real.norm_eq_abs]; exact hv.2.2.1 n

/-- The solution. -/
noncomputable def sol (v : ℕ → ℝ) (z w : ℂ) : ℂ := exp (z / 2 * w) * psum (sc v z) (exp w)

/-- The first derivative without the exponential factor. -/
noncomputable def sol' (v : ℕ → ℝ) (z w : ℂ) : ℂ := exp (z / 2 * w) * (z / 2 * psum (sc v z) (exp w) + exp w * psum (dco (sc v z)) (exp w))

theorem euler {a : ℕ → ℂ} {R : ℝ} (h : Conv a R) {u : ℂ} (hu : ‖u‖ < R) : HasSum (fun n : ℕ => (n : ℂ) * a n * u ^ n) (u * psum (dco a) u) :=
  hasSum_shift (h.dco.hasSum hu) (by simp) fun n => by simp [dco]

theorem euler2 {a : ℕ → ℂ} {R : ℝ} (h : Conv a R) {u : ℂ} (hu : ‖u‖ < R) :
    HasSum (fun n : ℕ => ((n : ℂ) * (n - 1)) * a n * u ^ n) (u * (u * psum (dco (dco a)) u)) := by
  refine hasSum_shift (b := fun n : ℕ => (n : ℂ) * dco a n) (hasSum_shift (h.dco.dco.hasSum hu) (by simp) fun n => by simp [dco]) (by simp) fun n => ?_
  simp [dco]; ring

theorem series_eq (hv : Sized v K) (hz : Far z) {u : ℂ} (hu : ‖u‖ < 1 / K) :
    u * (u * psum (dco (dco (sc v z))) u) + (1 + z) * (u * psum (dco (sc v z)) u) = psum (fun n => (v n : ℂ)) u * psum (sc v z) u := by
  have h1 := (euler2 (conv_sc hv hz) hu).add ((euler (conv_sc hv hz) hu).mul_left (1 + z))
  have sa := (conv_sc hv hz).hasSum hu
  have sv := (conv_v hv).hasSum hu
  have na : Summable fun n => ‖sc v z n * u ^ n‖ := sa.summable.norm
  have nv : Summable fun n => ‖(v n : ℂ) * u ^ n‖ := sv.summable.norm
  have h2 : HasSum (fun n => ∑ i ∈ Finset.range (n + 1), ((v (n - i) : ℂ) * u ^ (n - i)) * (sc v z i * u ^ i)) (psum (fun n => (v n : ℂ)) u * psum (sc v z) u) := by
    have h3 := (summable_norm_sum_mul_range_of_summable_norm na nv).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm na nv, mul_comm] at h3
    exact h3.congr_fun fun n => Finset.sum_congr rfl fun i _ => by ring
  refine (h1.congr_fun fun n => ?_).unique h2
  have e : ∑ i ∈ Finset.range (n + 1), ((v (n - i) : ℂ) * u ^ (n - i)) * (sc v z i * u ^ i) = (∑ i ∈ Finset.range (n + 1), (v (n - i) : ℂ) * sc v z i) * u ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : u ^ n = u ^ (n - i) * u ^ i := by rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
    rw [this]; ring
  rw [e, Finset.sum_range_succ, Nat.sub_self, hv.2.1]
  rcases n with _ | n
  · simp
  · have hf := hz (n + 1)
    have hne : (((n + 1 : ℕ) : ℂ) + z) ≠ 0 := fun h => by rw [h, norm_zero] at hf; norm_num at hf
    have hdC : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
    have h3 : ∑ i ∈ Finset.range (n + 1), (v (n + 1 - i) : ℂ) * sc v z i = (n + 1) * (n + 1 + z) * sc v z (n + 1) := by
      rw [sc_succ]; push_cast at hne; field_simp
    rw [h3]; push_cast; ring

/-- The half-plane of convergence. -/
def Low (K : ℝ) : Set ℂ := {w | ‖exp w‖ < 1 / K}

theorem isOpen_Low : IsOpen (Low K) := isOpen_lt (by fun_prop) continuous_const

theorem low_iff (hK : 0 < K) {w : ℂ} : w ∈ Low K ↔ w.re < -Real.log K := by
  rw [Low, mem_ofPred_eq, norm_exp, one_div, ← Real.log_inv, Real.lt_log_iff_exp_lt (inv_pos.2 hK)]

theorem hasDerivAt_sol (hv : Sized v K) (hz : Far z) {w : ℂ} (hw : w ∈ Low K) : HasDerivAt (sol v z) (sol' v z w) w := by
  have e1 : HasDerivAt (fun w => exp (z / 2 * w)) (exp (z / 2 * w) * (z / 2)) w := by simpa using ((hasDerivAt_id w).const_mul (z / 2)).cexp
  have h1 := ((conv_sc hv hz).hasDerivAt hw).comp w (hasDerivAt_exp w)
  refine (e1.mul h1).congr_deriv ?_
  simp only [Function.comp_apply, sol']; ring

theorem hasDerivAt_sol' (hv : Sized v K) (hz : Far z) {w : ℂ} (hw : w ∈ Low K) :
    HasDerivAt (sol' v z) ((z ^ 2 / 4 + psum (fun n => (v n : ℂ)) (exp w)) * sol v z w) w := by
  have e1 : HasDerivAt (fun w => exp (z / 2 * w)) (exp (z / 2 * w) * (z / 2)) w := by simpa using ((hasDerivAt_id w).const_mul (z / 2)).cexp
  have h1 := ((conv_sc hv hz).hasDerivAt hw).comp w (hasDerivAt_exp w)
  have h2 := ((conv_sc hv hz).dco.hasDerivAt hw).comp w (hasDerivAt_exp w)
  refine (e1.mul ((h1.const_mul (z / 2)).add ((hasDerivAt_exp w).mul h2))).congr_deriv ?_
  have h3 := series_eq hv hz hw
  simp only [Function.comp_apply, sol, Pi.add_apply, Pi.mul_apply]
  linear_combination exp (z / 2 * w) * h3

theorem sol_ode (hv : Sized v K) (hz : Far z) : LinearTest.Sol (Low K) (fun w => z ^ 2 / 4 + psum (fun n => (v n : ℂ)) (exp w)) (sol v z) :=
  LinearTest.Sol.of_hasDerivAt isOpen_Low (fun _ hw => hasDerivAt_sol hv hz hw) fun _ hw => hasDerivAt_sol' hv hz hw

theorem sol_period (v : ℕ → ℝ) (z w : ℂ) : sol v z (w + 2 * Real.pi * I) = exp (Real.pi * I * z) * sol v z w := by
  unfold sol
  rw [exp_periodic, show z / 2 * (w + 2 * Real.pi * I) = Real.pi * I * z + z / 2 * w by ring, exp_add]; ring

/-- The series of the derivative. -/
theorem sol'_series (hv : Sized v K) (hz : Far z) {w : ℂ} (hw : w ∈ Low K) :
    HasSum (fun n : ℕ => (z / 2 + n) * sc v z n * exp w ^ n) (z / 2 * psum (sc v z) (exp w) + exp w * psum (dco (sc v z)) (exp w)) :=
  ((((conv_sc hv hz).hasSum hw).mul_left (z / 2)).add (euler (conv_sc hv hz) hw)).congr_fun fun n => by ring

end LevelCrossing.ThirdSer
