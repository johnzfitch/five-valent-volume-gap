/-
The right end, part 14: the mean of the explicit solutions is a Volterra operator, and its approximate inverse.
-/
import PrescribedMean.RightSol
import HalfStrip.FreeTailFlatBessel

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology

variable {σ : ℝ} {k : ℕ} {g : ℝ → ℝ} {e : ℝ}

/-- The kernel of the mean. -/
noncomputable def pp (σ : ℝ) (k : ℕ) (u ξ : ℝ) : ℝ := ∫ t in (0 : ℝ)..Real.pi, TT σ 1 0 k u (-Real.cos t) ξ

theorem continuous_pp (σ : ℝ) (k : ℕ) : Continuous fun p : ℝ × ℝ => pp σ k p.1 p.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (p : ℝ × ℝ) t => TT σ 1 0 k p.1 (-Real.cos t) p.2)
    ((continuous_TT k 1 0).comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, -Real.cos q.2, q.1.2))) 0 Real.pi

/-- The coefficient, as a function of `x`. -/
noncomputable def co (σ : ℝ) (k : ℕ) (x : ℝ) : ℝ := Real.pi * (-σ * √(2 * x) / 2) ^ k

theorem continuous_co (σ : ℝ) (k : ℕ) : Continuous (co σ k) := by unfold co; fun_prop

theorem sqrt_xx (s : ℝ) : √(2 * xx s) = uu s := by
  rw [xx, show 2 * (uu s ^ 2 / 2) = uu s ^ 2 by ring, Real.sqrt_sq (uu_pos s).le]

/-- The mean operator, as a function of `x`. -/
noncomputable def mn (σ : ℝ) (k : ℕ) (g : ℝ → ℝ) (e x : ℝ) : ℝ := co σ k x * g x - ∫ y in e..x, pp σ k √(2 * x) (x - y) * g y

theorem mean_ZZ (hg : Continuous g) (s : ℝ) : ∫ t in Ioo 0 Real.pi, ZZ σ k g e (s, t) = mn σ k g e (xx s) := by
  have hF : Continuous (Function.uncurry fun t y => TT σ 1 0 k (uu s) (-Real.cos t) (xx s - y) * g y) :=
    (continuous_kernel hg 1 0 k).comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((s, p.1), p.2))
  have hc : Continuous fun t => ∫ y in e..xx s, TT σ 1 0 k (uu s) (-Real.cos t) (xx s - y) * g y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF e (xx s)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  simp only [ZZ]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _), HalfStrip.FreeTail.Flat.swap_interval hF, mn, co, sqrt_xx]
  simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero, pp]

/-! ### The approximate inverse -/

/-- One step of the Neumann series. The point `c > 0` keeps the coefficient away from zero. -/
noncomputable def stp (σ : ℝ) (k : ℕ) (c e : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := (co σ k (max x c))⁻¹ * ∫ y in e..x, pp σ k √(2 * x) (x - y) * φ y

variable {c : ℝ}

theorem co_ne (hσ : |σ| = 1) (hc : 0 < c) (x : ℝ) : co σ k (max x c) ≠ 0 := by
  have h1 : 0 < √(2 * max x c) := Real.sqrt_pos.2 (by have := le_max_right x c; linarith)
  have h2 : σ ≠ 0 := fun h => by simp [h] at hσ
  exact mul_ne_zero Real.pi_pos.ne' (pow_ne_zero _ (div_ne_zero (mul_ne_zero (neg_ne_zero.2 h2) h1.ne') two_ne_zero))

theorem continuous_wt (hσ : |σ| = 1) (hc : 0 < c) : Continuous fun x => (co σ k (max x c))⁻¹ :=
  ((continuous_co σ k).comp (continuous_id.max continuous_const)).inv₀ fun x => co_ne hσ hc x

theorem continuous_vint {φ : ℝ → ℝ} (hφ : Continuous φ) : Continuous fun x => ∫ y in e..x, pp σ k √(2 * x) (x - y) * φ y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun x y => pp σ k √(2 * x) (x - y) * φ y)
    (((continuous_pp σ k).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (√(2 * p.1), p.1 - p.2))).mul (hφ.comp continuous_snd)) continuous_id

theorem continuous_stp (hσ : |σ| = 1) (hc : 0 < c) {φ : ℝ → ℝ} (hφ : Continuous φ) : Continuous (stp σ k c e φ) := (continuous_wt hσ hc).mul (continuous_vint hφ)

theorem continuous_stpn (hσ : |σ| = 1) (hc : 0 < c) {φ : ℝ → ℝ} (hφ : Continuous φ) (n : ℕ) : Continuous ((stp σ k c e)^[n] φ) := by
  induction n with
  | zero => exact hφ
  | succ n ih => rw [Function.iterate_succ_apply']; exact continuous_stp hσ hc ih

theorem stpn_zero {I : Set ℝ} (hI : OrdConnected I) (he : e ∈ I) {φ : ℝ → ℝ} (hφ : ∀ y ∈ I, φ y = 0) (n : ℕ) : ∀ y ∈ I, (stp σ k c e)^[n] φ y = 0 := by
  induction n with
  | zero => exact hφ
  | succ n ih =>
    intro y hy
    rw [Function.iterate_succ_apply', stp, intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => by simp only; rw [ih x (hI.uIcc_subset he hy hx), mul_zero],
      intervalIntegral.integral_zero, mul_zero]

/-- The partial sum of the Neumann series. -/
noncomputable def neu (σ : ℝ) (k : ℕ) (c e : ℝ) (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range n, (stp σ k c e)^[j] φ x

theorem continuous_neu (hσ : |σ| = 1) (hc : 0 < c) {φ : ℝ → ℝ} (hφ : Continuous φ) (n : ℕ) : Continuous (neu σ k c e φ n) :=
  continuous_finsetSum _ fun j _ => continuous_stpn hσ hc hφ j

theorem neu_zero {I : Set ℝ} (hI : OrdConnected I) (he : e ∈ I) {φ : ℝ → ℝ} (hφ : ∀ y ∈ I, φ y = 0) (n : ℕ) : ∀ y ∈ I, neu σ k c e φ n y = 0 := fun y hy =>
  Finset.sum_eq_zero fun j _ => stpn_zero hI he hφ j y hy

/-- The mean of the partial sum. -/
theorem mn_neu (hσ : |σ| = 1) (hc : 0 < c) {φ : ℝ → ℝ} (hφ : Continuous φ) (n : ℕ) {x : ℝ} (hx : c ≤ x) :
    mn σ k (neu σ k c e φ n) e x = co σ k x * φ x - co σ k x * (stp σ k c e)^[n] φ x := by
  have hne : co σ k x ≠ 0 := by have := co_ne (k := k) hσ hc x; rwa [max_eq_left hx] at this
  induction n with
  | zero => simp [mn, neu]
  | succ n ih =>
    have hq : Continuous fun y => pp σ k √(2 * x) (x - y) := (continuous_pp σ k).comp (by fun_prop : Continuous fun y : ℝ => (√(2 * x), x - y))
    have e1 : ∫ y in e..x, pp σ k √(2 * x) (x - y) * neu σ k c e φ (n + 1) y =
        (∫ y in e..x, pp σ k √(2 * x) (x - y) * neu σ k c e φ n y) + ∫ y in e..x, pp σ k √(2 * x) (x - y) * (stp σ k c e)^[n] φ y := by
      refine Eq.trans ?_ (intervalIntegral.integral_add ((hq.mul (continuous_neu hσ hc hφ n)).intervalIntegrable _ _) ((hq.mul (continuous_stpn hσ hc hφ n)).intervalIntegrable _ _))
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [neu, Finset.sum_range_succ]; ring
    have e2 : co σ k x * (stp σ k c e)^[n + 1] φ x = ∫ y in e..x, pp σ k √(2 * x) (x - y) * (stp σ k c e)^[n] φ y := by
      rw [Function.iterate_succ_apply', stp, max_eq_left hx, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have e3 : neu σ k c e φ (n + 1) x = neu σ k c e φ n x + (stp σ k c e)^[n] φ x := by simp only [neu, Finset.sum_range_succ]
    rw [mn] at ih ⊢
    rw [e1, e3, e2]
    linear_combination ih

/-- The factorial bound of the steps, on both sides of `e`. -/
theorem stpn_le {φ : ℝ → ℝ} {I : Set ℝ} (hI : OrdConnected I) (he : e ∈ I) {P S : ℝ} (hP : 0 ≤ P) (hS : 0 ≤ S)
    (h1 : ∀ x ∈ I, ∀ y ∈ I, |(co σ k (max x c))⁻¹ * pp σ k √(2 * x) (x - y)| ≤ P) (h2 : ∀ x ∈ I, |φ x| ≤ S) (n : ℕ) :
    ∀ x ∈ I, |(stp σ k c e)^[n] φ x| ≤ S * ((P * |x - e|) ^ n / n.factorial) := by
  induction n with
  | zero => intro x hx; simpa using h2 x hx
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', stp, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    have hc : Continuous fun y : ℝ => P * (S * ((P * |y - e|) ^ n / n.factorial)) := by fun_prop
    calc _ ≤ |∫ y in e..x, P * (S * ((P * |y - e|) ^ n / n.factorial))| := by
          refine intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume) ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun y hy => ?_)) (hc.intervalIntegrable _ _)
          have hy' : y ∈ I := hI.uIcc_subset he hx (uIoc_subset_uIcc hy)
          rw [← mul_assoc, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (h1 x hx y hy') (ih y hy') (abs_nonneg _) hP
      _ = ∫ y in uIoc e x, P * (S * ((P * |y - e|) ^ n / n.factorial)) := by
          rw [intervalIntegral.abs_intervalIntegral_eq, abs_of_nonneg (integral_nonneg fun y => by positivity)]
      _ = P * S * P ^ n / n.factorial * ∫ y in uIoc e x, |y - e| ^ n := by
          rw [← integral_const_mul]; congr 1; funext y; rw [mul_pow]; ring
      _ = _ := by
          rw [integral_pow_abs_sub_uIoc, Nat.factorial_succ]; push_cast
          have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
          have h4 : (n : ℝ) + 1 ≠ 0 := by positivity
          rw [mul_pow P]; field_simp; ring

end PrescribedMean.Right
