/-
The lower bound of `form_limit`, part 7: a frequency outside the list of the right end has a small moment at `s = T`. Green's formula on
`s ≥ T` with the dual solution of `right_dual`, which solves the equation without `V₀` exactly.
-/
import FreeEnd.LowerEnergy

namespace FreeEnd.Lower.Right

open MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Lower.Calc FreeEnd.Lower.Pot FreeEnd.Lower.Energy

/-- The Cauchy-Schwarz inequality. -/
theorem cs_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h1 := hf.integrable_sq
  have h2 := hg.integrable_sq
  have h3 : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have h : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + (-(2 * ∫ x, f x * g x ∂μ)) * t + ∫ x, g x ^ 2 ∂μ := fun t => by
    have h4 : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have h5 : ∫ x, (t * f x - g x) ^ 2 ∂μ = ∫ x, (t * t * f x ^ 2 + -(2 * t) * (f x * g x) + g x ^ 2) ∂μ :=
      integral_congr_ae (.of_forall fun x => by ring)
    have h6 : Integrable (fun x => t * t * f x ^ 2 + -(2 * t) * (f x * g x)) μ := (h1.const_mul _).add (h3.const_mul _)
    rw [h5, integral_add h6 h2, integral_add (h1.const_mul _) (h3.const_mul _), integral_const_mul,
      integral_const_mul] at h4
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

variable {m dn : ℕ} {lam : ℤ} {X c : ℝ} {F : ℝ × ℝ → ℝ}

/-- The dual solution in the variables of the strip. -/
noncomputable def pull (A : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ := A (c ^ 2 * Real.cosh p.1, p.2)

theorem contDiff_pull {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ 2 A) (c : ℝ) : ContDiff ℝ 2 (pull A c) :=
  hA.comp ((contDiff_const.mul (Real.contDiff_cosh.comp contDiff_fst)).prodMk contDiff_snd)

/-- The pulled back solution solves the equation without `V₀`. -/
theorem mixed_pull {A : ℝ × ℝ → ℝ} (hA : IsRight lam A) (c s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    2 * mixed (pull A c) (s, t) + W lam c (s, t) * pull A c (s, t) = 0 := by
  set U := c ^ 2 * Real.cosh s with hU
  have hU0 : 0 ≤ U := mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le
  have h1 := hA.2 U t hU0 ht
  have h2 : HasDerivAt (fun u => deriv (fun x => A (u, x)) t) (mixed A (U, t)) U := by
    have := hasDerivAt_fst hA.1 U t
    rwa [show (fun u => fderiv ℝ A (u, t) (0, 1)) = fun u => deriv (fun x => A (u, x)) t from
      funext fun u => (hasDerivAt_snd hA.1 u t).deriv.symm] at this
  have h3 : HasDerivAt (fun s => c ^ 2 * Real.cosh s) (c ^ 2 * Real.sinh s) s := (Real.hasDerivAt_cosh s).const_mul _
  have h4 : mixed (pull A c) (s, t) = mixed A (U, t) * (c ^ 2 * Real.sinh s) := by
    have h5 : HasDerivAt (fun s => deriv (fun x => A (c ^ 2 * Real.cosh s, x)) t) (mixed A (U, t) * (c ^ 2 * Real.sinh s)) s :=
      HasDerivAt.comp (h₂ := fun u => deriv (fun x => A (u, x)) t) s h2 h3
    exact h5.deriv
  rw [h2.deriv] at h1
  rw [h4]
  have e : W lam c (s, t) = c ^ 2 * Real.sinh s * (Real.sin t * (U * Real.cos t + lam)) / 2 := by simp only [W, hU]; ring
  rw [e]
  change _ + _ * A (U, t) = 0
  linear_combination (c ^ 2 * Real.sinh s / 2) * h1

/-- Green's formula on one slice. -/
theorem green {a : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (ha : ContDiff ℝ 2 a) {s : ℝ} (h0 : F (s, 0) = 0)
    (h1 : F (s, Real.pi) = 0 ∨ ∀ x, a (x, Real.pi) = 0) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..Real.pi, Ft F (s, t) * a (s, t))
      (∫ t in (0 : ℝ)..Real.pi, (mixed F (s, t) * a (s, t) - F (s, t) * mixed a (s, t))) s := by
  set as : ℝ × ℝ → ℝ := fun p => fderiv ℝ a p (1, 0) with has
  have c1 := continuous_Ft hF
  have c2 := mixed_continuous hF
  have c3 := mixed_continuous ha
  have c4 : ContDiff ℝ 1 as := (ha.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have c5 := c4.continuous
  have c6 := ha.continuous
  have c7 := hF.continuous
  have d1 : ∀ s t, HasDerivAt (fun x => a (x, t)) (as (s, t)) s := fun s t =>
    (ha.differentiable (by norm_num) (s, t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  have d2 : ∀ s t, HasDerivAt (fun y => as (s, y)) (mixed a (s, t)) t := fun s t => by
    have e1 := (c4.differentiable (by norm_num) (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have e2 : fderiv ℝ as (s, t) (0, 1) = mixed a (s, t) := by
      have hd : DifferentiableAt ℝ (fderiv ℝ a) (s, t) := (ha.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (s, t)
      have e3 : ∀ v w : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ a p v) (s, t) w = fderiv ℝ (fderiv ℝ a) (s, t) w v := fun v w => by
        rw [fderiv_clm_apply hd (differentiableAt_const v)]; simp
      rw [mixed_eq ha, has, e3, e3]
      exact (ha.contDiffAt.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)
    rw [← e2]; exact e1
  have h2 : HasDerivAt (fun s => ∫ t in (0 : ℝ)..Real.pi, Ft F (s, t) * a (s, t))
      (∫ t in (0 : ℝ)..Real.pi, (mixed F (s, t) * a (s, t) + Ft F (s, t) * as (s, t))) s :=
    hasDerivAt_param (k := fun p => Ft F p * a p) (k' := fun p => mixed F p * a p + Ft F p * as p) (by fun_prop) (by fun_prop)
      (fun s t => (hasDerivAt_fst hF s t).fun_mul (d1 s t)) 0 Real.pi s
  convert h2 using 1
  have i1 : IntervalIntegrable (fun t => mixed F (s, t) * a (s, t)) volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => F (s, t) * mixed a (s, t)) volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t => Ft F (s, t) * as (s, t)) volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_add i1 i3]
  have h3 := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := Real.pi) (u := fun t => F (s, t)) (v := fun t => as (s, t))
    (u' := fun t => Ft F (s, t)) (v' := fun t => mixed a (s, t)) (fun t _ => hasDerivAt_snd hF s t) (fun t _ => d2 s t)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add i3 i2, h0] at h3
  have h4 : F (s, Real.pi) * as (s, Real.pi) = 0 := by
    rcases h1 with h | h
    · rw [h, zero_mul]
    · have := (d1 s Real.pi).deriv
      simp only [h, deriv_const] at this
      rw [← this, mul_zero]
  rw [h4] at h3
  linarith

/-- The mass of the decaying solution on `T < s < S`. -/
theorem decay (hc : 0 < c) {T : ℝ} (hT : T ≤ len c) (S : ℝ) (hTS : T ≤ S) :
    ∫ s in T..S, 1 / (1 + c ^ 2 * Real.cosh s) ≤ len c - T + 2 := by
  have hc2 : 0 < c ^ 2 := by positivity
  have pos : ∀ s, 0 < 1 + c ^ 2 * Real.cosh s := fun s => by have := Real.cosh_pos s; positivity
  have c1 : Continuous fun s => 1 / (1 + c ^ 2 * Real.cosh s) := continuous_const.div (by fun_prop) fun s => (pos s).ne'
  have b1 : ∀ s, 1 / (1 + c ^ 2 * Real.cosh s) ≤ 1 := fun s => (div_le_one (pos s)).2 (by have := Real.cosh_pos s; nlinarith)
  have b2 : ∀ s, 1 / (1 + c ^ 2 * Real.cosh s) ≤ 2 * Real.exp (len c - s) := fun s => by
    rw [div_le_iff₀ (pos s), sq_eq hc, Real.cosh_eq]
    have e1 : Real.exp (len c - s) * (Real.exp (-len c) * Real.exp s) = 1 := by rw [← Real.exp_add, ← Real.exp_add]; simp
    have e2 : 0 < Real.exp (len c - s) * (Real.exp (-len c) * Real.exp (-s)) := by positivity
    have e3 := Real.exp_pos (len c - s)
    nlinarith
  have k1 : ∀ x y : ℝ, x ≤ y → ∫ s in x..y, 1 / (1 + c ^ 2 * Real.cosh s) ≤ y - x := fun x y h => by
    have := intervalIntegral.integral_mono_on (μ := volume) h (c1.intervalIntegrable _ _) (intervalIntegrable_const (c := (1 : ℝ))) fun s _ => b1 s
    simpa using this
  have k2 : ∀ y : ℝ, len c ≤ y → ∫ s in (len c)..y, 1 / (1 + c ^ 2 * Real.cosh s) ≤ 2 := fun y h => by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) h (c1.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s => 2 * Real.exp (len c - s)).intervalIntegrable _ _) fun s _ => b2 s
    have h2 : ∀ s, HasDerivAt (fun s => -2 * Real.exp (len c - s)) (2 * Real.exp (len c - s)) s := fun s => by
      have := (((hasDerivAt_id s).const_sub (len c)).exp).const_mul (-2)
      exact this.congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h2 s)
      ((by fun_prop : Continuous fun s => 2 * Real.exp (len c - s)).intervalIntegrable _ _), sub_self, Real.exp_zero] at h1
    linarith [Real.exp_pos (len c - y)]
  rcases le_total S (len c) with h | h
  · linarith [k1 T S hTS]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (c1.intervalIntegrable T (len c)) (c1.intervalIntegrable (len c) S)]
    linarith [k1 T _ hT, k2 S h]

end FreeEnd.Lower.Right
