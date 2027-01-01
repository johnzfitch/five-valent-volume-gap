/-
The Riemann function of the model equation at the free corner (Lemma 4.1 of "Four Outer Spins at Fixed Differences", `patterns.tex`):
`Q(z)` for the Legendre polynomial `Q` of degree `h`. The distance to the wall is `π - t`, so the corner is `(0, π)`, and all integrals run
from the sides `s = 0` and `t = 0`. The mixed derivative of `Q(z)` is `- κ W₀ Q(z)` with `κ = 4 h (h + 1)`.
-/
import HalfStrip.LocalHardy

namespace HalfStrip.FreeCorner

open MeasureTheory Set Polynomial HalfStrip.Corner

/-- The coefficients of the Legendre polynomial `P_h(1 - 2 z)`. -/
noncomputable def qc (h : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((k : ℝ) * (k + 1) - h * (h + 1)) / (k + 1) ^ 2 * qc h k

theorem qc_succ (h k : ℕ) : ((k : ℝ) + 1) ^ 2 * qc h (k + 1) = ((k : ℝ) * (k + 1) - h * (h + 1)) * qc h k := by
  rw [qc]; have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem qc_zero (h j : ℕ) : qc h (h + 1 + j) = 0 := by
  induction j with
  | zero => rw [add_zero, qc]; simp
  | succ j ih => rw [← add_assoc, qc, ih, mul_zero]

/-- The Legendre polynomial `P_h(1 - 2 z)`. -/
noncomputable def qp (h : ℕ) : ℝ[X] := ∑ k ∈ Finset.range (h + 1), monomial k (qc h k)

theorem coeff_qp (h k : ℕ) : (qp h).coeff k = qc h k := by
  rw [qp, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 fun h' => hk (Finset.mem_range.2 h'))
    exact (qc_zero h j).symm

theorem qp_eval_zero (h : ℕ) : (qp h).eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, coeff_qp, qc]

/-- The differential equation of the Legendre polynomial. -/
theorem qp_ode (h : ℕ) (z : ℝ) : z * (1 - z) * (derivative (derivative (qp h))).eval z + (1 - 2 * z) * (derivative (qp h)).eval z =
    -(h * (h + 1)) * (qp h).eval z := by
  have e : X * derivative (derivative (qp h)) - X * (X * derivative (derivative (qp h))) + derivative (qp h) - 2 * (X * derivative (qp h)) +
      C ((h : ℝ) * (h + 1)) * qp h = 0 := by
    ext k
    have h2 : ∀ p : ℝ[X], (2 * p).coeff k = 2 * p.coeff k := fun p => by
      rw [show (2 : ℝ[X]) = C 2 from rfl, coeff_C_mul]
    rcases k with _ | _ | k
    · have := qc_succ h 0
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_derivative, coeff_qp, h2, coeff_zero]
      push_cast at this ⊢; linarith
    · have := qc_succ h 1
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero, coeff_derivative, coeff_qp, h2, coeff_zero, zero_add]
      push_cast at this ⊢; linarith
    · have := qc_succ h (k + 1 + 1)
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, coeff_qp, h2, coeff_zero]
      push_cast at this ⊢; linarith
  have := congrArg (eval z) e
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_ofNat, eval_zero] at this
  linarith

/-- The variable `z` of the Riemann function; it is symmetric in the two points. -/
noncomputable def zz (p q : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 - q.1 ^ 2) * ((Real.pi - q.2) ^ 2 - (Real.pi - p.2) ^ 2) / ((p.1 ^ 2 + (Real.pi - p.2) ^ 2) * (q.1 ^ 2 + (Real.pi - q.2) ^ 2))

/-- The Riemann function. -/
noncomputable def ker (h : ℕ) (p q : ℝ × ℝ) : ℝ := (qp h).eval (zz p q)

/-- The model of half of the potential at the free corner. -/
noncomputable def fw (h : ℕ) (p : ℝ × ℝ) : ℝ := 4 * (h * (h + 1)) * cw (p.1, Real.pi - p.2)

theorem zz_comm (p q : ℝ × ℝ) : zz p q = zz q p := by
  unfold zz; rw [mul_comm (p.1 ^ 2 + (Real.pi - p.2) ^ 2)]; congr 1; ring

theorem ker_comm (h : ℕ) (p q : ℝ × ℝ) : ker h p q = ker h q p := by rw [ker, zz_comm, ker]

theorem ker_fst (h : ℕ) {p q : ℝ × ℝ} (e : p.1 = q.1) : ker h p q = 1 := by rw [ker, zz, e]; simp [qp_eval_zero]

theorem ker_snd (h : ℕ) {p q : ℝ × ℝ} (e : p.2 = q.2) : ker h p q = 1 := by rw [ker, zz, e]; simp [qp_eval_zero]

theorem measurable_zz : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => zz x.1 x.2 := by unfold zz; fun_prop

theorem measurable_ker (h : ℕ) : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => ker h x.1 x.2 := (qp h).continuous.measurable.comp measurable_zz

@[fun_prop]
theorem measurable_fw (h : ℕ) : Measurable (fw h) := by
  unfold fw; exact (measurable_cw.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, Real.pi - p.2))).const_mul _

theorem zz_mem {p q : ℝ × ℝ} (h1 : 0 ≤ q.1) (h2 : q.1 ≤ p.1) (h3 : q.2 ≤ p.2) (h4 : p.2 ≤ Real.pi) : zz p q ∈ Icc 0 1 := by
  have a1 : q.1 ^ 2 ≤ p.1 ^ 2 := by gcongr
  have a2 : (Real.pi - p.2) ^ 2 ≤ (Real.pi - q.2) ^ 2 := by
    have : 0 ≤ Real.pi - p.2 := by linarith
    gcongr
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity), div_le_one_of_le₀ ?_ (by positivity)⟩
  nlinarith [mul_nonneg (sq_nonneg p.1) (sq_nonneg q.1), mul_nonneg (sq_nonneg (Real.pi - p.2)) (sq_nonneg (Real.pi - q.2)),
    mul_nonneg (sq_nonneg p.1) (sq_nonneg (Real.pi - p.2)), mul_nonneg (sq_nonneg q.1) (sq_nonneg (Real.pi - q.2))]

/-- The Riemann function is bounded. -/
theorem exists_ker_bound (h : ℕ) : ∃ C, 0 ≤ C ∧ ∀ p q : ℝ × ℝ, q ∈ box p.1 p.2 → p.2 ≤ Real.pi → |ker h p q| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (qp h).continuous.continuousOn
  exact ⟨|C|, abs_nonneg _, fun p q hq hp => (hC _ (zz_mem hq.1.1.le hq.1.2 hq.2.2 hp)).trans (le_abs_self _)⟩

section Calculus

variable (h : ℕ) (q : ℝ × ℝ)

/-- The derivative of `z` in `t`. -/
noncomputable def zt (x t : ℝ) : ℝ := 2 * (Real.pi - t) * (x ^ 2 - q.1 ^ 2) * (x ^ 2 + (Real.pi - q.2) ^ 2) /
  ((x ^ 2 + (Real.pi - t) ^ 2) ^ 2 * (q.1 ^ 2 + (Real.pi - q.2) ^ 2))

/-- The derivative of the Riemann function in `t`. -/
noncomputable def kt (x t : ℝ) : ℝ := (derivative (qp h)).eval (zz (x, t) q) * zt q x t

variable {q}

theorem hasDerivAt_zz_snd (hq : q.2 < Real.pi) {x t : ℝ} (ht : t < Real.pi) : HasDerivAt (fun t => zz (x, t) q) (zt q x t) t := by
  have a1 : 0 < Real.pi - t := by linarith
  have a2 : 0 < Real.pi - q.2 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => (Real.pi - t) ^ 2) (-2 * (Real.pi - t)) t := by
    have := ((hasDerivAt_id t).const_sub Real.pi).pow 2
    exact this.congr_deriv (by simp)
  have h2 := ((h1.const_sub ((Real.pi - q.2) ^ 2)).const_mul (x ^ 2 - q.1 ^ 2)).div ((h1.const_add (x ^ 2)).mul_const
    (q.1 ^ 2 + (Real.pi - q.2) ^ 2)) (by positivity)
  refine h2.congr_deriv ?_
  unfold zt; field_simp; ring

theorem hasDerivAt_ker_snd (hq : q.2 < Real.pi) {x t : ℝ} (ht : t < Real.pi) : HasDerivAt (fun t => ker h (x, t) q) (kt h q x t) t :=
  ((qp h).hasDerivAt _).comp t (hasDerivAt_zz_snd hq ht)

theorem hasDerivAt_kt (hq : q.2 < Real.pi) {x t : ℝ} (ht : t < Real.pi) :
    HasDerivAt (fun x => kt h q x t) (-(fw h (x, t) * ker h (x, t) q)) x := by
  have a1 : 0 < Real.pi - t := by linarith
  have a2 : 0 < Real.pi - q.2 := by linarith
  have h0 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h1 := ((h0.sub_const (q.1 ^ 2)).mul_const ((Real.pi - q.2) ^ 2 - (Real.pi - t) ^ 2)).div ((h0.add_const ((Real.pi - t) ^ 2)).mul_const
    (q.1 ^ 2 + (Real.pi - q.2) ^ 2)) (by positivity)
  have h2 := (((h0.sub_const (q.1 ^ 2)).const_mul (2 * (Real.pi - t))).mul (h0.add_const ((Real.pi - q.2) ^ 2))).div
    (((h0.add_const ((Real.pi - t) ^ 2)).pow 2).mul_const (q.1 ^ 2 + (Real.pi - q.2) ^ 2))
    (show (x ^ 2 + (Real.pi - t) ^ 2) ^ 2 * (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ≠ 0 by positivity)
  have h3 := (((derivative (qp h)).hasDerivAt (zz (x, t) q)).comp x h1).mul h2
  refine h3.congr_deriv ?_
  have ode := qp_ode h (zz (x, t) q)
  change _ * _ * zt q x t + (derivative (qp h)).eval (zz (x, t) q) * _ = _
  rw [show fw h (x, t) * ker h (x, t) q = 4 * cw (x, Real.pi - t) * ((h * (h + 1)) * (qp h).eval (zz (x, t) q)) by simp only [fw, ker]; ring,
    show (h * (h + 1)) * (qp h).eval (zz (x, t) q) = -(zz (x, t) q * (1 - zz (x, t) q) * (derivative (derivative (qp h))).eval (zz (x, t) q) +
      (1 - 2 * zz (x, t) q) * (derivative (qp h)).eval (zz (x, t) q)) by rw [ode]; ring]
  generalize (derivative (derivative (qp h))).eval (zz (x, t) q) = A
  generalize (derivative (qp h)).eval (zz (x, t) q) = B
  simp only [zz, zt, cw, Pi.pow_apply, Pi.mul_apply]
  generalize Real.pi - t = y at a1 ⊢
  generalize Real.pi - q.2 = b at a2 ⊢
  generalize q.1 = a
  have n1 : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have n2 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem continuousOn_zz (hq : q.2 < Real.pi) : ContinuousOn (fun p => zz p q) {p | p.2 < Real.pi} := by
  have a2 : 0 < Real.pi - q.2 := by linarith
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
  have a1 : 0 < Real.pi - p.2 := by have : p.2 < Real.pi := hp; linarith
  positivity

theorem continuousOn_fw : ContinuousOn (fw h) {p | p.2 < Real.pi} := by
  refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
  have a1 : 0 < Real.pi - p.2 := by have : p.2 < Real.pi := hp; linarith
  positivity

theorem continuousOn_zt (hq : q.2 < Real.pi) (x : ℝ) : ContinuousOn (zt q x) {t | t < Real.pi} := by
  have a2 : 0 < Real.pi - q.2 := by linarith
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
  have a1 : 0 < Real.pi - t := by have : t < Real.pi := ht; linarith
  positivity

/-- The integral of `κ W₀ Q(z)` over a rectangle. -/
theorem integral_rect (hq : q.2 < Real.pi) {x₀ x₁ t₀ t₁ : ℝ} (hx : x₀ ≤ x₁) (ht : t₀ ≤ t₁) (h1 : t₁ < Real.pi) :
    ∫ p in Ioc x₀ x₁ ×ˢ Ioc t₀ t₁, fw h p * ker h p q = ker h (x₀, t₁) q - ker h (x₀, t₀) q - ker h (x₁, t₁) q + ker h (x₁, t₀) q := by
  have hk : ContinuousOn (fun p => fw h p * ker h p q) {p | p.2 < Real.pi} :=
    (continuousOn_fw h).mul ((qp h).continuous.comp_continuousOn (continuousOn_zz hq))
  have hi : IntegrableOn (fun p => fw h p * ker h p q) (Ioc x₀ x₁ ×ˢ Ioc t₀ t₁) :=
    ((hk.mono fun p hp => lt_of_le_of_lt hp.2.2 h1).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  have e1 : ∀ t ∈ Ioc t₀ t₁, ∫ x in Ioc x₀ x₁, fw h (x, t) * ker h (x, t) q = kt h q x₀ t - kt h q x₁ t := fun t ht' => by
    have ht1 : t < Real.pi := ht'.2.trans_lt h1
    have hc : Continuous fun x => fw h (x, t) * ker h (x, t) q := by
      rw [← continuousOn_univ]
      exact hk.comp (f := fun x : ℝ => (x, t)) (by fun_prop) fun x _ => ht1
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x₀) (b := x₁) (fun x _ => hasDerivAt_kt h hq (x := x) ht1)
      (hc.neg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hx] at this
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioc e1, ← intervalIntegral.integral_of_le ht]
  have hsub : uIcc t₀ t₁ ⊆ {t | t < Real.pi} := by rw [uIcc_of_le ht]; exact fun t ht' => lt_of_le_of_lt ht'.2 h1
  have hkt : ∀ x, IntervalIntegrable (kt h q x) volume t₀ t₁ := fun x =>
    ContinuousOn.intervalIntegrable ((((derivative (qp h)).continuous.comp_continuousOn ((continuousOn_zz hq).comp (f := fun t : ℝ => (x, t))
      (by fun_prop) fun t ht => ht))).mul (continuousOn_zt hq x) |>.mono hsub)
  have e2 : ∀ x, ∫ t in t₀..t₁, kt h q x t = ker h (x, t₁) q - ker h (x, t₀) q := fun x =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht' => hasDerivAt_ker_snd h hq (hsub ht')) (hkt x)
  rw [intervalIntegral.integral_sub (hkt _) (hkt _), e2, e2]
  ring

end Calculus

end HalfStrip.FreeCorner
