/-
"Which Ends of the Strip Are Free?" (`uniform_gap/growth/strip/ends.tex`), Section 3, the right equation: the arc solutions.
For real `κ` with `λ = 2 - 2κ` and `j ≥ 0` the integral over `|θ| < t` of
`e^{-U (e^{iθ} - cos t) / 2} e^{i(κ + j)θ} (cos θ - cos t)^j` solves the equation, vanishes at `t = 0` and is `O(1 / √(1 + U))`.
It replaces the disk integrals and the fractional powers of the paper: `p = i (e^{iθ} - cos t)` is a contour in the upper half plane.
-/
import FreeEnd.RightWaveSol

namespace FreeEnd.RightWave

open MeasureTheory Set intervalIntegral Complex

/-- The integrand on the fixed interval `|x| < 1`, with `θ = t x`. -/
noncomputable def arc (κ : ℝ) (j : ℕ) (u t x : ℂ) : ℂ :=
  t * (cexp (-u * (cexp (I * (t * x)) - cos t) / 2) * cexp (I * ((κ + j) * (t * x))) * (cos (t * x) - cos t) ^ j)

/-- The derivative of `arc` in `t`. -/
noncomputable def arcT (κ : ℝ) (j : ℕ) (u t x : ℂ) : ℂ :=
  cexp (-u * (cexp (I * (t * x)) - cos t) / 2) * cexp (I * ((κ + j) * (t * x))) *
    ((cos (t * x) - cos t) ^ j + t * ((-u / 2 * (I * x * cexp (I * (t * x)) + sin t) + I * ((κ + j) * x)) * (cos (t * x) - cos t) ^ j +
      j * (cos (t * x) - cos t) ^ (j - 1) * (sin t - x * sin (t * x))))

/-- The mixed derivative of `arc`. -/
noncomputable def arcUT (κ : ℝ) (j : ℕ) (u t x : ℂ) : ℂ :=
  -(cexp (I * (t * x)) - cos t) / 2 * arcT κ j u t x +
    cexp (-u * (cexp (I * (t * x)) - cos t) / 2) * cexp (I * ((κ + j) * (t * x))) *
      (t * (-1 / 2 * (I * x * cexp (I * (t * x)) + sin t) * (cos (t * x) - cos t) ^ j))

/-- The primitive in `x` of the equation for `arc`. -/
noncomputable def arcG (κ : ℝ) (j : ℕ) (u t x : ℂ) : ℂ :=
  cexp (-u * (cexp (I * (t * x)) - cos t) / 2) * cexp (I * ((κ + j) * (t * x))) * (cos (t * x) - cos t) ^ j *
    (2 * I * sin t - 2 * x * (cexp (I * (t * x)) - cos t))

theorem arc_hasDerivAt_t (κ : ℝ) (j : ℕ) (u t x : ℂ) : HasDerivAt (fun s => arc κ j u s x) (arcT κ j u t x) t := by
  have h0 : HasDerivAt (fun s : ℂ => s * x) x t := by simpa using (hasDerivAt_id t).mul_const x
  have h1 := (((h0.const_mul I).cexp.sub (hasDerivAt_cos t)).const_mul (-u)).div_const 2
  have h2 := (h0.const_mul ((κ : ℂ) + j)).const_mul I
  have h3 := (h0.ccos.sub (hasDerivAt_cos t)).pow j
  refine ((hasDerivAt_id t).mul ((h1.cexp.mul h2.cexp).mul h3)).congr_deriv ?_
  simp only [arcT, id, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  ring

theorem arc_hasDerivAt_u (κ : ℝ) (j : ℕ) (u t x : ℂ) : HasDerivAt (fun v => arcT κ j v t x) (arcUT κ j u t x) u := by
  have h1 := (((hasDerivAt_id u).neg.mul_const (cexp (I * (t * x)) - cos t)).div_const 2).cexp.mul_const (cexp (I * ((κ + j) * (t * x))))
  have h2 := ((((((hasDerivAt_id u).neg.div_const 2).mul_const (I * x * cexp (I * (t * x)) + sin t)).add_const
    (I * ((κ + j) * x))).mul_const ((cos (t * x) - cos t) ^ j)).add_const
    (j * (cos (t * x) - cos t) ^ (j - 1) * (sin t - x * sin (t * x)))).const_mul t
  refine (h1.mul (h2.const_add ((cos (t * x) - cos t) ^ j))).congr_deriv ?_
  simp only [arcUT, arcT, id, Pi.neg_apply]
  ring

theorem arc_hasDerivAt_x (κ : ℝ) (j : ℕ) (u t x : ℂ) : HasDerivAt (fun x => arcG κ j u t x)
    (4 * arcUT κ j u t x + sin t * (u * cos t + (2 - 2 * κ)) * arc κ j u t x) x := by
  have h0 : HasDerivAt (fun x : ℂ => t * x) t x := by simpa using (hasDerivAt_id x).const_mul t
  have he := (h0.const_mul I).cexp.sub_const (cos t)
  have h1 := (he.const_mul (-u)).div_const 2
  have h2 := (h0.const_mul ((κ : ℂ) + j)).const_mul I
  have h3 := (h0.ccos.sub_const (cos t)).pow j
  have h4 := (((hasDerivAt_id x).const_mul 2).mul he).const_sub (2 * I * sin t)
  refine (((h1.cexp.mul h2.cexp).mul h3).mul h4).congr_deriv ?_
  simp only [arcUT, arcT, arc, id, Pi.pow_apply, Pi.mul_apply]
  have hY : (j : ℂ) * (cos (t * x) - cos t) ^ (j - 1) * (cos (t * x) - cos t) = j * (cos (t * x) - cos t) ^ j := by
    cases j with
    | zero => simp
    | succ j => rw [Nat.add_sub_cancel]; ring
  have hE : cexp (I * (t * x)) = cos (t * x) + I * sin (t * x) := by rw [mul_comm I, exp_mul_I]; ring
  generalize cexp (-u * (cexp (I * (t * x)) - cos t) / 2) = P at *
  generalize cexp (I * ((κ + j) * (t * x))) = q at *
  rw [hE]
  generalize (cos (t * x) - cos t) ^ (j - 1) = Y at *
  generalize (cos (t * x) - cos t) ^ j = X at *
  linear_combination (2 * P * q * t * sin t) * hY -
    P * sin t * X * q * t * (cos (t * x) * u + I * sin (t * x) * u - 2 * j - 2 * κ) * I_sq

theorem arc_contDiff (κ : ℝ) (j : ℕ) : ContDiff ℝ 3 fun p : (ℝ × ℝ) × ℝ => arc κ j p.1.1 p.1.2 p.2 := by
  have h1 : ContDiff ℝ 3 fun p : (ℝ × ℝ) × ℝ => (p.1.1 : ℂ) := ofRealCLM.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ 3 fun p : (ℝ × ℝ) × ℝ => (p.1.2 : ℂ) := ofRealCLM.contDiff.comp (by fun_prop)
  have h3 : ContDiff ℝ 3 fun p : (ℝ × ℝ) × ℝ => (p.2 : ℂ) := ofRealCLM.contDiff.comp (by fun_prop)
  have h4 : ContDiff ℝ 3 fun p : (ℝ × ℝ) × ℝ => cos (p.1.2 * p.2) := (contDiff_cos.restrict_scalars ℝ).comp (h2.mul h3)
  have h5 : ContDiff ℝ 3 fun p : (ℝ × ℝ) × ℝ => cos (p.1.2 : ℂ) := (contDiff_cos.restrict_scalars ℝ).comp h2
  unfold arc
  exact h2.mul ((((h1.neg.mul (((contDiff_const.mul (h2.mul h3)).cexp).sub h5)).div_const 2).cexp.mul
    ((contDiff_const.mul (contDiff_const.mul (h2.mul h3))).cexp)).mul ((h4.sub h5).pow j))

theorem arc_isRight {κ : ℝ} (j : ℕ) {lam : ℤ} (h : (lam : ℝ) = 2 - 2 * κ) :
    IsRight lam fun p => (∫ x in (-1 : ℝ)..1, arc κ j p.1 p.2 x).re := by
  have hl : (lam : ℂ) = 2 - 2 * κ := by exact_mod_cast congrArg ofReal h
  refine isRight_integral (F := fun u t x => arc κ j u t x) (Ft := fun u t x => arcT κ j u t x) (FUt := fun u t x => arcUT κ j u t x)
    (G := fun u t x => arcG κ j u t x) (arc_contDiff κ j) (fun u t x => (arc_hasDerivAt_t κ j u t x).comp_ofReal)
    (fun u t x => (arc_hasDerivAt_u κ j u t x).comp_ofReal) (fun u t x => ?_) fun u t => ?_
  · rw [hl, ofReal_sin, ofReal_cos]
    exact (arc_hasDerivAt_x κ j u t x).comp_ofReal
  · have e1 : cexp (I * t) = cos t + I * sin t := by rw [mul_comm I, exp_mul_I]; ring
    have e2 : cexp (-(I * t)) = cos t - I * sin t := by rw [← mul_neg, mul_comm I, exp_mul_I, cos_neg, sin_neg]; ring
    simp only [arcG]
    push_cast
    simp only [mul_one, mul_neg, e1, e2]
    ring

/-! ### The bound -/

theorem sq_le_cos_sub {t y : ℝ} (ht : t ≤ Real.pi) (h0 : 0 ≤ y) (hy : y ≤ t) :
    2 * (y / Real.pi) ^ 2 ≤ Real.cos (t - y) - Real.cos t := by
  have hp := Real.pi_pos
  have h1 : y / Real.pi ≤ Real.sin (y / 2) := by
    have := Real.mul_le_sin (x := y / 2) (by linarith) (by linarith)
    calc y / Real.pi = 2 / Real.pi * (y / 2) := by field_simp
      _ ≤ _ := this
  have h2 : Real.sin (y / 2) ≤ Real.sin (t - y / 2) := by
    rcases le_total (t - y / 2) (Real.pi / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
    · rw [← Real.sin_pi_sub (t - y / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h3 : Real.cos (t - y) - Real.cos t = 2 * (Real.sin (t - y / 2) * Real.sin (y / 2)) := by
    have e1 : t - y = (t - y / 2) - y / 2 := by ring
    have e2 : Real.cos t = Real.cos ((t - y / 2) + y / 2) := by congr 1; ring
    rw [e2, e1, Real.cos_sub, Real.cos_add]
    ring
  have h4 : 0 ≤ y / Real.pi := by positivity
  rw [h3]
  nlinarith [mul_le_mul (h1.trans h2) h1 h4 ((h4.trans h1).trans h2)]

theorem integral_gauss_le {b : ℝ} (hb : 0 < b) {c d : ℝ} (hcd : c ≤ d) : ∫ y in c..d, Real.exp (-b * y ^ 2) ≤ √(Real.pi / b) := by
  rw [integral_of_le hcd, ← integral_gaussian]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb) (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)

theorem norm_arc (κ : ℝ) (j : ℕ) {U t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖arc κ j U t x‖ = t * (Real.exp (-U * (Real.cos (t * x) - Real.cos t) / 2) * |Real.cos (t * x) - Real.cos t| ^ j) := by
  have e1 : cexp (I * (t * x)) = (Real.cos (t * x) : ℂ) + (Real.sin (t * x) : ℝ) * I := by
    rw [mul_comm I, exp_mul_I]; push_cast; ring
  have e2 : -(U : ℂ) * (cexp (I * (t * x)) - cos t) / 2 =
      ((-U * (Real.cos (t * x) - Real.cos t) / 2 : ℝ) : ℂ) + ((-U * Real.sin (t * x) / 2 : ℝ) : ℂ) * I := by
    rw [e1]; push_cast; ring
  have e3 : I * (((κ : ℂ) + j) * (t * x)) = (((κ + j) * (t * x) : ℝ) : ℂ) * I := by push_cast; ring
  have e4 : cos ((t : ℂ) * x) - cos t = ((Real.cos (t * x) - Real.cos t : ℝ) : ℂ) := by push_cast; ring
  rw [arc, norm_mul, norm_mul, norm_mul, norm_pow, e2, e3, e4, norm_exp_ofReal_mul_I, exp_add, norm_mul, norm_exp_ofReal_mul_I, norm_real,
    norm_real, ← ofReal_exp, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht, Real.abs_exp]
  ring

theorem norm_arc_le (κ : ℝ) (j : ℕ) {U t x : ℝ} (hU : 0 ≤ U) (ht : t ∈ Icc 0 Real.pi) (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖arc κ j U t x‖ ≤ 2 ^ j * Real.exp 1 * (t * Real.exp (-((1 + U) / Real.pi ^ 2) * (t - t * x) ^ 2) +
      t * Real.exp (-((1 + U) / Real.pi ^ 2) * (t + t * x) ^ 2)) := by
  have hp := Real.pi_pos
  obtain ⟨h0, h1⟩ := ht
  have hax : |x| ≤ 1 := abs_le.2 hx
  set y := t * (1 - |x|) with hy
  have y0 : 0 ≤ y := mul_nonneg h0 (by linarith)
  have y1 : y ≤ t := by nlinarith [mul_nonneg h0 (abs_nonneg x)]
  have hc : Real.cos (t * x) = Real.cos (t - y) := by
    rw [hy, show t - t * (1 - |x|) = t * |x| by ring]
    rcases abs_cases x with h | h <;> rw [h.1]
    rw [mul_neg, Real.cos_neg]
  have hs := sq_le_cos_sub h1 y0 y1
  have hy2 : (y / Real.pi) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff₀ (by positivity), div_le_one hp]; linarith
  have hz : Real.exp (-((1 + U) / Real.pi ^ 2) * y ^ 2) ≤ Real.exp (-((1 + U) / Real.pi ^ 2) * (t - t * x) ^ 2) +
      Real.exp (-((1 + U) / Real.pi ^ 2) * (t + t * x) ^ 2) := by
    rcases abs_cases x with h | h
    · rw [hy, h.1, show t * (1 - x) = t - t * x by ring]; linarith [Real.exp_pos (-((1 + U) / Real.pi ^ 2) * (t + t * x) ^ 2)]
    · rw [hy, h.1, show t * (1 - -x) = t + t * x by ring]; linarith [Real.exp_pos (-((1 + U) / Real.pi ^ 2) * (t - t * x) ^ 2)]
  have h2 : Real.exp (-U * (Real.cos (t * x) - Real.cos t) / 2) ≤ Real.exp 1 * Real.exp (-((1 + U) / Real.pi ^ 2) * y ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp, hc]
    have : (1 + U) / Real.pi ^ 2 * y ^ 2 = (1 + U) * (y / Real.pi) ^ 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hs hU]
  have h3 : |Real.cos (t * x) - Real.cos t| ^ j ≤ 2 ^ j := by
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) j <;>
      linarith [Real.cos_le_one (t * x), Real.neg_one_le_cos (t * x), Real.cos_le_one t, Real.neg_one_le_cos t]
  rw [norm_arc κ j h0]
  calc _ ≤ t * (Real.exp 1 * Real.exp (-((1 + U) / Real.pi ^ 2) * y ^ 2) * 2 ^ j) := by gcongr
    _ ≤ t * (Real.exp 1 * (Real.exp (-((1 + U) / Real.pi ^ 2) * (t - t * x) ^ 2) +
      Real.exp (-((1 + U) / Real.pi ^ 2) * (t + t * x) ^ 2)) * 2 ^ j) := by gcongr
    _ = _ := by ring

theorem arc_bound (κ : ℝ) (j : ℕ) {U t : ℝ} (hU : 0 ≤ U) (ht : t ∈ Icc 0 Real.pi) :
    |(∫ x in (-1 : ℝ)..1, arc κ j U t x).re| ≤ 2 ^ j * Real.exp 1 * (2 * √(Real.pi ^ 3)) / √(1 + U) := by
  have hp := Real.pi_pos
  have hb : 0 < (1 + U) / Real.pi ^ 2 := by positivity
  set b := (1 + U) / Real.pi ^ 2
  have c1 : Continuous fun x : ℝ => t * Real.exp (-b * (t - t * x) ^ 2) := by fun_prop
  have c2 : Continuous fun x : ℝ => t * Real.exp (-b * (t + t * x) ^ 2) := by fun_prop
  have e : √(Real.pi / b) = √(Real.pi ^ 3) / √(1 + U) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    simp only [b]
    field_simp
  have i1 : ∫ x in (-1 : ℝ)..1, t * Real.exp (-b * (t - t * x) ^ 2) ≤ √(Real.pi / b) := by
    rw [intervalIntegral.integral_const_mul, mul_integral_comp_sub_mul (f := fun y => Real.exp (-b * y ^ 2))]
    exact integral_gauss_le hb (by linarith [ht.1])
  have i2 : ∫ x in (-1 : ℝ)..1, t * Real.exp (-b * (t + t * x) ^ 2) ≤ √(Real.pi / b) := by
    rw [intervalIntegral.integral_const_mul, mul_integral_comp_add_mul (f := fun y => Real.exp (-b * y ^ 2))]
    exact integral_gauss_le hb (by linarith [ht.1])
  calc _ ≤ ‖∫ x in (-1 : ℝ)..1, arc κ j U t x‖ := abs_re_le_norm _
    _ ≤ ∫ x in (-1 : ℝ)..1, 2 ^ j * Real.exp 1 * (t * Real.exp (-b * (t - t * x) ^ 2) + t * Real.exp (-b * (t + t * x) ^ 2)) :=
      norm_integral_le_of_norm_le (by norm_num) (Filter.Eventually.of_forall fun x hx => norm_arc_le κ j hU ht ⟨hx.1.le, hx.2⟩)
        ((continuous_const.mul (c1.add c2)).intervalIntegrable _ _)
    _ ≤ 2 ^ j * Real.exp 1 * (√(Real.pi / b) + √(Real.pi / b)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
      gcongr
    _ = _ := by rw [e]; ring

/-! ### The trace at `t = π` and the initial data -/

theorem arc_pi (n j : ℕ) (U : ℝ) : ∫ x in (-1 : ℝ)..1, arc (n + 1 : ℕ) j U Real.pi x = 0 := by
  let g : ℝ → ℂ := fun θ => cexp (-U * (cexp (I * θ) - cos Real.pi) / 2) * cexp (I * ((((n + 1 : ℕ) : ℝ) + j) * θ)) * (cos θ - cos Real.pi) ^ j
  let φ : ℂ → ℂ := fun z => cexp (-U * (z + 1) / 2) * z ^ n * ((1 + z) ^ 2 / 2) ^ j
  have h1 : ∫ x in (-1 : ℝ)..1, arc (n + 1 : ℕ) j U Real.pi x = ∫ θ in (-Real.pi)..Real.pi, g θ := by
    have := intervalIntegral.smul_integral_comp_mul_left (a := -1) (b := 1) g Real.pi
    rw [mul_neg, mul_one] at this
    rw [← this, ← intervalIntegral.integral_smul]
    refine integral_congr fun x _ => ?_
    simp [arc, g]
  have hg : ∀ θ : ℝ, deriv (circleMap 0 1) θ • φ (circleMap 0 1 θ) = I * g θ := by
    intro θ
    have e0 : circleMap 0 1 θ = cexp (I * θ) := by simp [circleMap, mul_comm]
    have e1 : cexp (I * ((((n + 1 : ℕ) : ℝ) + j) * θ)) = cexp (I * θ) ^ (n + 1) * cexp (I * θ) ^ j := by
      rw [← pow_add, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : (1 + cexp (I * θ)) ^ 2 / 2 = cexp (I * θ) * (cos θ + 1) := by
      have : cexp (I * θ) * cexp (-(I * θ)) = 1 := by rw [← Complex.exp_add]; simp
      rw [Complex.cos, show (θ : ℂ) * I = I * θ by ring, show -(θ : ℂ) * I = -(I * θ) by ring]
      linear_combination (-1 / 2) * this
    rw [deriv_circleMap, e0]
    simp only [φ, g, smul_eq_mul, e1, e2, mul_pow, cos_pi, sub_neg_eq_add]
    ring
  have h2 : ∮ z in C(0, 1), φ z = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one countable_empty ?_ fun z _ => ?_
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableAt (by fun_prop)
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro θ
    have e0 : cexp (I * ((θ + 2 * Real.pi : ℝ) : ℂ)) = cexp (I * θ) := by
      rw [show I * ((θ + 2 * Real.pi : ℝ) : ℂ) = I * θ + 2 * Real.pi * I by push_cast; ring, exp_periodic]
    have e1 : ∀ θ : ℝ, cexp (I * ((((n + 1 : ℕ) : ℝ) + j) * θ)) = cexp (I * θ) ^ (n + 1 + j) := fun θ => by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : cos ((θ + 2 * Real.pi : ℝ) : ℂ) = cos θ := by push_cast; exact cos_add_two_pi _
    simp only [g, e0, e1, e2]
  rw [circleIntegral, integral_congr (g := fun θ => I * g θ) fun θ _ => hg θ, intervalIntegral.integral_const_mul] at h2
  have h3 := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h3
  rw [h1, ← h3]
  exact (mul_eq_zero.1 h2).resolve_left I_ne_zero

/-- The initial data of the arc solutions. -/
noncomputable def arcData (κ : ℝ) (j : ℕ) (t : ℝ) : ℝ := ∫ θ in (-t)..t, Real.cos ((κ + j) * θ) * (Real.cos θ - Real.cos t) ^ j

theorem arc_zero (κ : ℝ) (j : ℕ) (t : ℝ) : (∫ x in (-1 : ℝ)..1, arc κ j (0 : ℝ) t x).re = arcData κ j t := by
  have h : ∀ x : ℝ, (arc κ j (0 : ℝ) t x).re = t * (Real.cos ((κ + j) * (t * x)) * (Real.cos (t * x) - Real.cos t) ^ j) := by
    intro x
    have e3 : I * (((κ : ℂ) + j) * (t * x)) = (((κ + j) * (t * x) : ℝ) : ℂ) * I := by push_cast; ring
    have e4 : (cos ((t : ℂ) * x) - cos t) ^ j = (((Real.cos (t * x) - Real.cos t) ^ j : ℝ) : ℂ) := by push_cast; ring
    rw [arc, e3, e4, re_ofReal_mul, re_mul_ofReal]
    simp only [ofReal_zero, neg_zero, zero_mul, zero_div, Complex.exp_zero, one_mul, exp_ofReal_mul_I_re]
  have hc : Continuous fun x : ℝ => arc κ j (0 : ℝ) t x := (arc_contDiff κ j).continuous.comp (f := fun x : ℝ => ((0, t), x)) (by fun_prop)
  have h1 := reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) (-1) 1)
  simp only [reCLM_apply] at h1
  rw [← h1, integral_congr fun x _ => h x, intervalIntegral.integral_const_mul,
    mul_integral_comp_mul_left (f := fun θ => Real.cos ((κ + j) * θ) * (Real.cos θ - Real.cos t) ^ j), arcData, mul_neg, mul_one]

theorem arcData_mem {κ : ℝ} (j : ℕ) {lam : ℤ} (h : (lam : ℝ) = 2 - 2 * κ) {q : Prop} (hq : q → ∃ n : ℕ, κ = (n + 1 : ℕ)) :
    arcData κ j ∈ sol lam True q := by
  refine ⟨_, arc_isRight j h, fun _ U _ => ?_, fun hh U _ => ?_, fun t _ => arc_zero κ j t, _, fun U hU t ht => arc_bound κ j hU ht⟩
  · simp [arc]
  · obtain ⟨n, rfl⟩ := hq hh
    simp only [arc_pi, zero_re]

end FreeEnd.RightWave
