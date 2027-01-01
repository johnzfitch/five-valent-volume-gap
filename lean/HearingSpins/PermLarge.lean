/-
For Proposition 4.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): for `E = -κ²` with large `κ` the integral transform is not zero. The solution
with the data `1, -iκ` at `1` is close to `e^{κθ}` at `1 + iθ`, and the integral is dominated by the end `θ = 2π`.
-/
import HearingSpins.PermWeight

namespace HearingSpins.Perm

open Complex Filter Topology Set MeasureTheory PhaseRule PhaseRule.Connection

variable {m n lam ρ : ℝ}

/-- The solution with the data `1, -iκ`. -/
theorem sol_large (m n lam ρ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, 0 < κ → C ≤ κ → ∀ f : ℂ → ℂ, Sol (qL m n lam ρ (-(κ : ℂ) ^ 2)) f → f ((1 : ℝ) : ℂ) = 1 →
    deriv f ((1 : ℝ) : ℂ) = -I * κ → ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖exp (-(κ * θ : ℝ)) * f (((1 : ℝ) : ℂ) + θ * I) - 1‖ ≤ C / κ := by
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcq : Continuous fun θ : ℝ => qL m n lam ρ 0 (((1 : ℝ) : ℂ) + θ * I) :=
    (qL_diff m n lam ρ 0).continuousOn.comp_continuous (by fun_prop) (line_mem one_mem)
  obtain ⟨Q', hQ'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn hcq.continuousOn
  set Q := |Q'|
  have hQ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖qL m n lam ρ 0 (((1 : ℝ) : ℂ) + θ * I)‖ ≤ Q := fun θ hθ => (hQ' θ hθ).trans (le_abs_self _)
  have hQ0 : 0 ≤ Q := abs_nonneg _
  refine ⟨2 * Real.pi * Q, by positivity, fun κ hκ hκC f hf f0 f1 => ?_⟩
  let φ : ℝ → ℂ := fun θ => exp (-(κ * θ : ℝ)) * f (((1 : ℝ) : ℂ) + θ * I)
  let ψ : ℝ → ℂ := fun θ => exp ((κ * θ : ℝ)) * (I * deriv f (((1 : ℝ) : ℂ) + θ * I) - κ * f (((1 : ℝ) : ℂ) + θ * I))
  have hl := fun θ => line_mem one_mem θ
  have g0 := fun θ : ℝ => HasDerivAt.comp θ (hd1 hf.1 (hl θ)) (line_deriv _ θ)
  have g1 := fun θ : ℝ => HasDerivAt.comp θ (hd2 hf.1 (hl θ)) (line_deriv _ θ)
  have c1 : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => ((κ * θ : ℝ) : ℂ)) κ θ := fun θ => by
    simpa using ((hasDerivAt_id θ).const_mul κ).ofReal_comp
  have dφ : ∀ θ : ℝ, HasDerivAt φ (exp (-(2 * κ * θ : ℝ)) * ψ θ) θ := fun θ => by
    refine ((c1 θ).fun_neg.cexp.fun_mul (g0 θ)).congr_deriv ?_
    have : exp (-(2 * κ * θ : ℝ)) * exp ((κ * θ : ℝ)) = exp (-(κ * θ : ℝ)) := by rw [← exp_add]; congr 1; push_cast; ring
    simp only [ψ, Function.comp_apply]
    linear_combination (-(I * deriv f (((1 : ℝ) : ℂ) + θ * I) - κ * f (((1 : ℝ) : ℂ) + θ * I))) * this
  have dψ : ∀ θ : ℝ, HasDerivAt ψ (-qL m n lam ρ 0 (((1 : ℝ) : ℂ) + θ * I) * exp ((2 * κ * θ : ℝ)) * φ θ) θ := fun θ => by
    refine ((c1 θ).cexp.fun_mul (((g1 θ).const_mul I).fun_sub ((g0 θ).const_mul (κ : ℂ)))).congr_deriv ?_
    have : exp ((2 * κ * θ : ℝ)) * exp (-(κ * θ : ℝ)) = exp ((κ * θ : ℝ)) := by rw [← exp_add]; congr 1; push_cast; ring
    simp only [φ, Function.comp_apply]
    rw [hf.2 _ (hl θ)]
    unfold qL
    linear_combination (coeff m n lam ρ (((1 : ℝ) : ℂ) + θ * I) + 0) * f (((1 : ℝ) : ℂ) + θ * I) * this + (exp ((κ * θ : ℝ)) * (coeff m n lam ρ (((1 : ℝ) : ℂ) + θ * I) + -(κ : ℂ) ^ 2) * f (((1 : ℝ) : ℂ) + θ * I)) * I_sq
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun θ => (dφ θ).continuousAt
  have cψ : Continuous ψ := continuous_iff_continuousAt.2 fun θ => (dψ θ).continuousAt
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h2π) cφ.norm.continuousOn
  set M := ‖φ θ₀‖
  have hM : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖φ θ‖ ≤ M := fun θ hθ => hmax hθ
  have hM0 : 0 ≤ M := norm_nonneg _
  have bψ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖ψ θ‖ ≤ Q * M / (2 * κ) * Real.exp (2 * κ * θ) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := ψ) (B := fun θ => Q * M / (2 * κ) * Real.exp (2 * κ * θ))
      (B' := fun θ => Q * M * Real.exp (2 * κ * θ)) cψ.continuousOn (fun θ _ => (dψ θ).hasDerivWithinAt) ?_ (fun θ => ?_) (fun θ hθ => ?_)
    · have : ψ 0 = 0 := by
        simp only [ψ, ofReal_zero, zero_mul, add_zero, mul_zero]
        rw [f0, f1]; linear_combination (-exp 0 * (κ : ℂ)) * I_sq
      rw [this, norm_zero]; positivity
    · have h := (((hasDerivAt_id θ).const_mul (2 * κ)).exp).const_mul (Q * M / (2 * κ))
      refine h.congr_deriv ?_
      simp only [id]; field_simp
    · have hθ' := Ico_subset_Icc_self hθ
      rw [norm_mul, norm_mul, norm_neg, norm_exp, ofReal_re]
      calc _ ≤ Q * Real.exp (2 * κ * θ) * M := by gcongr; exacts [hQ θ hθ', hM θ hθ']
        _ = _ := by ring
  have bφ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖exp (-(2 * κ * θ : ℝ)) * ψ θ‖ ≤ Q * M / (2 * κ) := fun θ hθ => by
    rw [norm_mul, ← ofReal_neg, norm_exp, ofReal_re, Real.exp_neg]
    rw [inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
    exact bψ θ hθ
  have φ0 : φ 0 = 1 := by simp only [φ, ofReal_zero, zero_mul, add_zero, mul_zero]; rw [f0]; simp
  have b1 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖φ θ - 1‖ ≤ Real.pi * Q * M / κ := fun θ hθ => by
    have h := (convex_Icc (0 : ℝ) (2 * Real.pi)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (dφ x).hasDerivWithinAt) bφ (left_mem_Icc.2 h2π) hθ
    rw [φ0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hθ.1] at h
    refine h.trans ?_
    calc Q * M / (2 * κ) * θ ≤ Q * M / (2 * κ) * (2 * Real.pi) := by have := hθ.2; gcongr
      _ = _ := by field_simp
  have hM2 : M ≤ 2 := by
    have h1 := b1 θ₀ hθ₀
    have h2 : M ≤ ‖φ θ₀ - 1‖ + 1 := by simpa using norm_add_le (φ θ₀ - 1) 1
    have h3 : Real.pi * Q * M / κ ≤ M / 2 := by rw [div_le_iff₀ hκ]; nlinarith
    linarith
  intro θ hθ
  refine (b1 θ hθ).trans ?_
  have : Real.pi * Q * M ≤ 2 * Real.pi * Q := by nlinarith [mul_nonneg hπ.le hQ0]
  gcongr

/-- An integral with the factor `e^{κθ}` is dominated by the right end. -/
theorem laplace {s : ℝ} (hs : 0 < s) {J : ℝ → ℂ} (hJ : Continuous J) (hJ0 : J (2 * Real.pi) ≠ 0) (C : ℝ) :
    ∃ K : ℝ, ∀ κ : ℝ, K ≤ κ → ∀ φ : ℝ → ℂ, Continuous φ → (∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖φ θ - 1‖ ≤ C / κ) →
      wi s (fun θ => (Real.exp (κ * θ) : ℂ) * (J θ * φ θ)) ≠ 0 := by
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set j := J (2 * Real.pi)
  have hj : 0 < ‖j‖ := norm_pos_iff.2 hJ0
  obtain ⟨M', hM'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn hJ.continuousOn
  set M := |M'|
  have hM : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖J θ‖ ≤ M := fun θ hθ => (hM' θ hθ).trans (le_abs_self _)
  have hM0 : 0 ≤ M := abs_nonneg _
  obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.1 (hJ.continuousAt (x := 2 * Real.pi)) (‖j‖ / 4) (by positivity)
  set δ := min (d / 2) Real.pi
  have hδ : 0 < δ := lt_min (by positivity) hπ
  have hδd : δ ≤ d / 2 := min_le_left _ _
  have hδπ : δ ≤ Real.pi := min_le_right _ _
  set N := M + 2 * ‖j‖
  have iw := wt_int hs
  set A := ∫ θ in (0 : ℝ)..2 * Real.pi, wt s θ
  set a := ∫ θ in (2 * Real.pi - δ / 2)..2 * Real.pi, wt s θ
  have hsub : uIcc (2 * Real.pi - δ / 2) (2 * Real.pi) ⊆ uIcc 0 (2 * Real.pi) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le h2π]; exact Icc_subset_Icc_left (by linarith)
  have ha : 0 < a := intervalIntegral.intervalIntegral_pos_of_pos_on (iw.mono_set hsub)
    (fun θ hθ => Real.rpow_pos_of_pos (sin_pos' ⟨by linarith [hθ.1], hθ.2⟩) _) (by linarith)
  have hwt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ wt s θ := fun θ hθ => Real.rpow_nonneg (sin_nonneg' hθ) _
  have hlim : Tendsto (fun κ : ℝ => ‖j‖ / 2 * a * Real.exp (δ / 2 * κ)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))).const_mul_atTop (by positivity)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hlim.eventually_gt_atTop (N * A))
  refine ⟨max (max 1 K₁) (4 * M * C / ‖j‖), fun κ hκ φ hφ hb h0 => ?_⟩
  have k1 : 1 ≤ κ := (le_max_left _ _).trans ((le_max_left _ _).trans hκ)
  have k2 : K₁ ≤ κ := (le_max_right _ _).trans ((le_max_left _ _).trans hκ)
  have k3 : 4 * M * C / ‖j‖ ≤ κ := (le_max_right _ _).trans hκ
  have hκ0 : 0 < κ := by linarith
  have k4 : M * (C / κ) ≤ ‖j‖ / 4 := by
    rw [div_le_iff₀ hj] at k3
    rw [mul_div_assoc', div_le_iff₀ hκ0]; linarith
  have p0 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖J θ * φ θ - j‖ ≤ ‖J θ - j‖ + ‖j‖ / 4 := fun θ hθ => by
    have e : J θ * φ θ - j = (J θ - j) + J θ * (φ θ - 1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact (mul_le_mul (hM θ hθ) (hb θ hθ) (norm_nonneg _) hM0).trans k4
  have hN : 0 ≤ N := by positivity
  have p1 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Real.exp (κ * θ) * ‖J θ * φ θ - j‖ ≤ ‖j‖ / 2 * Real.exp (κ * θ) + N * Real.exp (κ * (2 * Real.pi - δ)) := fun θ hθ => by
    have h1 := p0 θ hθ
    have e0 := Real.exp_pos (κ * θ)
    have e1 := Real.exp_pos (κ * (2 * Real.pi - δ))
    rcases le_total (2 * Real.pi - δ) θ with h | h
    · have h2 : ‖J θ - j‖ < ‖j‖ / 4 := by
        have := hd' (x := θ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.2])
        rwa [dist_eq_norm] at this
      have h3 : ‖J θ * φ θ - j‖ ≤ ‖j‖ / 2 := by linarith
      nlinarith [mul_nonneg hN e1.le]
    · have h2 : ‖J θ * φ θ - j‖ ≤ N := by
        have := norm_sub_le (J θ) j
        have := hM θ hθ
        show _ ≤ M + 2 * ‖j‖
        linarith
      have h3 : Real.exp (κ * θ) ≤ Real.exp (κ * (2 * Real.pi - δ)) := Real.exp_le_exp.2 (by gcongr)
      have := mul_le_mul h3 h2 (norm_nonneg _) e1.le
      nlinarith [mul_nonneg hj.le e0.le]
  have cE : Continuous fun θ : ℝ => Real.exp (κ * θ) := by fun_prop
  have iE := iw.mul_continuousOn (cE.continuousOn (s := uIcc 0 (2 * Real.pi)))
  set Z := ∫ θ in (0 : ℝ)..2 * Real.pi, wt s θ * Real.exp (κ * θ)
  have hZ : a * Real.exp (κ * (2 * Real.pi - δ / 2)) ≤ Z := by
    calc a * Real.exp (κ * (2 * Real.pi - δ / 2)) = ∫ θ in (2 * Real.pi - δ / 2)..2 * Real.pi, wt s θ * Real.exp (κ * (2 * Real.pi - δ / 2)) :=
          (intervalIntegral.integral_mul_const _ _).symm
      _ ≤ ∫ θ in (2 * Real.pi - δ / 2)..2 * Real.pi, wt s θ * Real.exp (κ * θ) := by
          refine intervalIntegral.integral_mono_on (by linarith) ((iw.mono_set hsub).mul_const _) (iE.mono_set hsub) fun θ hθ => ?_
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hθ.1 hκ0.le)) (hwt θ ⟨by linarith [hθ.1], hθ.2⟩)
      _ ≤ Z := by
          refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl ?_ iE
          refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun θ hθ => ?_)
          exact mul_nonneg (hwt θ (Ioc_subset_Icc_self hθ)) (Real.exp_pos _).le
  have cG : Continuous fun θ : ℝ => (Real.exp (κ * θ) : ℂ) * (J θ * φ θ) := by fun_prop
  have cj : Continuous fun θ : ℝ => (Real.exp (κ * θ) : ℂ) * j := by fun_prop
  have hdiff : wi s (fun θ => (Real.exp (κ * θ) : ℂ) * (J θ * φ θ)) - (Z : ℂ) * j =
      ∫ θ in (0 : ℝ)..2 * Real.pi, (wt s θ : ℂ) * ((Real.exp (κ * θ) : ℂ) * (J θ * φ θ - j)) := by
    have e : (Z : ℂ) * j = ∫ θ in (0 : ℝ)..2 * Real.pi, (wt s θ : ℂ) * ((Real.exp (κ * θ) : ℂ) * j) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      push_cast; ring
    rw [e]; unfold wi
    rw [← intervalIntegral.integral_sub (wi_int hs cG) (wi_int hs cj)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring
  have hZ0 : 0 ≤ Z := (by positivity : 0 ≤ a * Real.exp (κ * (2 * Real.pi - δ / 2))).trans hZ
  have hup : Z * ‖j‖ ≤ ‖j‖ / 2 * Z + N * Real.exp (κ * (2 * Real.pi - δ)) * A := by
    have h1 : Z * ‖j‖ = ‖∫ θ in (0 : ℝ)..2 * Real.pi, (wt s θ : ℂ) * ((Real.exp (κ * θ) : ℂ) * (J θ * φ θ - j))‖ := by
      rw [← hdiff, h0, zero_sub, norm_neg, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hZ0]
    have i1 : IntervalIntegrable (fun θ => ‖j‖ / 2 * (wt s θ * Real.exp (κ * θ)) + N * Real.exp (κ * (2 * Real.pi - δ)) * wt s θ) volume 0 (2 * Real.pi) :=
      (iE.const_mul _).add (iw.const_mul _)
    rw [h1]
    refine (intervalIntegral.norm_integral_le_of_norm_le h2π (Eventually.of_forall fun θ hθ => ?_) i1).trans_eq ?_
    · have hθ' := Ioc_subset_Icc_self hθ
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hwt θ hθ'), abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left (p1 θ hθ') (hwt θ hθ')).trans_eq ?_
      ring
    · rw [intervalIntegral.integral_add (iE.const_mul _) (iw.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h3 := hK₁ κ k2
  have e2 : Real.exp (κ * (2 * Real.pi - δ / 2)) = Real.exp (δ / 2 * κ) * Real.exp (κ * (2 * Real.pi - δ)) := by rw [← Real.exp_add]; congr 1; ring
  have e1 := Real.exp_pos (κ * (2 * Real.pi - δ))
  have h4 : ‖j‖ / 2 * Z ≤ N * A * Real.exp (κ * (2 * Real.pi - δ)) := by linarith
  have h5 := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ ‖j‖ / 2)
  rw [e2] at h5
  have h6 := mul_lt_mul_of_pos_right h3 e1
  linarith

end HearingSpins.Perm
