/-
"The Sharp Five-Valent Gap at Common Spin One Half", Lemma 4.1: the right phase is `2 S(r) - S(2r)`.
-/
import SharpHalfGap.LemmaMatch
import SharpHalfGap.PhaseBack
import SharpHalfGap.PhaseConst

namespace SharpHalfGap

open MeasureTheory Set Filter Topology

variable {d : ℕ} {w : ℝ}

lemma coefB_deriv (hd : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (coefB d) (-(Real.exp (-(d * y)) / (1 - Real.exp (-(d * y))))) y := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Real.exp (-(d * y)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h2 : HasDerivAt (fun y : ℝ => 1 - Real.exp (-(d * y))) (d * Real.exp (-(d * y))) y := by
    refine ((((hasDerivAt_id y).const_mul (d : ℝ)).neg.exp).const_sub 1).congr_deriv ?_
    simp; ring
  refine ((h2.log (by linarith)).const_mul (-(1 / (d : ℝ)))).congr_deriv ?_
  field_simp

/-- `φ_b` satisfies its equation in the classical sense for `y > 0`. -/
lemma phi_deriv (hd : 1 ≤ d) (w : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (angle sinSq (coefB d) w) (angRhs sinSq (coefB d) w y (angle sinSq (coefB d) w y)) y ∧
      ContinuousOn (fun s => angRhs sinSq (coefB d) w s (angle sinSq (coefB d) w s)) (Ioi 0) := by
  obtain ⟨h1, h2⟩ := (coefB_coef hd).angle_sol trigR w
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = angle sinSq (coefB d) w := ⟨_, rfl⟩
  rw [← hφ] at h1 h2 ⊢
  have cb : ContinuousOn (coefB d) (Ioi 0) := fun s hs => (coefB_deriv hd hs).continuousAt.continuousWithinAt
  have cφ : ContinuousOn φ (Ioi 0) := h1.mono Ioi_subset_Ici_self
  have cc : ContinuousOn (fun s => angRhs sinSq (coefB d) w s (φ s)) (Ioi 0) := by
    unfold angRhs sinSq; fun_prop
  refine ⟨?_, cc⟩
  have hd' := intervalIntegral.integral_hasDerivAt_right (h2 y hy.le).1
    (cc.stronglyMeasurableAtFilter isOpen_Ioi y hy) (cc.continuousAt (Ioi_mem_nhds hy))
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with s hs
  exact (h2 s (le_of_lt hs)).2

/-- `U` in the backwards coordinate. -/
noncomputable def bU (d : ℕ) (w y : ℝ) : ℝ :=
  fF (w / d) (Real.exp (-(d * y))) - w * coefB d y * gG (w / d) (Real.exp (-(d * y)))

/-- `Z` in the backwards coordinate. -/
noncomputable def bZ (d : ℕ) (w y : ℝ) : ℝ := gG (w / d) (Real.exp (-(d * y)))

lemma bUZ_deriv (hd : 1 ≤ d) (hw : 0 ≤ w) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (bU d w) (-(w * bZ d w y) - w ^ 2 * coefB d y * (bU d w y + w * coefB d y * bZ d w y)) y ∧
    HasDerivAt (bZ d w) (w * (bU d w y + w * coefB d y * bZ d w y)) y := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Real.exp (-(d * y)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h0 := Real.exp_pos (-(d * y))
  have hr : 0 ≤ w / d := by positivity
  have ht : HasDerivAt (fun y : ℝ => Real.exp (-(d * y))) (-(d * Real.exp (-(d * y)))) y := by
    refine (((hasDerivAt_id y).const_mul (d : ℝ)).neg.exp).congr_deriv ?_
    simp; ring
  have hF := (fF_deriv hr h0 h1).comp y ht
  have hG := (gG_deriv hr h0 (by linarith)).comp y ht
  have hb := coefB_deriv hd hy
  have hne : 1 - Real.exp (-(d * y)) ≠ 0 := by linarith
  have hZ : HasDerivAt (bZ d w) (w * (bU d w y + w * coefB d y * bZ d w y)) y := by
    refine hG.congr_deriv ?_
    unfold bU bZ; field_simp; ring
  refine ⟨?_, hZ⟩
  refine (hF.sub ((hb.const_mul w).mul hZ)).congr_deriv ?_
  unfold bU bZ; field_simp; ring

/-- `U + i Z` stays on the ray of angle `φ_b`. -/
lemma on_ray (hd : 1 ≤ d) (hw : 0 ≤ w) {y : ℝ} (hy : 0 < y) :
    bZ d w y * Real.cos (angle sinSq (coefB d) w y) = bU d w y * Real.sin (angle sinSq (coefB d) w y) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = angle sinSq (coefB d) w := ⟨_, rfl⟩
  have sol := (coefB_coef hd).angle_sol trigR w
  have hφd : ∀ y, 0 < y → HasDerivAt φ (angRhs sinSq (coefB d) w y (φ y)) y := fun y hy => by
    rw [hφ]; exact (phi_deriv hd w hy).1
  rw [← hφ] at sol ⊢
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, β = fun s => w ^ 2 * coefB d s * Real.cos (2 * φ s) +
    w ^ 3 * coefB d s ^ 2 * (Real.sin (φ s) * Real.cos (φ s)) := ⟨_, rfl⟩
  have cb : ContinuousOn (coefB d) (Ioi 0) := fun s hs => (coefB_deriv hd hs).continuousAt.continuousWithinAt
  have cφ : ContinuousOn φ (Ioi 0) := sol.1.mono Ioi_subset_Ici_self
  have cβ : ContinuousOn β (Ioi 0) := by rw [hβ]; fun_prop
  have iβ : IntegrableOn β (Ioi 0) := by
    refine Integrable.mono' ((coefB_coef hd).int_en.const_mul (w ^ 2 + w ^ 3))
      (cβ.aestronglyMeasurable measurableSet_Ioi) (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, hβ]
    refine (abs_add_le _ _).trans ?_
    have a1 := Real.abs_cos_le_one (2 * φ s)
    have a2 : |Real.sin (φ s) * Real.cos (φ s)| ≤ 1 := by
      rw [abs_mul]
      nlinarith [Real.abs_sin_le_one (φ s), Real.abs_cos_le_one (φ s), abs_nonneg (Real.sin (φ s)),
        abs_nonneg (Real.cos (φ s))]
    have w2 : 0 ≤ w ^ 2 := by positivity
    have w3 : 0 ≤ w ^ 3 := by positivity
    rw [abs_mul, abs_mul, abs_mul (w ^ 3 * _), abs_mul, abs_of_nonneg w2, abs_of_nonneg w3,
      abs_of_nonneg (sq_nonneg (coefB d s))]
    have b1 : w ^ 2 * |coefB d s| * |Real.cos (2 * φ s)| ≤ w ^ 2 * |coefB d s| :=
      mul_le_of_le_one_right (by positivity) a1
    have b2 : w ^ 3 * coefB d s ^ 2 * |Real.sin (φ s) * Real.cos (φ s)| ≤ w ^ 3 * coefB d s ^ 2 :=
      mul_le_of_le_one_right (by positivity) a2
    have b3 : 0 ≤ w ^ 2 * coefB d s ^ 2 := by positivity
    have b4 : 0 ≤ w ^ 3 * |coefB d s| := by positivity
    unfold en; nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun s => bZ d w s * Real.cos (φ s) - bU d w s * Real.sin (φ s) := ⟨_, rfl⟩
  have dQ : ∀ s, 0 < s → HasDerivAt Q (β s * Q s) s := fun s hs => by
    obtain ⟨u1, u2⟩ := bUZ_deriv hd hw hs
    have p1 := hφd s hs
    have := (u2.mul p1.cos).sub (u1.mul p1.sin)
    rw [hQ]
    refine this.congr_deriv ?_
    rw [hβ]; unfold angRhs sinSq; dsimp only
    rw [Real.sin_two_mul, Real.cos_two_mul]
    have h1 := Real.sin_sq_add_cos_sq (φ s)
    generalize Real.sin (φ s) = S at *
    generalize Real.cos (φ s) = C at *
    generalize bU d w s = U
    generalize bZ d w s = Z
    generalize coefB d s = b
    have e : S ^ 2 = 1 - C ^ 2 := by linarith
    linear_combination -(2 * w ^ 2 * b * Z * C + w ^ 3 * b ^ 2 * Z * S) * e
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun s => Q s * Real.exp (-∫ u in 0..s, β u) := ⟨_, rfl⟩
  have dP : ∀ s, 0 < s → HasDerivAt P 0 s := fun s hs => by
    have h1 := intervalIntegral.integral_hasDerivAt_right (Coef.ii iβ hs.le)
      (cβ.stronglyMeasurableAtFilter isOpen_Ioi s hs) (cβ.continuousAt (Ioi_mem_nhds hs))
    rw [hP]
    refine ((dQ s hs).mul h1.neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  have Pc : ∀ s ∈ Ioi (0 : ℝ), P s = P y := fun s hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun u hu => (dP u hu).differentiableAt.differentiableWithinAt) (fun u hu => (dP u hu).deriv) hs hy
  -- the limit at zero
  obtain ⟨K, hK1, hK⟩ := right_data (show 0 ≤ w / d by positivity)
  obtain ⟨C, hC, -⟩ := hK (w / d) (by positivity) le_rfl
  have tx : Tendsto (fun s : ℝ => Real.exp (-(d * s))) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun s : ℝ => Real.exp (-(d * s)) := by fun_prop
    have h := this.tendsto 0
    simp only [mul_zero, neg_zero, Real.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have te : ∀ s : ℝ, 0 < s → 0 < Real.exp (-(d * s)) ∧ Real.exp (-(d * s)) ≤ 1 := fun s hs =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by nlinarith)⟩
  have t1 : Tendsto (fun s : ℝ => K * (1 - Real.exp (-(d * s)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tx.const_sub 1).const_mul K
  have tZ : Tendsto (bZ d w) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ t1
    filter_upwards [hpos] with s hs
    exact hC.hG _ (te s hs).1 (te s hs).2
  have tF : Tendsto (fun s => fF (w / d) (Real.exp (-(d * s)))) (𝓝[>] 0) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t1
    filter_upwards [hpos] with s hs
    exact hC.hF1 _ (te s hs).1 (te s hs).2
  have tbZ : Tendsto (fun s => w * coefB d s * bZ d w s) (𝓝[>] 0) (𝓝 0) := by
    have t2 : Tendsto (fun s : ℝ => w * (4 * K * d) * s ^ (3 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (3 / 4) (Or.inr (by norm_num))).tendsto.const_mul (w * (4 * K * d))
      rw [Real.zero_rpow (by norm_num), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ t2
    filter_upwards [hpos] with s hs
    have a1 := (coefB_le_log hd hs).1
    have a2 : coefB d s ≤ 4 * s ^ (-(1 / 4) : ℝ) := by
      refine (coefB_root hd hs).trans ?_
      have : Real.exp (-s / 8) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h : 0 ≤ s ^ (-(1 / 4) : ℝ) := by positivity
      nlinarith
    have a3 : |bZ d w s| ≤ K * (d * s) := (hC.hG _ (te s hs).1 (te s hs).2).trans (by
      have := Real.add_one_le_exp (-(d * s))
      gcongr; linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg a1]
    have e : s ^ (3 / 4 : ℝ) = s ^ (-(1 / 4) : ℝ) * s := by
      nth_rw 3 [← Real.rpow_one s]; rw [← Real.rpow_add hs]; norm_num
    calc _ ≤ w * (4 * s ^ (-(1 / 4) : ℝ)) * (K * (d * s)) := by gcongr
      _ = _ := by rw [e]; ring
  have tU : Tendsto (bU d w) (𝓝[>] 0) (𝓝 1) := by
    have h := tF.sub tbZ; rw [sub_zero] at h; exact h
  have tφ : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have h := (sol.1 0 self_mem_Ici).tendsto
    have h0 : φ 0 = 0 := by have := (sol.2 0 le_rfl).2; simpa using this
    rw [h0] at h
    exact h.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have tQ : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
    have h := (tZ.mul ((Real.continuous_cos.tendsto 0).comp tφ)).sub (tU.mul ((Real.continuous_sin.tendsto 0).comp tφ))
    rw [hQ]; simpa using h
  have tP : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖P s‖ ≤ ‖Q s‖ * Real.exp (∫ u in Ioi 0, |β u|) := by
      filter_upwards [hpos] with s hs
      rw [hP]; dsimp only
      rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      refine (neg_le_abs _).trans ((intervalIntegral.abs_integral_le_integral_abs hs.le).trans ?_)
      exact Coef.integral_le iβ.abs (fun _ _ => abs_nonneg _) hs.le
    refine squeeze_zero_norm' hb ?_
    simpa using tQ.norm.mul_const (Real.exp (∫ u in Ioi 0, |β u|))
  have hPy : P y = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) tP
    filter_upwards [hpos] with s hs
    exact (Pc s hs).symm
  rw [hP] at hPy
  have hQy : Q y = 0 := (mul_eq_zero.1 hPy).resolve_right (Real.exp_pos _).ne'
  rw [hQ] at hQy
  exact sub_eq_zero.1 hQy

/-- `δ_R - (2 S(r) - S(2 r))` is a multiple of `π`. -/
lemma sin_deltaR (hd : 1 ≤ d) (hw : 0 ≤ w) : Real.sin (dR (w / d) - deltaR d w) = 0 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨K, hK1, hK⟩ := right_data (show 0 ≤ w / d by positivity)
  obtain ⟨C, hC, -⟩ := hK (w / d) (by positivity) le_rfl
  obtain ⟨a, ha, hCa⟩ := hC.C_polar
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = angle sinSq (coefB d) w := ⟨_, rfl⟩
  have tδ := (coefB_coef hd).endPhase_tendsto trigR w
  change Tendsto _ atTop (𝓝 (deltaR d w)) at tδ
  have hp : ∀ᶠ y : ℝ in atTop, 1 / 4 ≤ y := eventually_ge_atTop _
  have tdy : Tendsto (fun y : ℝ => d * y) atTop atTop := tendsto_id.const_mul_atTop hd0
  have t1 : Tendsto (fun y : ℝ => K * (Real.exp (-(d * y)) * (1 + d * y))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).comp tdy
    have h2 := h.const_mul K
    simp only [add_zero, mul_zero] at h2
    refine h2.congr fun y => ?_
    simp only [Function.comp, pow_zero, pow_one]; ring
  have t2 : Tendsto (fun y : ℝ => w * (5 * Real.exp (-y)) * K) atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 5).const_mul w).mul_const K
    simpa using this
  -- `(U + i Z) e^{-iφ} → C e^{-iδ}`
  have key : Tendsto (fun y => cv (bU d w y) (bZ d w y) * Complex.exp ((-(φ y) : ℝ) * Complex.I)) atTop
      (𝓝 (C * Complex.exp ((-(deltaR d w) : ℝ) * Complex.I))) := by
    have h1 : Tendsto (fun y => (cv (bU d w y) (bZ d w y) - C * Complex.exp ((w * y : ℝ) * Complex.I)) *
        Complex.exp ((-(φ y) : ℝ) * Complex.I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using t1.add t2)
      filter_upwards [hp] with y hy
      have hy0 : 0 < y := by linarith
      have ht1 : Real.exp (-(d * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have e1 := hC.hC _ (Real.exp_pos (-(d * y))) ht1
      rw [Real.log_exp, sub_neg_eq_add] at e1
      have e2 : tp (w / d) (Real.exp (-(d * y))) = Complex.exp ((w * y : ℝ) * Complex.I) := by
        unfold tp; rw [Real.log_exp]; congr 3; field_simp
      rw [e2] at e1
      have e3 : cv (bU d w y) (bZ d w y) = cv (fF (w / d) (Real.exp (-(d * y)))) (gG (w / d) (Real.exp (-(d * y)))) -
          ((w * coefB d y * bZ d w y : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [cv, bU, bZ]
      have e4 : ‖((w * coefB d y * bZ d w y : ℝ) : ℂ)‖ ≤ w * (5 * Real.exp (-y)) * K := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw,
          abs_of_nonneg (coefB_le_log hd hy0).1]
        have b1 := coefB_exp hd hy
        have b2 : |bZ d w y| ≤ K := (hC.hG _ (Real.exp_pos (-(d * y))) ht1).trans (by
          nlinarith [Real.exp_pos (-(d * y))])
        gcongr
      rw [e3, sub_right_comm]
      exact (norm_sub_le _ _).trans (add_le_add e1 e4)
    have h2 : Tendsto (fun y => C * Complex.exp ((-(φ y - w * y) : ℝ) * Complex.I)) atTop
        (𝓝 (C * Complex.exp ((-(deltaR d w) : ℝ) * Complex.I))) := by
      have hc : Continuous fun x : ℝ => C * Complex.exp ((-x : ℝ) * Complex.I) := by fun_prop
      rw [hφ]
      exact (hc.tendsto _).comp tδ
    have h3 := h1.add h2
    rw [zero_add] at h3
    refine h3.congr fun y => ?_
    have : Complex.exp ((-(φ y - w * y) : ℝ) * Complex.I) =
        Complex.exp ((w * y : ℝ) * Complex.I) * Complex.exp ((-(φ y) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have im0 : ∀ᶠ y in atTop, (cv (bU d w y) (bZ d w y) * Complex.exp ((-(φ y) : ℝ) * Complex.I)).im = 0 := by
    filter_upwards [hp] with y hy
    have h := on_ray hd hw (show 0 < y by linarith)
    rw [← hφ] at h
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    simp only [cv]; linarith
  have h1 := (Complex.continuous_im.tendsto _).comp key
  have h2 : (C * Complex.exp ((-(deltaR d w) : ℝ) * Complex.I)).im = 0 :=
    tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (by filter_upwards [im0] with y hy; exact hy.symm))
  rw [hCa, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, ← sub_eq_add_neg] at h2
  exact (mul_eq_zero.1 h2).resolve_left ha.ne'

lemma dR_continuousOn (hd : 1 ≤ d) (W : ℝ) : ContinuousOn (fun w : ℝ => dR (w / d)) (Icc 0 W) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold dR
  refine ContinuousOn.sub (continuousOn_const.mul ?_) ?_
  · exact (sS_continuousOn (W / d)).comp (by fun_prop) fun w hw =>
      ⟨div_nonneg hw.1 hd0.le, by have := hw.2; gcongr⟩
  · exact (sS_continuousOn (2 * (W / d))).comp (by fun_prop) fun w hw =>
      ⟨by have := hw.1; positivity, by have := hw.2; gcongr⟩

/-- **Lemma 4.1.** `δ_R(ω) = 2 S(r) - S(2 r)`, `r = ω/d`, for `ω ≥ 0`. -/
theorem right_phase (hd : 1 ≤ d) (hw : 0 ≤ w) : deltaR d w = 2 * phaseS (w / d) - phaseS (2 * (w / d)) := by
  change deltaR d w = dR (w / d)
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun w => dR (w / d) - deltaR d w := ⟨_, rfl⟩
  have cg : ContinuousOn g (Icc 0 w) := by
    rw [hg]; exact (dR_continuousOn hd w).sub ((coefB_coef hd).endPhase_continuous trigR).continuousOn
  have g0 : g 0 = 0 := by
    have h : deltaR d 0 = 0 := (coefB_coef hd).endPhase_zero trigR
    rw [hg]; dsimp only; rw [h, zero_div]; simp [dR, sS_zero]
  have hs : ∀ v ∈ Icc 0 w, Real.sin (g v) = 0 := fun v hv => by rw [hg]; exact sin_deltaR hd hv.1
  have hz : g w = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (hs w ⟨hw, le_rfl⟩)
    have hpi := Real.pi_pos
    have hn0 : n ≠ 0 := by rintro rfl; exact hne (by rw [← hn]; simp)
    have iv := intermediate_value_uIcc (a := 0) (b := w) (f := g) (by rwa [uIcc_of_le hw])
    rw [uIcc_of_le hw, g0, ← hn] at iv
    rcases lt_or_gt_of_ne hn0 with h | h
    · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      obtain ⟨v, hv, e⟩ := iv (show -(Real.pi / 2) ∈ uIcc 0 ((n : ℝ) * Real.pi) by
        rw [uIcc_of_ge (by nlinarith)]; constructor <;> nlinarith)
      have := hs v hv
      rw [e, Real.sin_neg, Real.sin_pi_div_two] at this; norm_num at this
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      obtain ⟨v, hv, e⟩ := iv (show Real.pi / 2 ∈ uIcc 0 ((n : ℝ) * Real.pi) by
        rw [uIcc_of_le (by nlinarith)]; constructor <;> nlinarith)
      have := hs v hv
      rw [e, Real.sin_pi_div_two] at this; norm_num at this
  rw [hg] at hz; dsimp only at hz; linarith

end SharpHalfGap
