/-
The outer part of a tail, 15: test functions `Ψ(U, v)`, smooth, of bounded support in `U`, which vanish near `v = c` and for larger `v` (but not near `v = -c`), and
their Fourier transforms in `U`.
-/
import HalfStrip.FreeTailOuterEst

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- An integral over a compact range of a smooth function with parameters is smooth. -/
theorem contDiff_param {G : (ℝ × ℝ) → ℝ → ℂ} (hG : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => G q.1 q.2) {R : ℝ} (h0 : ∀ p U, R < |U| → G p U = 0) :
    ContDiff ℝ ∞ fun p => ∫ U, G p U := by
  have h := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := (volume : Measure ℝ)) (f := fun _ : ℝ => (1 : ℝ)) (n := ⊤) (ContinuousLinearMap.lsmul ℝ ℝ)
    (g := G) (s := univ) (k := Icc (-R) R) isOpen_univ isCompact_Icc
    (fun p x _ hx => h0 p x (not_le.mp fun hh => hx (abs_le.mp hh))) (locallyIntegrable_const _) hG.contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at h
  have h2 := h.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  have e : (fun p => ∫ U, G p U) = (fun q : (ℝ × ℝ) × ℝ => convolution (fun _ : ℝ => (1 : ℝ)) (G q.1) (ContinuousLinearMap.lsmul ℝ ℝ) volume q.2) ∘
      fun x => (id x, (0 : ℝ)) := by
    ext p
    simp only [Function.comp, id, convolution_def, ContinuousLinearMap.lsmul_apply, one_smul, zero_sub]
    exact (integral_neg_eq_self (fun U => G p U) volume).symm
  rw [e]; exact h2

structure Tst (c : ℝ) (Ψ : ℝ × ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ Ψ
  supp : ∃ R, ∀ U v, R < |U| → Ψ (U, v) = 0
  van : ∃ ε, 0 < ε ∧ ∀ U v, c - ε < v → Ψ (U, v) = 0

variable {c : ℝ} {Ψ Θ : ℝ × ℝ → ℝ}

noncomputable def dU (Ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ Ψ q (1, 0)
noncomputable def dV (Ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ Ψ q (0, 1)

theorem Tst.add (h : Tst c Ψ) (g : Tst c Θ) : Tst c (Ψ + Θ) := by
  obtain ⟨R, hR⟩ := h.supp; obtain ⟨S, hS⟩ := g.supp
  obtain ⟨ε, he, h1⟩ := h.van; obtain ⟨ε', he', h2⟩ := g.van
  refine ⟨h.cd.add g.cd, ⟨max R S, fun U v hU => ?_⟩, min ε ε', lt_min he he', fun U v hv => ?_⟩
  · rw [Pi.add_apply, hR U v ((le_max_left _ _).trans_lt hU), hS U v ((le_max_right _ _).trans_lt hU), add_zero]
  · rw [Pi.add_apply, h1 U v (by linarith [min_le_left ε ε']), h2 U v (by linarith [min_le_right ε ε']), add_zero]

theorem Tst.mul (h : Tst c Ψ) {m : ℝ × ℝ → ℝ} (hm : ContDiff ℝ ∞ m) : Tst c fun q => m q * Ψ q := by
  obtain ⟨R, hR⟩ := h.supp
  obtain ⟨ε, he, h1⟩ := h.van
  exact ⟨hm.mul h.cd, ⟨R, fun U v hU => by rw [hR U v hU, mul_zero]⟩, ε, he, fun U v hv => by rw [h1 U v hv, mul_zero]⟩

theorem Tst.smul (h : Tst c Ψ) (a : ℝ) : Tst c (a • Ψ) := h.mul (contDiff_const (c := a))

theorem tst_zero (c : ℝ) : Tst c 0 := ⟨contDiff_const, ⟨0, fun _ _ _ => rfl⟩, 1, one_pos, fun _ _ _ => rfl⟩

theorem Tst.dir (h : Tst c Ψ) (w : ℝ × ℝ) : Tst c fun q => fderiv ℝ Ψ q w := by
  obtain ⟨R, hR⟩ := h.supp
  obtain ⟨ε, he, h1⟩ := h.van
  refine ⟨(h.cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, ⟨R, fun U v hU => ?_⟩, ε, he, fun U v hv => ?_⟩
  · have : Ψ =ᶠ[𝓝 (U, v)] fun _ => 0 := by
      filter_upwards [(isOpen_Ioi.preimage (continuous_fst (X := ℝ) (Y := ℝ)).abs).mem_nhds hU] with p hp using hR p.1 p.2 hp
    rw [this.fderiv_eq]; simp
  · have : Ψ =ᶠ[𝓝 (U, v)] fun _ => 0 := by
      filter_upwards [(isOpen_Ioi.preimage (continuous_snd (X := ℝ) (Y := ℝ))).mem_nhds hv] with p hp using h1 p.1 p.2 hp
    rw [this.fderiv_eq]; simp

theorem Tst.dU (h : Tst c Ψ) : Tst c (dU Ψ) := h.dir _
theorem Tst.dV (h : Tst c Ψ) : Tst c (dV Ψ) := h.dir _

theorem Tst.mulU (h : Tst c Ψ) : Tst c fun q => q.1 * Ψ q := h.mul contDiff_fst
theorem Tst.mulV (h : Tst c Ψ) : Tst c fun q => q.2 * Ψ q := h.mul contDiff_snd

theorem Tst.hasDerivAt_U (h : Tst c Ψ) (U v : ℝ) : HasDerivAt (fun U => Ψ (U, v)) (Outer.dU Ψ (U, v)) U :=
  (h.cd.differentiable (by simp) (U, v)).hasFDerivAt.comp_hasDerivAt U ((hasDerivAt_id U).prodMk (hasDerivAt_const U v))

theorem Tst.hasDerivAt_V (h : Tst c Ψ) (U v : ℝ) : HasDerivAt (fun v => Ψ (U, v)) (Outer.dV Ψ (U, v)) v :=
  (h.cd.differentiable (by simp) (U, v)).hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v U).prodMk (hasDerivAt_id v))

/-- Uniform bounds on compact ranges of `v`. -/
theorem Tst.bound (h : Tst c Ψ) (a b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ U, ∀ v ∈ Icc a b, |Ψ (U, v)| ≤ C := by
  obtain ⟨R, hR⟩ := h.supp
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := a) (b := b)) |>.exists_bound_of_continuousOn h.cd.continuous.continuousOn
  refine ⟨|C|, abs_nonneg _, fun U v hv => ?_⟩
  by_cases hU : R < |U|
  · rw [hR U v hU, abs_zero]; positivity
  · exact (hC (U, v) ⟨abs_le.mp (not_lt.mp hU), hv⟩).trans (le_abs_self _)

/-- The slices as complex functions. -/
noncomputable def sl (Ψ : ℝ × ℝ → ℝ) (v U : ℝ) : ℂ := (Ψ (U, v) : ℂ)

theorem Tst.bdd (h : Tst c Ψ) (v : ℝ) : Bdd (sl Ψ v) := by
  obtain ⟨R, hR⟩ := h.supp
  obtain ⟨C, _, hC⟩ := h.bound v v
  refine ⟨Complex.measurable_ofReal.comp (h.cd.continuous.comp (by fun_prop)).measurable, ⟨C, fun U => ?_⟩, R, fun U hU => by rw [sl, hR U v hU, Complex.ofReal_zero]⟩
  rw [sl, Complex.norm_real]; exact hC U v ⟨le_rfl, le_rfl⟩

/-- The Fourier transform in `U`. -/
noncomputable def Ft (Ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℂ := wv (sl Ψ q.2) (-q.1)

theorem Tst.ft_smooth (h : Tst c Ψ) : ContDiff ℝ ∞ (Ft Ψ) := by
  obtain ⟨R, hR⟩ := h.supp
  refine contDiff_param (G := fun q U => Complex.exp (Complex.I * U * (-q.1 : ℝ) / 2) * (Ψ (U, q.2) : ℂ)) ?_ (R := R) fun q U hU => by rw [hR U q.2 hU]; simp
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => ((-q.1.1 : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst).neg
  have h3 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (Ψ (q.2, q.1.2) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (h.cd.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
  exact (((contDiff_const.mul h1).mul h2).div_const 2).cexp.mul h3

theorem Tst.ft_dU (h : Tst c Ψ) (x v : ℝ) : Ft (Outer.dU Ψ) (x, v) = Complex.I * x / 2 * Ft Ψ (x, v) := by
  have hd : ∀ U, HasDerivAt (sl Ψ v) (sl (Outer.dU Ψ) v U) U := fun U => (h.hasDerivAt_U U v).ofReal_comp
  have e : deriv (sl Ψ v) = sl (Outer.dU Ψ) v := funext fun U => (hd U).deriv
  have := wv_deriv (h.bdd v).integrable (fun U => (hd U).differentiableAt) (by rw [e]; exact (h.dU.bdd v).integrable) (-x)
  rw [e] at this
  rw [Ft, Ft, this]; push_cast; ring

theorem Tst.ft_mulU (h : Tst c Ψ) (x v : ℝ) : HasDerivAt (fun x => Ft Ψ (x, v)) (-(Complex.I / 2) * Ft (fun q => q.1 * Ψ q) (x, v)) x := by
  have h1 := hasDerivAt_wv (h.bdd v).integrable (((h.bdd v).mul (m := fun x : ℝ => (x : ℂ)) (by fun_prop)).integrable) (-x)
  refine (h1.scomp x (hasDerivAt_neg x)).congr_deriv ?_
  rw [Ft, ← wv_const_mul, neg_smul, one_smul, ← neg_one_mul, ← wv_const_mul]
  congr 1; ext U; simp only [sl]; push_cast; ring

theorem Tst.ft_dV (h : Tst c Ψ) (x v : ℝ) : HasDerivAt (fun v => Ft Ψ (x, v)) (Ft (Outer.dV Ψ) (x, v)) v := by
  obtain ⟨R, hR⟩ := h.dV.supp
  obtain ⟨C, hC0, hC⟩ := h.dV.bound (v - 1) (v + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun (v U : ℝ) => Complex.exp (Complex.I * U * (-x : ℝ) / 2) * sl Ψ v U)
    (F' := fun (v U : ℝ) => Complex.exp (Complex.I * U * (-x : ℝ) / 2) * sl (Outer.dV Ψ) v U) (bound := (Icc (-R) R).indicator fun _ => C)
    (s := Icc (v - 1) (v + 1)) (Icc_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall fun v => (wv_integrand (h.bdd v).integrable (-x)).1)
    (wv_integrand (h.bdd v).integrable (-x)) (wv_integrand (h.dV.bdd v).integrable (-x)).1 ?_ ((integrable_indicator_iff measurableSet_Icc).mpr (by simp)) ?_).2
  · refine ae_of_all _ fun U w hw => ?_
    rw [norm_mul, norm_wexp, one_mul, sl, Complex.norm_real]
    by_cases hU : U ∈ Icc (-R) R
    · rw [indicator_of_mem hU]; exact hC U w hw
    · rw [indicator_of_notMem hU, hR U w (not_le.mp fun hh => hU (abs_le.mp hh)), norm_zero]
  · exact ae_of_all _ fun U w _ => ((h.hasDerivAt_V U w).ofReal_comp).const_mul _

theorem Tst.ft_bound (h : Tst c Ψ) (a b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x, ∀ v ∈ Icc a b, ‖Ft Ψ (x, v)‖ ≤ C := by
  obtain ⟨R, hR⟩ := h.supp
  obtain ⟨C, hC0, hC⟩ := h.bound a b
  refine ⟨C * (2 * |R|), by positivity, fun x v hv => (norm_wv_le _ _).trans ?_⟩
  have e : ∫ U, ‖sl Ψ v U‖ = ∫ U in Icc (-|R|) |R|, ‖sl Ψ v U‖ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun U hU => ?_).symm
    rw [sl, hR U v ((le_abs_self R).trans_lt (not_le.mp fun hh => hU (abs_le.mp hh))), Complex.ofReal_zero, norm_zero]
  rw [e]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-|R|) |R|) (f := fun U => ‖sl Ψ v U‖) (C := C) (by simp)
    fun U _ => by rw [norm_norm, sl, Complex.norm_real]; exact hC U v hv
  refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [abs_nonneg R])]; ring

/-- Rapid decay of the Fourier transform. -/
theorem Tst.ft_decay (h : Tst c Ψ) (a b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x, ∀ v ∈ Icc a b, ‖Ft Ψ (x, v)‖ ≤ C * ((1 + x ^ 2) ^ 2)⁻¹ := by
  obtain ⟨C, hC, h1⟩ := h.ft_bound a b
  obtain ⟨D, hD, h2⟩ := h.dU.dU.dU.dU.ft_bound a b
  refine ⟨2 * (C + 16 * D), by positivity, fun x v hv => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h3 := h1 x v hv
  have h4 := h2 x v hv
  rw [h.dU.dU.dU.ft_dU, h.dU.dU.ft_dU, h.dU.ft_dU, h.ft_dU, norm_mul, norm_mul, norm_mul, norm_mul] at h4
  have e : ‖Complex.I * (x : ℂ) / 2‖ = |x| / 2 := by rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]; simp
  rw [e] at h4
  have h5 : |x| / 2 * (|x| / 2 * (|x| / 2 * (|x| / 2 * ‖Ft Ψ (x, v)‖))) = (x ^ 2) ^ 2 / 16 * ‖Ft Ψ (x, v)‖ := by rw [← sq_abs x]; ring
  rw [h5] at h4
  have h6 : (1 + x ^ 2) ^ 2 ≤ 2 * (1 + (x ^ 2) ^ 2) := by nlinarith [sq_nonneg (1 - x ^ 2)]
  calc _ ≤ ‖Ft Ψ (x, v)‖ * (2 * (1 + (x ^ 2) ^ 2)) := by gcongr
    _ = 2 * (‖Ft Ψ (x, v)‖ + 16 * ((x ^ 2) ^ 2 / 16 * ‖Ft Ψ (x, v)‖)) := by ring
    _ ≤ _ := by linarith

end HalfStrip.FreeTail.Outer
