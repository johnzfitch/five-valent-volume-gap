/-
The outer part of a tail, 3: the change of variables `y = √(x² - a + b)` between the half-lines `x > √a` and `y > √b`, and the operators
`u ↦ ∫ e^{ixU/2} t(x) û(y(x)) dx`.
-/
import HalfStrip.FreeTailOuterInterp

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal

theorem wv_deriv {h : ℝ → ℂ} (h1 : Integrable h) (hd : Differentiable ℝ h) (h2 : Integrable (deriv h)) (U : ℝ) :
    wv (deriv h) U = -(Complex.I * U / 2) * wv h U := by
  rw [wv_eq_fourier, wv_eq_fourier, Real.fourier_deriv h1 hd h2]
  have := Real.pi_ne_zero
  simp only [smul_eq_mul]
  push_cast
  field_simp
  ring

theorem hasDerivAt_wv {h : ℝ → ℂ} (h1 : Integrable h) (h2 : Integrable fun x : ℝ => (x : ℂ) * h x) (U : ℝ) :
    HasDerivAt (wv h) (wv (fun x => Complex.I * x / 2 * h x) U) U := by
  have hx : Integrable fun x : ℝ => Complex.I / 2 * ((x : ℂ) * h x) := h2.const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun (U x : ℝ) => Complex.exp (Complex.I * x * U / 2) * h x)
    (F' := fun (U x : ℝ) => Complex.exp (Complex.I * x * U / 2) * (Complex.I * x / 2 * h x)) (bound := fun x : ℝ => ‖Complex.I / 2 * ((x : ℂ) * h x)‖)
    (s := univ) univ_mem (Eventually.of_forall fun U => (wv_integrand h1 U).1) (wv_integrand h1 U) ?_ ?_ hx.norm ?_).2
  · refine (wv_integrand (h := fun x : ℝ => Complex.I * x / 2 * h x) (hx.congr (ae_of_all _ fun x => by ring)) U).1
  · refine ae_of_all _ fun x V _ => ?_
    rw [norm_mul, norm_wexp, one_mul]; refine le_of_eq (congrArg _ (by ring))
  · refine ae_of_all _ fun x V _ => ?_
    have e : HasDerivAt (fun V : ℝ => Complex.I * x * V / 2) (Complex.I * x / 2) V := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := V)).const_mul (Complex.I * x)).div_const 2
      simpa using this
    have := (e.cexp).mul_const (h x)
    convert this using 1; ring

/-- The change of variables. -/
noncomputable def cv (a b x : ℝ) : ℝ := √(x ^ 2 - a + b)

theorem cv_arg {a b x : ℝ} (hb : 0 ≤ b) (hx : √a < x) : b < x ^ 2 - a + b ∧ 0 < x ^ 2 - a + b ∧ 0 < x := by
  have h0 : 0 < x := (Real.sqrt_nonneg a).trans_lt hx
  have h1 : a < x ^ 2 := (Real.sqrt_lt' h0).mp hx
  exact ⟨by linarith, by linarith, h0⟩

theorem cv_gt {a b x : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hx : √a < x) : √b < cv a b x :=
  Real.sqrt_lt_sqrt hb (cv_arg hb hx).1

theorem cv_pos {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : √a < x) : 0 < cv a b x := (Real.sqrt_nonneg b).trans_lt (cv_gt ha hb hx)

theorem cv_sq {a b x : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hx : √a < x) : cv a b x ^ 2 = x ^ 2 - a + b := Real.sq_sqrt (cv_arg hb hx).2.1.le

theorem cv_cv {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : √a < x) : cv b a (cv a b x) = x := by
  rw [cv, cv_sq ha hb hx, show x ^ 2 - a + b - b + a = x ^ 2 by ring, Real.sqrt_sq (cv_arg hb hx).2.2.le]

theorem cv_image {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : cv a b '' Ioi √a = Ioi √b := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact cv_gt ha hb hx
  · intro hy; exact ⟨cv b a y, cv_gt hb ha hy, cv_cv hb ha hy⟩

theorem cv_injOn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : InjOn (cv a b) (Ioi √a) :=
  LeftInvOn.injOn (f₁' := cv b a) fun _ hx => cv_cv ha hb hx

theorem cv_deriv {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : √a < x) : HasDerivAt (cv a b) (x / cv a b x) x := by
  have h := (((hasDerivAt_pow 2 x).sub_const a).add_const b).sqrt (cv_arg hb hx).2.1.ne'
  have e : x / cv a b x = ((2 : ℕ) : ℝ) * x ^ (2 - 1) / (2 * √(x ^ 2 - a + b)) := by
    have := (cv_pos ha hb hx).ne'
    rw [cv] at *
    field_simp; norm_num; ring
  rw [e]; exact h

theorem measurable_cv (a b : ℝ) : Measurable (cv a b) := by unfold cv; fun_prop

theorem lintegral_cv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (G : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi √a, ENNReal.ofReal (x / cv a b x) * G (cv a b x) = ∫⁻ y in Ioi √b, G y := by
  rw [← cv_image ha hb, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (fun x hx => (cv_deriv ha hb hx).hasDerivWithinAt) (cv_injOn ha hb)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [abs_of_nonneg (div_nonneg (cv_arg hb hx).2.2.le (cv_pos ha hb hx).le)]

theorem integral_cv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (G : ℝ → ℂ) :
    ∫ x in Ioi √a, (x / cv a b x : ℝ) * G (cv a b x) = ∫ y in Ioi √b, G y := by
  rw [← cv_image ha hb, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun x hx => (cv_deriv ha hb hx).hasDerivWithinAt) (cv_injOn ha hb)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [abs_of_nonneg (div_nonneg (cv_arg hb hx).2.2.le (cv_pos ha hb hx).le), Complex.real_smul]

/-- The bound in `L²` of a weighted composition. -/
theorem lintegral_comp_le {a b A : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ → ℂ} (h0 : ∀ x ≤ √a, t x = 0) (hA : 0 ≤ A) (h1 : ∀ x, √a < x → ‖t x‖ ^ 2 ≤ A * (x / cv a b x))
    (G : ℝ → ℂ) : ∫⁻ x, ‖t x * G (cv a b x)‖ₑ ^ 2 ≤ ENNReal.ofReal A * ∫⁻ y, ‖G y‖ₑ ^ 2 := by
  have e : ∫⁻ x, ‖t x * G (cv a b x)‖ₑ ^ 2 = ∫⁻ x in Ioi √a, ‖t x * G (cv a b x)‖ₑ ^ 2 := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext x
    by_cases hx : √a < x
    · rw [indicator_of_mem (show x ∈ Ioi √a from hx)]
    · rw [indicator_of_notMem (show x ∉ Ioi √a from hx), h0 x (not_lt.mp hx)]; simp
  rw [e]
  calc _ ≤ ∫⁻ x in Ioi √a, ENNReal.ofReal A * (ENNReal.ofReal (x / cv a b x) * ‖G (cv a b x)‖ₑ ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx => ?_
        rw [enorm_mul, mul_pow, ← mul_assoc, ← ENNReal.ofReal_mul hA]
        refine mul_le_mul_left ?_ _
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (h1 x hx)
    _ = ENNReal.ofReal A * ∫⁻ y in Ioi √b, ‖G y‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_cv ha hb (fun y => ‖G y‖ₑ ^ 2)]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- Bounded measurable functions with compact support. -/
structure Bdd (u : ℝ → ℂ) : Prop where
  meas : Measurable u
  bdd : ∃ C, ∀ U, ‖u U‖ ≤ C
  supp : ∃ R, ∀ U, R < |U| → u U = 0

theorem Bdd.memLp {u : ℝ → ℂ} (h : Bdd u) (p : ℝ≥0∞) : MemLp u p := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨R, hR⟩ := h.supp
  have h1 : MemLp u p (volume.restrict (Icc (-R) R)) := by
    have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := ⟨by simp⟩
    exact MemLp.of_bound h.meas.aestronglyMeasurable C (ae_of_all _ hC)
  have hm : MeasurableSet (Icc (-R) R : Set ℝ) := measurableSet_Icc
  have h2 : MemLp ((Icc (-R) R : Set ℝ).indicator u) p volume := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr h1
  convert h2 using 1
  ext U
  by_cases hU : U ∈ Icc (-R) R
  · rw [indicator_of_mem hU]
  · rw [indicator_of_notMem hU]; refine hR U ?_
    by_contra hh; exact hU (abs_le.mp (not_lt.mp hh))

theorem Bdd.integrable {u : ℝ → ℂ} (h : Bdd u) : Integrable u := memLp_one_iff_integrable.mp (h.memLp 1)

theorem Bdd.indicator {u : ℝ → ℂ} (h : Bdd u) {S : Set ℝ} (hS : MeasurableSet S) : Bdd (S.indicator u) := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨R, hR⟩ := h.supp
  refine ⟨h.meas.indicator hS, ⟨C, fun U => (norm_indicator_le_norm_self _ _).trans (hC U)⟩, R, fun U hU => ?_⟩
  by_cases hh : U ∈ S
  · rw [indicator_of_mem hh, hR U hU]
  · rw [indicator_of_notMem hh]

theorem Bdd.mul {u m : ℝ → ℂ} (h : Bdd u) (hm : Continuous m) : Bdd fun U => m U * u U := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨R, hR⟩ := h.supp
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hm.continuousOn
  refine ⟨hm.measurable.mul h.meas, ⟨|M| * |C|, fun U => ?_⟩, R, fun U hU => by rw [hR U hU, mul_zero]⟩
  by_cases hU : R < |U|
  · rw [hR U hU, mul_zero, norm_zero]; positivity
  · rw [norm_mul]
    exact mul_le_mul ((hM U (abs_le.mp (not_lt.mp hU))).trans (le_abs_self _)) ((hC U).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)

theorem Bdd.wv_mul {u t : ℝ → ℂ} (h : Bdd t) (hu : Integrable u) {φ : ℝ → ℝ} (hφ : Measurable φ) : Bdd fun x => t x * wv u (φ x) := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨R, hR⟩ := h.supp
  refine ⟨h.meas.mul ((continuous_wv hu).measurable.comp hφ), ⟨|C| * ∫ x, ‖u x‖, fun x => ?_⟩, R, fun U hU => by rw [hR U hU, zero_mul]⟩
  rw [norm_mul]
  exact mul_le_mul ((hC x).trans (le_abs_self _)) (norm_wv_le _ _) (norm_nonneg _) (abs_nonneg _)

/-- The operator `u ↦ ∫ e^{ixU/2} t(x) û(y(x)) dx`. -/
noncomputable def op (a b : ℝ) (t u : ℝ → ℂ) : ℝ → ℂ := wv fun x => t x * wv u (-cv a b x)

theorem op_sq {a b A : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ → ℂ} (ht : Bdd t) (h0 : ∀ x ≤ √a, t x = 0) (hA : 0 ≤ A)
    (h1 : ∀ x, √a < x → ‖t x‖ ^ 2 ≤ A * (x / cv a b x)) {u : ℝ → ℂ} (hu : Bdd u) :
    ∫⁻ U, ‖op a b t u U‖ₑ ^ 2 ≤ ENNReal.ofReal ((4 * Real.pi) ^ 2 * A) * ∫⁻ U, ‖u U‖ₑ ^ 2 := by
  have hb' : Bdd fun x => t x * wv u (-cv a b x) := ht.wv_mul hu.integrable (measurable_cv a b).neg
  have hpi := Real.pi_pos
  rw [op, lintegral_wv hb'.integrable (hb'.memLp 2)]
  calc _ ≤ ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal A * ∫⁻ y : ℝ, ‖wv u (-y)‖ₑ ^ 2) := by
        gcongr; exact lintegral_comp_le ha hb h0 hA h1 fun y => wv u (-y)
    _ = _ := by
        rw [lintegral_neg_eq_self (fun y => ‖wv u y‖ₑ ^ 2), lintegral_wv hu.integrable (hu.memLp 2), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

end HalfStrip.FreeTail.Outer
