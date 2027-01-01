/-
The kernels of the smoothing combined with the dilation, as operators in `t` at fixed `s`. The kernel is
`(r / δ) g((r cos t' - cos t) / δ, μ cosh s)` with `r = 1 - 2 δ`, times `sin t'` for the functions and times `sin t` for the outputs. The two
bounds do not depend on `δ`: on the support `sin t' ≤ 2 sin t` and `sin t ≤ sin t' + 3 √δ`.
-/
import HalfStrip.TailBasic
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal

theorem image_cos : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 := by
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩
    constructor
    · rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le le_rfl ht.2
    · rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
  · intro hy
    exact ⟨Real.arccos y, ⟨Real.arccos_pos.2 hy.2, lt_of_le_of_ne (Real.arccos_le_pi y) fun h => absurd (Real.arccos_eq_pi.1 h) (not_le.2 hy.1)⟩,
      Real.cos_arccos hy.1.le hy.2.le⟩

theorem injOn_cos : InjOn Real.cos (Ioo 0 Real.pi) := Real.injOn_cos.mono Ioo_subset_Icc_self

/-- The set of `t` with `cos t` near `y`. -/
theorem lintegral_sin_le (y η : ℝ) :
    ∫⁻ t, {t | |Real.cos t - y| ≤ η}.indicator (fun t => ENNReal.ofReal (Real.sin t)) t ∂nu ≤ ENNReal.ofReal (2 * η) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.cos) (f' := fun t => -Real.sin t) (s := Ioo 0 Real.pi) measurableSet_Ioo
    (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt) injOn_cos (Icc (y - η) (y + η) |>.indicator 1)
  calc _ = ∫⁻ t in Ioo 0 Real.pi, ENNReal.ofReal |-Real.sin t| * (Icc (y - η) (y + η)).indicator 1 (Real.cos t) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have h0 := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
        simp only [abs_neg, abs_of_pos h0]
        have e : t ∈ {t | |Real.cos t - y| ≤ η} ↔ Real.cos t ∈ Icc (y - η) (y + η) := by
          simp only [mem_ofPred_eq, mem_Icc, abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases h1 : Real.cos t ∈ Icc (y - η) (y + η)
        · rw [indicator_of_mem h1, indicator_of_mem (e.2 h1)]; simp
        · rw [indicator_of_notMem h1, indicator_of_notMem (fun h2 => h1 (e.1 h2)), mul_zero]
    _ ≤ ∫⁻ x, (Icc (y - η) (y + η)).indicator 1 x := by rw [← h]; exact setLIntegral_le_lintegral _ _
    _ = _ := by rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; congr 1; ring

theorem volume_cos_le (y η : ℝ) :
    volume (Ioo 0 Real.pi ∩ {t | |Real.cos t - y| ≤ η}) ≤ ENNReal.ofReal (Real.pi * √η) := by
  have hpi := Real.pi_pos
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun t₁ h1 t₂ h2 => ?_)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  wlog h : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm]; exact this t₂ h2 t₁ h1 (not_le.1 h).le
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  set x := (t₂ - t₁) / 2 with hx
  have hx0 : 0 ≤ x := by linarith
  have a1 := h1.1.1
  have a2 := h2.1.2
  have hx1 : x ≤ Real.pi / 2 := by linarith
  have hsx : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx0 hx1
  have hsx0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
  -- `sin ((t₁ + t₂) / 2) ≥ sin x`
  have h3 : Real.sin x ≤ Real.sin ((t₂ + t₁) / 2) := by
    have e : Real.sin ((t₂ + t₁) / 2) - Real.sin x = 2 * Real.sin (t₁ / 2) * Real.cos (t₂ / 2) := by
      rw [Real.sin_sub_sin]; congr 2 <;> congr 1 <;> rw [hx] <;> ring
    have b1 : 0 ≤ Real.sin (t₁ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h1.1.2])
    have b2 : 0 ≤ Real.cos (t₂ / 2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h2.1.1]) (by linarith)
    have : 0 ≤ 2 * Real.sin (t₁ / 2) * Real.cos (t₂ / 2) := by positivity
    linarith
  have h4 : Real.cos t₁ - Real.cos t₂ = 2 * Real.sin ((t₂ + t₁) / 2) * Real.sin x := by
    rw [Real.cos_sub_cos, show (t₁ - t₂) / 2 = -x by rw [hx]; ring, Real.sin_neg, add_comm t₂]; ring
  have h5 : Real.cos t₁ - Real.cos t₂ ≤ 2 * η := by
    have := abs_le.1 (show |Real.cos t₁ - y| ≤ η from h1.2)
    have := abs_le.1 (show |Real.cos t₂ - y| ≤ η from h2.2)
    linarith
  have h6 : Real.sin x ^ 2 ≤ η := by nlinarith
  have h7 : Real.sin x ≤ √η := Real.le_sqrt_of_sq_le h6
  have h8 : 2 / Real.pi * x ≤ √η := hsx.trans h7
  have h9 : 2 / Real.pi * x = (t₂ - t₁) / Real.pi := by rw [hx]; field_simp
  rw [h9, div_le_iff₀ hpi] at h8
  linarith

section Support

variable {δ t t' : ℝ}

theorem sin_le_two (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) (ht : t ∈ Ioo 0 Real.pi) (ht' : t' ∈ Ioo 0 Real.pi)
    (h : |(1 - 2 * δ) * Real.cos t' - Real.cos t| ≤ δ) : Real.sin t' ≤ 2 * Real.sin t := by
  have a := abs_le.1 h
  have s1 := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have s2 := Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2
  have c1 := Real.sin_sq_add_cos_sq t
  have c2 := Real.sin_sq_add_cos_sq t'
  have d1 := Real.neg_one_le_cos t'
  have d2 := Real.cos_le_one t'
  have e1 : (1 - 2 * δ) * (1 - Real.cos t') ≤ 1 - Real.cos t := by linarith
  have e2 : (1 - 2 * δ) * (1 + Real.cos t') ≤ 1 + Real.cos t := by linarith
  have e3 : (1 - 2 * δ) * (1 - Real.cos t') * ((1 - 2 * δ) * (1 + Real.cos t')) ≤ (1 - Real.cos t) * (1 + Real.cos t) :=
    mul_le_mul e1 e2 (mul_nonneg (by linarith) (by linarith)) (by linarith [Real.cos_le_one t])
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  have e4 : (1 / 2 : ℝ) ^ 2 ≤ (1 - 2 * δ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith [sq_nonneg (Real.sin t')]

theorem sin_le_add (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) (ht' : t' ∈ Ioo 0 Real.pi)
    (h : |(1 - 2 * δ) * Real.cos t' - Real.cos t| ≤ δ) : Real.sin t ≤ Real.sin t' + 3 * √δ := by
  have a := abs_le.1 h
  have s2 := Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2
  have c1 := Real.sin_sq_add_cos_sq t
  have c2 := Real.sin_sq_add_cos_sq t'
  have d1 := Real.neg_one_le_cos t'
  have d2 := Real.cos_le_one t'
  have e1 : 1 - Real.cos t ≤ (1 - Real.cos t') + 3 * δ := by nlinarith
  have e2 : 1 + Real.cos t ≤ (1 + Real.cos t') + 3 * δ := by nlinarith
  have e3 : (1 - Real.cos t) * (1 + Real.cos t) ≤ ((1 - Real.cos t') + 3 * δ) * ((1 + Real.cos t') + 3 * δ) :=
    mul_le_mul e1 e2 (by linarith [Real.neg_one_le_cos t]) (by linarith)
  have hq := Real.sq_sqrt h1.le
  have hq0 := Real.sqrt_nonneg δ
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [mul_nonneg s2.le hq0]

end Support

/-- The kernel. -/
noncomputable def ker (g : ℝ × ℝ → ℝ) (δ μ : ℝ) (x : (ℝ × ℝ) × ℝ) : ℝ :=
  (1 - 2 * δ) / δ * g (((1 - 2 * δ) * Real.cos x.2 - Real.cos x.1.2) / δ, μ * Real.cosh x.1.1)

theorem measurable_ker {g : ℝ × ℝ → ℝ} (hg : Measurable g) (δ μ : ℝ) : Measurable (ker g δ μ) := by
  have h1 : Measurable Real.cosh := Real.continuous_cosh.measurable
  unfold ker; fun_prop

variable {g : ℝ × ℝ → ℝ} {M δ : ℝ}

theorem ker_le (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) (hb : ∀ x, |g x| ≤ M) (μ : ℝ) (p : ℝ × ℝ) (t' : ℝ) :
    |ker g δ μ (p, t')| ≤ M / δ := by
  unfold ker
  rw [abs_mul, abs_div, abs_of_pos h1, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * δ)]
  calc _ ≤ 1 / δ * M := by
        gcongr
        · linarith
        · exact hb _
    _ = _ := by ring

theorem ker_far (h1 : 0 < δ) (h0 : ∀ x : ℝ × ℝ, 1 < |x.1| → g x = 0) (μ : ℝ) (p : ℝ × ℝ) (t' : ℝ)
    (h : ¬ |(1 - 2 * δ) * Real.cos t' - Real.cos p.2| ≤ δ) : ker g δ μ (p, t') = 0 := by
  unfold ker
  rw [h0, mul_zero]
  simp only; rw [abs_div, abs_of_pos h1, lt_div_iff₀ h1, one_mul]; exact not_le.1 h

/-- An integral over `t'` or `t` of a kernel with support near the diagonal. -/
theorem lintegral_le_of {f : ℝ → ℝ} {y η A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ t ∈ Ioo 0 Real.pi, |f t| ≤ {t | |Real.cos t - y| ≤ η}.indicator (fun t => A * Real.sin t) t) :
    ∫⁻ t, ENNReal.ofReal |f t| ∂nu ≤ ENNReal.ofReal (A * (2 * η)) := by
  rw [ENNReal.ofReal_mul hA]
  refine le_trans ?_ (mul_le_mul_right (lintegral_sin_le y η) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => (ENNReal.ofReal_le_ofReal (hf t ht)).trans ?_
  by_cases h : t ∈ {t | |Real.cos t - y| ≤ η}
  · rw [indicator_of_mem h, indicator_of_mem h, ENNReal.ofReal_mul hA]
  · rw [indicator_of_notMem h, indicator_of_notMem h]; simp

theorem near_iff (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) {x Y : ℝ} (h : |(1 - 2 * δ) * x - Y| ≤ δ) : |x - Y / (1 - 2 * δ)| ≤ 2 * δ := by
  have hr : 0 < 1 - 2 * δ := by linarith
  rw [show x - Y / (1 - 2 * δ) = ((1 - 2 * δ) * x - Y) / (1 - 2 * δ) by field_simp, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  nlinarith

/-- The two bounds for the kernel on the functions. -/
theorem ker_in (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) (hM : 0 ≤ M) (hb : ∀ x, |g x| ≤ M) (h0 : ∀ x : ℝ × ℝ, 1 < |x.1| → g x = 0) (μ : ℝ) :
    (∀ p : ℝ × ℝ, ∫⁻ t', ENNReal.ofReal |ker g δ μ (p, t') * Real.sin t'| ∂nu ≤ ENNReal.ofReal (4 * M)) ∧
      ∀ s, ∀ t' ∈ Ioo 0 Real.pi, ∫⁻ t, ENNReal.ofReal |ker g δ μ ((s, t), t') * Real.sin t'| ∂nu ≤ ENNReal.ofReal (4 * M) := by
  have hMd : 0 ≤ M / δ := by positivity
  constructor
  · intro p
    refine (lintegral_le_of (f := fun t' => ker g δ μ (p, t') * Real.sin t') (y := Real.cos p.2 / (1 - 2 * δ)) (η := 2 * δ) hMd
      fun t' ht' => ?_).trans_eq (by congr 1; field_simp; ring)
    have hs := Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2
    have hk := ker_le h1 h2 hb μ p t'
    rw [abs_mul, abs_of_pos hs]
    by_cases h : |(1 - 2 * δ) * Real.cos t' - Real.cos p.2| ≤ δ
    · rw [indicator_of_mem (show t' ∈ {t | |Real.cos t - Real.cos p.2 / (1 - 2 * δ)| ≤ 2 * δ} from near_iff h1 h2 h)]; gcongr
    · rw [ker_far h1 h0 μ p t' h, abs_zero, zero_mul]; exact indicator_apply_nonneg fun _ => by positivity
  · intro s t' ht'
    refine (lintegral_le_of (f := fun t => ker g δ μ ((s, t), t') * Real.sin t') (y := (1 - 2 * δ) * Real.cos t') (η := δ)
      (A := M / δ * 2) (by positivity) fun t ht => ?_).trans_eq (by congr 1; field_simp; ring)
    have hs := Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2
    have hs' := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hk := ker_le h1 h2 hb μ (s, t) t'
    rw [abs_mul, abs_of_pos hs]
    by_cases h : |(1 - 2 * δ) * Real.cos t' - Real.cos t| ≤ δ
    · rw [indicator_of_mem (show t ∈ {t | |Real.cos t - (1 - 2 * δ) * Real.cos t'| ≤ δ} by rw [mem_ofPred_eq, abs_sub_comm]; exact h),
        mul_assoc]
      gcongr
      exact sin_le_two h1 h2 ht ht' h
    · rw [ker_far h1 h0 μ (s, t) t' h, abs_zero, zero_mul]; exact indicator_apply_nonneg fun _ => by positivity

/-- The two bounds for the kernel on the outputs. -/
theorem ker_out (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) (hM : 0 ≤ M) (hb : ∀ x, |g x| ≤ M) (h0 : ∀ x : ℝ × ℝ, 1 < |x.1| → g x = 0) (μ : ℝ) :
    (∀ s, ∀ t ∈ Ioo 0 Real.pi, ∫⁻ t', ENNReal.ofReal |ker g δ μ ((s, t), t') * Real.sin t| ∂nu ≤ ENNReal.ofReal (28 * M)) ∧
      ∀ s t', ∫⁻ t, ENNReal.ofReal |ker g δ μ ((s, t), t') * Real.sin t| ∂nu ≤ ENNReal.ofReal (2 * M) := by
  have hMd : 0 ≤ M / δ := by positivity
  have hr : 0 < 1 - 2 * δ := by linarith
  constructor
  · intro s t ht
    set E := {t' | |Real.cos t' - Real.cos t / (1 - 2 * δ)| ≤ 2 * δ} with hE
    have hEm : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
    have hs' := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hq := Real.sq_sqrt h1.le
    have key : ∀ t' ∈ Ioo 0 Real.pi, ENNReal.ofReal |ker g δ μ ((s, t), t') * Real.sin t| ≤
        ENNReal.ofReal (M / δ) * E.indicator (fun t => ENNReal.ofReal (Real.sin t)) t' +
          ENNReal.ofReal (M / δ * (3 * √δ)) * E.indicator 1 t' := fun t' ht' => by
      have hs := Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2
      have hk := ker_le h1 h2 hb μ (s, t) t'
      rw [abs_mul, abs_of_pos hs']
      by_cases h : |(1 - 2 * δ) * Real.cos t' - Real.cos t| ≤ δ
      · rw [indicator_of_mem (show t' ∈ E from near_iff h1 h2 h), indicator_of_mem (show t' ∈ E from near_iff h1 h2 h), Pi.one_apply, mul_one,
          ← ENNReal.ofReal_mul hMd, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        exact sin_le_add h1 h2 ht' h
      · rw [ker_far h1 h0 μ (s, t) t' h, abs_zero, zero_mul]; simp
    refine (setLIntegral_mono' measurableSet_Ioo key).trans ?_
    have m1 : Measurable (E.indicator fun t => ENNReal.ofReal (Real.sin t)) := (by fun_prop : Measurable _).indicator hEm
    rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one hEm, Measure.restrict_apply hEm, inter_comm]
    calc _ ≤ ENNReal.ofReal (M / δ) * ENNReal.ofReal (2 * (2 * δ)) +
          ENNReal.ofReal (M / δ * (3 * √δ)) * ENNReal.ofReal (Real.pi * √(2 * δ)) := by
          gcongr
          · exact lintegral_sin_le _ _
          · exact volume_cos_le _ _
      _ ≤ _ := by
          have hpi := Real.pi_pos
          rw [← ENNReal.ofReal_mul hMd, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have a1 : √(2 * δ) ≤ 2 * √δ := by
            rw [Real.sqrt_le_left (by positivity), mul_pow, hq]; linarith
          have a2 : M / δ * (3 * √δ) * (Real.pi * √(2 * δ)) ≤ M / δ * (3 * √δ) * (4 * (2 * √δ)) := by
            gcongr; exact Real.pi_le_four
          have a3 : M / δ * (3 * √δ) * (4 * (2 * √δ)) = 24 * M := by
            rw [show M / δ * (3 * √δ) * (4 * (2 * √δ)) = 24 * (M / δ) * √δ ^ 2 by ring, hq]; field_simp
          have a4 : M / δ * (2 * (2 * δ)) = 4 * M := by field_simp; ring
          linarith
  · intro s t'
    refine (lintegral_le_of (f := fun t => ker g δ μ ((s, t), t') * Real.sin t) (y := (1 - 2 * δ) * Real.cos t') (η := δ)
      hMd fun t ht => ?_).trans_eq (by congr 1; field_simp)
    have hs' := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hk := ker_le h1 h2 hb μ (s, t) t'
    rw [abs_mul, abs_of_pos hs']
    by_cases h : |(1 - 2 * δ) * Real.cos t' - Real.cos t| ≤ δ
    · rw [indicator_of_mem (show t ∈ {t | |Real.cos t - (1 - 2 * δ) * Real.cos t'| ≤ δ} by rw [mem_ofPred_eq, abs_sub_comm]; exact h)]
      gcongr
    · rw [ker_far h1 h0 μ (s, t) t' h, abs_zero, zero_mul]; exact indicator_apply_nonneg fun _ => by positivity

end HalfStrip.Tail
