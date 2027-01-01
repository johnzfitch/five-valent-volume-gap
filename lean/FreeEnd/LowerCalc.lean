/-
The lower bound of `form_limit`, part 3: the squared norms of the slices of a function `F` and of its derivative `F_t`, with the inequalities
for their derivatives in `s` that `2 F_{st} + V F = g` gives.
-/
import FreeEnd.RightMassLocal

namespace FreeEnd.Lower.Calc

open MeasureTheory Set HalfStrip FreeEnd.RightMass

theorem cs {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) : (∫ x in (0 : ℝ)..t, f x) ^ 2 ≤ t * ∫ x in (0 : ℝ)..t, f x ^ 2 := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  have := sq_setIntegral_le (μ := volume.restrict (Ioc 0 t)) (f := f) ((hf.intervalIntegrable 0 t).1) (((hf.pow 2).intervalIntegrable 0 t).1)
  rwa [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le ht, sub_zero] at this

theorem hasDerivAt_param {k k' : ℝ × ℝ → ℝ} (hk : Continuous k) (hk' : Continuous k') (h : ∀ s t, HasDerivAt (fun x => k (x, t)) (k' (s, t)) s)
    (a b s : ℝ) : HasDerivAt (fun s => ∫ t in a..b, k (s, t)) (∫ t in a..b, k' (s, t)) s := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hk'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s t => k (s, t)) (F' := fun s t => k' (s, t)) (bound := fun _ => C)
    (s := Metric.ball s 1) (Metric.ball_mem_nhds s one_pos) (.of_forall fun x => (by fun_prop : Continuous fun t => k (x, t)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun t => k (s, t)).intervalIntegrable _ _) (by fun_prop : Continuous fun t => k' (s, t)).aestronglyMeasurable
    (.of_forall fun t ht x hx => hC (x, t) ⟨?_, uIoc_subset_uIcc ht⟩) intervalIntegrable_const (.of_forall fun t _ x _ => h x t)).2
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have := abs_lt.1 hx
  constructor <;> linarith [this.1, this.2]

/-- The derivative `F_t`. -/
noncomputable def Ft (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

/-- The primitive of `F_t` in `t`; it is `F` for `s ≥ 0`. -/
noncomputable def P (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ x in (0 : ℝ)..p.2, Ft F (p.1, x)

/-- The primitive of `F_{st}` in `t`. -/
noncomputable def N (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ x in (0 : ℝ)..p.2, mixed F (p.1, x)

/-- The squared norm of the slice of `F_t`. -/
noncomputable def z (F : ℝ × ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..Real.pi, Ft F (s, t) ^ 2

/-- The squared norm of the slice of `F`. -/
noncomputable def q (F : ℝ × ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..Real.pi, P F (s, t) ^ 2

variable {F : ℝ × ℝ → ℝ}

theorem continuous_Ft (hF : ContDiff ℝ 2 F) : Continuous (Ft F) := (contDiff_dt hF).continuous

theorem continuous_P (hF : ContDiff ℝ 2 F) : Continuous (P F) := by
  have := continuous_Ft hF
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (by fun_prop) continuous_snd

theorem continuous_N (hF : ContDiff ℝ 2 F) : Continuous (N F) := by
  have := mixed_continuous hF
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (by fun_prop) continuous_snd

theorem P_eq (hF : ContDiff ℝ 2 F) {s : ℝ} (h : F (s, 0) = 0) (t : ℝ) : P F (s, t) = F (s, t) := by
  have hc : Continuous fun y => Ft F (s, y) := by have := continuous_Ft hF; fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_snd hF s y) (hc.intervalIntegrable 0 t)
  rw [h, sub_zero] at this
  exact this

theorem hasDerivAt_P (hF : ContDiff ℝ 2 F) (s t : ℝ) : HasDerivAt (fun s => P F (s, t)) (N F (s, t)) s :=
  hasDerivAt_param (continuous_Ft hF) (mixed_continuous hF) (fun s t => hasDerivAt_fst hF s t) 0 t s

theorem hasDerivAt_z (hF : ContDiff ℝ 2 F) (s : ℝ) : HasDerivAt (z F) (∫ t in (0 : ℝ)..Real.pi, 2 * Ft F (s, t) * mixed F (s, t)) s := by
  have h1 := continuous_Ft hF
  have h2 := mixed_continuous hF
  refine hasDerivAt_param (k := fun p => Ft F p ^ 2) (k' := fun p => 2 * Ft F p * mixed F p) (by fun_prop) (by fun_prop) (fun s t => ?_) 0 Real.pi s
  have h : HasDerivAt (fun x => Ft F (x, t)) (mixed F (s, t)) s := hasDerivAt_fst hF s t
  simpa using h.fun_pow 2

theorem hasDerivAt_q (hF : ContDiff ℝ 2 F) (s : ℝ) : HasDerivAt (q F) (∫ t in (0 : ℝ)..Real.pi, 2 * P F (s, t) * N F (s, t)) s := by
  have h1 := continuous_P hF
  have h2 := continuous_N hF
  refine hasDerivAt_param (k := fun p => P F p ^ 2) (k' := fun p => 2 * P F p * N F p) (by fun_prop) (by fun_prop) (fun s t => ?_) 0 Real.pi s
  simpa using (hasDerivAt_P hF s t).fun_pow 2

theorem z_nonneg (s : ℝ) : 0 ≤ z F s := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => sq_nonneg _

theorem q_nonneg (s : ℝ) : 0 ≤ q F s := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => sq_nonneg _

/-- The Hölder bound in `t`. -/
theorem P_sub_sq (hF : ContDiff ℝ 2 F) (s : ℝ) {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (ht' : t' ≤ Real.pi) :
    (P F (s, t') - P F (s, t)) ^ 2 ≤ (t' - t) * z F s := by
  have hc : Continuous fun y => Ft F (s, y) := by have := continuous_Ft hF; fun_prop
  have h1 : P F (s, t') - P F (s, t) = ∫ x in (0 : ℝ)..(t' - t), Ft F (s, x + t) := by
    rw [intervalIntegral.integral_comp_add_right (fun x => Ft F (s, x)), zero_add, sub_add_cancel]
    exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  rw [h1]
  refine (cs (hc.comp (continuous_add_const t)) (sub_nonneg.2 htt)).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 htt))
  simp only [Function.comp]
  rw [intervalIntegral.integral_comp_add_right (fun x => Ft F (s, x) ^ 2), zero_add, sub_add_cancel]
  exact intervalIntegral.integral_mono_interval ht htt ht' (.of_forall fun _ => sq_nonneg _) ((hc.pow 2).intervalIntegrable _ _)

theorem P_sq (hF : ContDiff ℝ 2 F) (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) : P F (s, t) ^ 2 ≤ t * z F s := by
  have := P_sub_sq hF s le_rfl ht.1 ht.2
  rwa [show P F (s, 0) = 0 from intervalIntegral.integral_same, sub_zero, sub_zero] at this

theorem q_le (hF : ContDiff ℝ 2 F) (s : ℝ) : q F s ≤ 10 * z F s := by
  have hc := continuous_P hF
  have hpi := Real.pi_pos
  have h1 : q F s ≤ ∫ t in (0 : ℝ)..Real.pi, Real.pi * z F s :=
    intervalIntegral.integral_mono_on hpi.le ((by fun_prop : Continuous fun t => P F (s, t) ^ 2).intervalIntegrable _ _) intervalIntegrable_const
      fun t ht => (P_sq hF s ht).trans (mul_le_mul_of_nonneg_right ht.2 (z_nonneg s))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  nlinarith [z_nonneg (F := F) s, Real.pi_lt_d2, mul_nonneg (sub_nonneg.2 Real.pi_lt_d2.le) (z_nonneg (F := F) s),
    mul_nonneg (mul_nonneg (sub_nonneg.2 Real.pi_lt_d2.le) hpi.le) (z_nonneg (F := F) s)]

/-- The inequality for `F_t`. -/
theorem abs_deriv_z (hF : ContDiff ℝ 2 F) {s v η : ℝ} {V g : ℝ → ℝ} (hg : Continuous g) (hη : 0 < η)
    (hv : ∀ t ∈ Ioo 0 Real.pi, |V t| ≤ v) (h : ∀ t, 2 * mixed F (s, t) + V t * P F (s, t) = g t) :
    |∫ t in (0 : ℝ)..Real.pi, 2 * Ft F (s, t) * mixed F (s, t)| ≤ (η + 6 * v) * z F s + 3 / η * ∫ t in (0 : ℝ)..Real.pi, g t ^ 2 := by
  have hpi := Real.pi_pos
  have c1 : Continuous fun t => Ft F (s, t) := by have := continuous_Ft hF; fun_prop
  have c2 : Continuous fun t => P F (s, t) := by have := continuous_P hF; fun_prop
  have c3 : Continuous fun t => mixed F (s, t) := by have := mixed_continuous hF; fun_prop
  have hv0 : 0 ≤ v := (abs_nonneg _).trans (hv (Real.pi / 2) ⟨by linarith, by linarith⟩)
  have h1 : |∫ t in (0 : ℝ)..Real.pi, 2 * Ft F (s, t) * mixed F (s, t)| ≤
      ∫ t in (0 : ℝ)..Real.pi, ((η + v / 2) * Ft F (s, t) ^ 2 + v / 2 * P F (s, t) ^ 2 + 3 / η * g t ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hpi.le ?_ ((by fun_prop : Continuous _).intervalIntegrable _ _)
    filter_upwards [Ioo_ae_eq_Ioc.symm.le] with t h0 ht
    have hb := hv t (h0 ht)
    set a := Ft F (s, t)
    set p := P F (s, t)
    have e : 2 * a * mixed F (s, t) = a * g t - V t * (a * p) := by rw [← h t]; ring
    have h2 : |V t * (a * p)| ≤ v * ((a ^ 2 + p ^ 2) / 2) := by
      rw [abs_mul]
      refine mul_le_mul hb ?_ (abs_nonneg _) hv0
      rw [abs_mul, ← sq_abs a, ← sq_abs p]; nlinarith [sq_nonneg (|a| - |p|)]
    have h3 : |a * g t| ≤ η * a ^ 2 + 3 / η * g t ^ 2 := by
      have h4 : 0 ≤ (η * |a| - |g t| / 2) ^ 2 / η := by positivity
      have h5 : (η * |a| - |g t| / 2) ^ 2 / η = η * a ^ 2 - |a| * |g t| + 1 / (4 * η) * g t ^ 2 := by
        rw [← sq_abs a, ← sq_abs (g t)]; field_simp; ring
      have h6 : 1 / (4 * η) * g t ^ 2 ≤ 3 / η * g t ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [div_le_div_iff₀ (by positivity) hη]; linarith
      rw [abs_mul]; linarith
    rw [Real.norm_eq_abs, e]
    linarith [abs_sub (a * g t) (V t * (a * p))]
  refine h1.trans ?_
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h7 := mul_le_mul_of_nonneg_left (q_le hF s) (half_pos_of hv0)
  change _ * z F s + v / 2 * q F s + _ ≤ _
  linarith [mul_nonneg hv0 (z_nonneg (F := F) s)]
where half_pos_of {v : ℝ} (h : 0 ≤ v) : 0 ≤ v / 2 := by positivity

/-- The inequality for `F`. -/
theorem abs_deriv_q (hF : ContDiff ℝ 2 F) {s v η : ℝ} {V g : ℝ → ℝ} (hV : Continuous V) (hg : Continuous g) (hη : 0 < η)
    (hv : ∀ t ∈ Ioo 0 Real.pi, |V t| ≤ v) (h : ∀ t, 2 * mixed F (s, t) + V t * P F (s, t) = g t) :
    |∫ t in (0 : ℝ)..Real.pi, 2 * P F (s, t) * N F (s, t)| ≤ (η + 6 * v) * q F s + 3 / η * ∫ t in (0 : ℝ)..Real.pi, g t ^ 2 := by
  have hpi := Real.pi_pos
  have c2 : Continuous fun t => P F (s, t) := by have := continuous_P hF; fun_prop
  have c3 : Continuous fun t => mixed F (s, t) := by have := mixed_continuous hF; fun_prop
  have hv0 : 0 ≤ v := (abs_nonneg _).trans (hv (Real.pi / 2) ⟨by linarith, by linarith⟩)
  set I := ∫ t in (0 : ℝ)..Real.pi, |P F (s, t)| with hI
  set G := ∫ t in (0 : ℝ)..Real.pi, g t ^ 2 with hG
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hpi.le fun _ _ => abs_nonneg _
  have hI2 : I ^ 2 ≤ Real.pi * q F s := by
    have := cs c2.abs hpi.le
    simp only [sq_abs] at this
    exact this
  have h1 : |∫ t in (0 : ℝ)..Real.pi, 2 * P F (s, t) * N F (s, t)| ≤
      ∫ t in (0 : ℝ)..Real.pi, (η * P F (s, t) ^ 2 + v * I * |P F (s, t)| + Real.pi / (4 * η) * G) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hpi.le (.of_forall fun t ht => ?_) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    set p := P F (s, t)
    have e : 2 * N F (s, t) = (∫ x in (0 : ℝ)..t, g x) - ∫ x in (0 : ℝ)..t, V x * P F (s, x) := by
      rw [N, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun x _ => by simp only [← h x]; ring
    have h2 : (∫ x in (0 : ℝ)..t, g x) ^ 2 ≤ Real.pi * G := by
      refine (cs hg ht.1.le).trans (mul_le_mul ht.2 ?_ (intervalIntegral.integral_nonneg ht.1.le fun _ _ => sq_nonneg _) hpi.le)
      exact intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2 (.of_forall fun _ => sq_nonneg _) ((hg.pow 2).intervalIntegrable _ _)
    have h3 : |∫ x in (0 : ℝ)..t, V x * P F (s, x)| ≤ v * I := by
      have h4 : |∫ x in (0 : ℝ)..t, V x * P F (s, x)| ≤ ∫ x in (0 : ℝ)..t, v * |P F (s, x)| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1.le ?_ ((by fun_prop : Continuous _).intervalIntegrable _ _)
        filter_upwards [Ioo_ae_eq_Ioc.symm.le] with x h0 hx
        have h0' := h0 hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hv x ⟨h0'.1, h0'.2.trans_le ht.2⟩) (abs_nonneg _)
      rw [intervalIntegral.integral_const_mul] at h4
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ hv0)
      exact intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2 (.of_forall fun _ => abs_nonneg _) (c2.abs.intervalIntegrable _ _)
    set a := ∫ x in (0 : ℝ)..t, g x
    have h5 : |p * a| ≤ η * p ^ 2 + Real.pi / (4 * η) * G := by
      have h4 : 0 ≤ (η * |p| - |a| / 2) ^ 2 / η := by positivity
      have h5 : (η * |p| - |a| / 2) ^ 2 / η = η * p ^ 2 - |p| * |a| + 1 / (4 * η) * a ^ 2 := by
        rw [← sq_abs p, ← sq_abs a]; field_simp; ring
      have h6 : 1 / (4 * η) * a ^ 2 ≤ 1 / (4 * η) * (Real.pi * G) := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h7 : 1 / (4 * η) * (Real.pi * G) = Real.pi / (4 * η) * G := by ring
      rw [abs_mul]; linarith
    have h8 : |p * ∫ x in (0 : ℝ)..t, V x * P F (s, x)| ≤ v * I * |p| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    rw [Real.norm_eq_abs, show 2 * p * N F (s, t) = p * (2 * N F (s, t)) by ring, e, mul_sub]
    linarith [abs_sub (p * a) (p * ∫ x in (0 : ℝ)..t, V x * P F (s, x))]
  refine h1.trans ?_
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  change η * q F s + v * I * I + _ ≤ _
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg hpi.le fun _ _ => sq_nonneg _
  have hp := Real.pi_lt_d2
  have k1 : v * I * I ≤ 6 * v * q F s := by
    have h2 := mul_le_mul_of_nonneg_left hI2 hv0
    have h3 := mul_nonneg hv0 (q_nonneg (F := F) s)
    nlinarith
  have k2 : Real.pi * (Real.pi / (4 * η) * G) ≤ 3 / η * G := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hG0
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hη]
    have h2 : Real.pi * Real.pi ≤ 12 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h2 hη.le]
  linarith

end FreeEnd.Lower.Calc
