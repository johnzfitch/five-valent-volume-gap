/-
The Bessel function `J₀` as an average of cosines, and the kernel `j(x, v) = ½ J₀(w x/2)`, `w = √(c² - v²)`, of the operator `(w² + 4 ∂_U²)^{-1/2}`.
The kernel satisfies `4 j_{xv} = v x j` and `j(0, v) = ½`; this is proved in integrated form.
-/
import HalfStrip.FreeTailSymbols

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology
open scoped Interval

/-- `J₀(y) = (1/π) ∫_0^π cos(y sin θ) dθ`. -/
noncomputable def J0 (y : ℝ) : ℝ := 1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (y * Real.sin θ)

/-- The derivative of `J₀`. -/
noncomputable def J0' (y : ℝ) : ℝ := -(1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.sin (y * Real.sin θ))

/-- Interval integrals of continuous functions can be exchanged. -/
theorem swap_interval {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y :=
   intervalIntegral_intervalIntegral_swap
    ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

theorem continuous_J0 : Continuous J0 := by
  unfold J0
  fun_prop

theorem continuous_J0' : Continuous J0' := by
  unfold J0'
  fun_prop

theorem J0_zero : J0 0 = 1 := by
  simp [J0, Real.pi_ne_zero]

theorem abs_J0_le (y : ℝ) : |J0 y| ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (C := 1) (f := fun θ => Real.cos (y * Real.sin θ))
    (fun θ _ => by simpa using Real.abs_cos_le_one _)
  rw [J0, abs_mul, abs_of_pos (by positivity)]
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos, one_mul] at h
  calc _ ≤ 1 / Real.pi * Real.pi := by gcongr
    _ = 1 := by field_simp

theorem hasDerivAt_J0 (y : ℝ) : HasDerivAt J0 (J0' y) y := by
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := Real.pi) (x₀ := y) (s := univ)
    (F := fun y θ => Real.cos (y * Real.sin θ)) (F' := fun y θ => -(Real.sin θ * Real.sin (y * Real.sin θ))) (bound := fun _ => 1) univ_mem
    (Eventually.of_forall fun x => (by fun_prop : Continuous fun θ => Real.cos (x * Real.sin θ)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun θ => Real.cos (y * Real.sin θ)).intervalIntegrable _ _)
    (by fun_prop : Continuous fun θ => -(Real.sin θ * Real.sin (y * Real.sin θ))).aestronglyMeasurable
    (Eventually.of_forall fun θ _ x _ => by
      rw [norm_neg, norm_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans (mul_one _).le)
    (by simp)
    (Eventually.of_forall fun θ _ x _ => by
      refine (((hasDerivAt_id x).mul_const (Real.sin θ)).cos).congr_deriv ?_
      simp only [id]
      ring)).2
  refine (h.const_mul (1 / Real.pi)).congr_deriv ?_
  rw [J0', intervalIntegral.integral_neg, mul_neg]

/-- Bessel's equation in integrated form. -/
theorem J0_ode (y : ℝ) : y * J0' y = -∫ t in (0 : ℝ)..y, t * J0 t := by
  have e1 : ∀ θ, y * (Real.sin θ * Real.sin (y * Real.sin θ)) =
      ∫ t in (0 : ℝ)..y, (Real.sin θ * Real.sin (t * Real.sin θ) + t * Real.sin θ ^ 2 * Real.cos (t * Real.sin θ)) := by
    intro θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t * (Real.sin θ * Real.sin (t * Real.sin θ)))]
    · simp
    · intro t _
      have h := (hasDerivAt_id t).mul ((((hasDerivAt_id t).mul_const (Real.sin θ)).sin).const_mul (Real.sin θ))
      refine h.congr_deriv ?_
      simp only [id]
      ring
    · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have e2 : ∀ t, ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ * Real.sin (t * Real.sin θ) + t * Real.sin θ ^ 2 * Real.cos (t * Real.sin θ) -
      t * Real.cos (t * Real.sin θ)) = 0 := by
    intro t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => -(Real.cos θ * Real.sin (t * Real.sin θ)))]
    · simp
    · intro θ _
      have h := ((Real.hasDerivAt_cos θ).mul (((Real.hasDerivAt_sin θ).const_mul t).sin)).neg
      refine h.congr_deriv ?_
      linear_combination (-t * Real.cos (t * Real.sin θ)) * Real.sin_sq_add_cos_sq θ
    · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have e3 : ∫ t in (0 : ℝ)..y, t * J0 t = 1 / Real.pi * ∫ t in (0 : ℝ)..y, ∫ θ in (0 : ℝ)..Real.pi, t * Real.cos (t * Real.sin θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [J0, intervalIntegral.integral_const_mul]
    ring
  have e4 : ∫ t in (0 : ℝ)..y, ∫ θ in (0 : ℝ)..Real.pi, t * Real.cos (t * Real.sin θ) =
      ∫ t in (0 : ℝ)..y, ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ * Real.sin (t * Real.sin θ) + t * Real.sin θ ^ 2 * Real.cos (t * Real.sin θ)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := e2 t
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)] at this
    linarith
  rw [e3, e4, swap_interval (by fun_prop), J0']
  simp_rw [← e1]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The kernel `j(x, v) = ½ J₀(w x/2)`. -/
noncomputable def jk (c v x : ℝ) : ℝ := 1 / 2 * J0 (wall c v * x / 2)

theorem continuous_wall (c : ℝ) : Continuous (wall c) := by
  unfold wall
  fun_prop

theorem continuous_jk (c : ℝ) : Continuous fun p : ℝ × ℝ => jk c p.1 p.2 := by
  unfold jk
  have := continuous_wall c
  have := continuous_J0
  fun_prop

theorem abs_jk_le (c v x : ℝ) : |jk c v x| ≤ 1 := by
  have := abs_J0_le (wall c v * x / 2)
  rw [jk, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

theorem hasDerivAt_jk {c v : ℝ} (hv : v ∈ Ioo (-c) c) (x : ℝ) :
    HasDerivAt (fun v => jk c v x) (v / 4 * ∫ z in (0 : ℝ)..x, z * jk c v z) v := by
  have hp : 0 < c ^ 2 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hw : 0 < wall c v := Real.sqrt_pos.2 hp
  have h1 : HasDerivAt (wall c) (-v / wall c v) v := by
    have h := (((hasDerivAt_pow 2 v).const_sub (c ^ 2)).sqrt hp.ne')
    refine h.congr_deriv ?_
    have : √(c ^ 2 - v ^ 2) = wall c v := rfl
    rw [this]
    field_simp
    simp
  have h2 := ((hasDerivAt_J0 (wall c v * x / 2)).comp v ((h1.mul_const x).div_const 2)).const_mul (1 / 2 : ℝ)
  refine h2.congr_deriv ?_
  have h3 := J0_ode (wall c v * x / 2)
  have h4 : ∫ t in (0 : ℝ)..wall c v * x / 2, t * J0 t = (wall c v / 2) ^ 2 * ∫ z in (0 : ℝ)..x, z * J0 (wall c v * z / 2) := by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := x) (fun t => t * J0 t) (wall c v / 2)
    rw [mul_zero, smul_eq_mul] at h
    rw [show wall c v * x / 2 = wall c v / 2 * x by ring, ← h, sq, mul_assoc, ← intervalIntegral.integral_const_mul (wall c v / 2) (fun z => z * _)]
    congr 1
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [show wall c v / 2 * z = wall c v * z / 2 by ring]
    ring
  have h5 : ∫ z in (0 : ℝ)..x, z * jk c v z = 1 / 2 * ∫ z in (0 : ℝ)..x, z * J0 (wall c v * z / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [jk]
    ring
  rw [h4] at h3
  rw [h5]
  field_simp at h3 ⊢
  linear_combination (-2 * v) * h3

/-- The equation `4 j_{xv} = v x j`, integrated. -/
theorem jk_sub {c v v' : ℝ} (h' : -c ≤ v') (hv' : v' ≤ v) (hv : v ≤ c) (x : ℝ) :
    jk c v x - jk c v' x = ∫ s in v'..v, s / 4 * ∫ z in (0 : ℝ)..x, z * jk c s z := by
  have hc := continuous_jk c
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv' (f := fun v => jk c v x) ?_ ?_ ?_).symm
  · exact (by fun_prop : Continuous fun v => jk c v x).continuousOn
  · intro s hs
    exact hasDerivAt_jk ⟨by linarith [hs.1], by linarith [hs.2]⟩ x
  · refine Continuous.intervalIntegrable ?_ _ _
    have : Continuous fun s => ∫ z in (0 : ℝ)..x, z * jk c s z :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s z => z * jk c s z) (by fun_prop) 0 x
    fun_prop

end HalfStrip.FreeTail.Flat
