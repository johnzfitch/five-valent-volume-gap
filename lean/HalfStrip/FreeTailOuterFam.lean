/-
The outer part of a tail, 23: the inner part of the symbol is small, and a countable family of test functions.
-/
import HalfStrip.FreeTailOuterSmall

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ}

theorem inner_eq (δ : ℝ) {w : ℝ} (hw : 0 ≤ w) (ξ : ℝ) : flat δ w ξ - outer w (flat δ w) ξ = (((√(w ^ 2 - (4 * Real.pi * ξ) ^ 2) / (δ + √(w ^ 2 - (4 * Real.pi * ξ) ^ 2))) ^ 3 : ℝ) : ℂ) := by
  by_cases h : |4 * Real.pi * ξ| ≤ w
  · rw [outer, ite_eq_right (not_lt.mpr h), sub_zero, flat, zeta, ite_eq_left h]; push_cast; rfl
  · have : √(w ^ 2 - (4 * Real.pi * ξ) ^ 2) = 0 := by
      refine Real.sqrt_eq_zero_of_nonpos ?_
      rw [← sq_abs (4 * Real.pi * ξ)]; have := pow_le_pow_left₀ hw (not_le.mp h).le 2; linarith
    rw [outer, ite_eq_left (not_le.mp h), sub_self, this]; simp

theorem sq_diff {w x y : ℝ} (hw : 0 ≤ w) : |√(w ^ 2 - x ^ 2) ^ 2 - √(w ^ 2 - y ^ 2) ^ 2| ≤ 2 * w * |x - y| := by
  have key : ∀ x y : ℝ, √(w ^ 2 - x ^ 2) ^ 2 - √(w ^ 2 - y ^ 2) ^ 2 ≤ 2 * w * |x - y| := by
    intro x y
    have h1 : |y| - |x| ≤ |x - y| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub y x
    have hr : 0 ≤ 2 * w * |x - y| := by positivity
    by_cases hx : |x| ≤ w
    · have ex : √(w ^ 2 - x ^ 2) ^ 2 = w ^ 2 - |x| ^ 2 := by
        rw [Real.sq_sqrt (by rw [← sq_abs x]; nlinarith [abs_nonneg x]), sq_abs]
      have ey : w ^ 2 - min |y| w ^ 2 ≤ √(w ^ 2 - y ^ 2) ^ 2 := by
        rcases le_total |y| w with hy | hy
        · rw [min_eq_left hy, sq_abs, Real.sq_sqrt (by rw [← sq_abs y]; nlinarith [abs_nonneg y])]
        · rw [min_eq_right hy]; nlinarith [sq_nonneg (√(w ^ 2 - y ^ 2))]
      have hm : min |y| w ≤ w := min_le_right _ _
      have hm2 : min |y| w ≤ |y| := min_le_left _ _
      have hm0 : 0 ≤ min |y| w := le_min (abs_nonneg _) hw
      have : (min |y| w - |x|) * (min |y| w + |x|) ≤ |x - y| * (2 * w) := by
        rcases le_total (min |y| w) |x| with h | h
        · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
        · exact mul_le_mul (by linarith) (by linarith) (by positivity) (abs_nonneg _)
      rw [ex]; nlinarith
    · have : √(w ^ 2 - x ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by rw [← sq_abs x]; have := pow_le_pow_left₀ hw (not_le.mp hx).le 2; linarith)
      rw [this]; nlinarith [sq_nonneg (√(w ^ 2 - y ^ 2))]
  exact abs_le.mpr ⟨by have := key y x; rw [abs_sub_comm] at this; linarith, key x y⟩

theorem cube_diff (hδ : 0 < δ) {w s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hsw : s ≤ w) (htw : t ≤ w) :
    |(t / (δ + t)) ^ 3 - (s / (δ + s)) ^ 3| ≤ 2 * w / δ ^ 3 * |t ^ 2 - s ^ 2| := by
  set p := t / (δ + t) with hp
  set q := s / (δ + s) with hq
  have p0 : 0 ≤ p := by positivity
  have q0 : 0 ≤ q := by positivity
  have p1 : p ≤ t / δ := div_le_div_of_nonneg_left ht hδ (by linarith)
  have q1 : q ≤ s / δ := div_le_div_of_nonneg_left hs hδ (by linarith)
  have d : |p - q| ≤ |t - s| / δ := by
    have e : p - q = δ * (t - s) / ((δ + t) * (δ + s)) := by rw [hp, hq]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (by positivity : 0 < (δ + t) * (δ + s)), div_le_div_iff₀ (by positivity) hδ]
    nlinarith [mul_nonneg (abs_nonneg (t - s)) (by positivity : 0 ≤ δ * s + t * δ + t * s)]
  have hw : 0 ≤ w := hs.trans hsw
  calc |p ^ 3 - q ^ 3| = |p - q| * (p ^ 2 + p * q + q ^ 2) := by
        rw [show p ^ 3 - q ^ 3 = (p - q) * (p ^ 2 + p * q + q ^ 2) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ p ^ 2 + p * q + q ^ 2)]
    _ ≤ |t - s| / δ * (t / δ + s / δ) ^ 2 := by
        refine mul_le_mul d ?_ (by positivity) (by positivity)
        have : p + q ≤ t / δ + s / δ := add_le_add p1 q1
        nlinarith [pow_le_pow_left₀ (add_nonneg p0 q0) this 2, mul_nonneg p0 q0]
    _ = (t + s) / δ ^ 3 * (|t - s| * (t + s)) := by field_simp
    _ ≤ 2 * w / δ ^ 3 * (|t - s| * (t + s)) := by gcongr; linarith
    _ = _ := by rw [show t ^ 2 - s ^ 2 = (t - s) * (t + s) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t + s)]

/-- The inner part of the symbol is bounded by a multiple of `w`, together with its Lipschitz constant. -/
theorem inner_small (hc : 0 < c) (hδ : 0 < δ) : ∃ K : NNReal, ∀ w : NNReal, (w : ℝ) ≤ c → (∀ ξ, ‖starRingEnd ℂ (flat δ w ξ) - starRingEnd ℂ (outer w (flat δ w) ξ)‖ ≤ (K * w : NNReal)) ∧
    LipschitzWith (K * w) fun ξ => starRingEnd ℂ (flat δ w ξ) - starRingEnd ℂ (outer w (flat δ w) ξ) := by
  have hpi := Real.pi_pos
  refine ⟨⟨c ^ 2 / δ ^ 3 + 16 * Real.pi * c / δ ^ 3, by positivity⟩, fun w hw => ?_⟩
  have w0 : (0 : ℝ) ≤ w := w.2
  have e : ∀ ξ, starRingEnd ℂ (flat δ w ξ) - starRingEnd ℂ (outer w (flat δ w) ξ) =
      (((√((w : ℝ) ^ 2 - (4 * Real.pi * ξ) ^ 2) / (δ + √((w : ℝ) ^ 2 - (4 * Real.pi * ξ) ^ 2))) ^ 3 : ℝ) : ℂ) := by
    intro ξ; rw [← map_sub, inner_eq δ w0, Complex.conj_ofReal]
  have tw : ∀ x : ℝ, √((w : ℝ) ^ 2 - x ^ 2) ≤ w := fun x => Real.sqrt_le_iff.mpr ⟨w0, by nlinarith [sq_nonneg x]⟩
  constructor
  · intro ξ
    set t := √((w : ℝ) ^ 2 - (4 * Real.pi * ξ) ^ 2) with ht
    have t0 : 0 ≤ t := Real.sqrt_nonneg _
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    change _ ≤ (c ^ 2 / δ ^ 3 + 16 * Real.pi * c / δ ^ 3) * (w : ℝ)
    calc (t / (δ + t)) ^ 3 ≤ (w / δ) ^ 3 := by gcongr; exact tw _; linarith
      _ = (w : ℝ) ^ 2 / δ ^ 3 * w := by field_simp
      _ ≤ (c ^ 2 / δ ^ 3 + 16 * Real.pi * c / δ ^ 3) * w := by
        refine mul_le_mul_of_nonneg_right ?_ w0
        have : (w : ℝ) ^ 2 / δ ^ 3 ≤ c ^ 2 / δ ^ 3 := by gcongr
        have : 0 ≤ 16 * Real.pi * c / δ ^ 3 := by positivity
        linarith
  · refine LipschitzWith.of_dist_le_mul fun ξ η => ?_
    rw [e, e, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
    refine (cube_diff hδ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (tw _) (tw _)).trans ?_
    change _ ≤ ((c ^ 2 / δ ^ 3 + 16 * Real.pi * c / δ ^ 3) * (w : ℝ)) * |ξ - η|
    have h1 := sq_diff (x := 4 * Real.pi * ξ) (y := 4 * Real.pi * η) w0
    rw [show 4 * Real.pi * ξ - 4 * Real.pi * η = 4 * Real.pi * (ξ - η) by ring, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)] at h1
    calc _ ≤ 2 * (w : ℝ) / δ ^ 3 * (2 * w * (4 * Real.pi * |ξ - η|)) := by gcongr
      _ = 16 * Real.pi * w / δ ^ 3 * w * |ξ - η| := by ring
      _ ≤ 16 * Real.pi * c / δ ^ 3 * w * |ξ - η| := by gcongr
      _ ≤ _ := by
        have : 0 ≤ c ^ 2 / δ ^ 3 * w * |ξ - η| := by positivity
        linarith

/-- A countable family of test functions. -/
noncomputable def fam (q : ℚ × ℚ × ℕ) (U : ℝ) : ℝ := Real.smoothTransition (q.2.2 * (U - q.1)) * Real.smoothTransition (q.2.2 * (q.2.1 - U))

theorem fam_smooth (q : ℚ × ℚ × ℕ) : ContDiff ℝ ∞ (fam q) :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem fam_out (q : ℚ × ℚ × ℕ) {U : ℝ} (h : U ∉ Ioo (q.1 : ℝ) q.2.1) : fam q U = 0 := by
  have hn : (0 : ℝ) ≤ q.2.2 := Nat.cast_nonneg _
  by_cases h1 : U ≤ q.1
  · rw [fam, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn (by linarith)), zero_mul]
  · have : (q.2.1 : ℝ) ≤ U := not_lt.mp fun h2 => h ⟨not_le.mp h1, h2⟩
    rw [fam, Real.smoothTransition.zero_of_nonpos (x := _ * ((q.2.1 : ℝ) - U)) (mul_nonpos_of_nonneg_of_nonpos hn (by linarith)), mul_zero]

theorem fam_supp (q : ℚ × ℚ × ℕ) : HasCompactSupport (fam q) :=
  HasCompactSupport.intro (isCompact_Icc (a := (q.1 : ℝ)) (b := q.2.1)) fun _ hU => fam_out q fun h => hU (Ioo_subset_Icc_self h)

theorem fam_mem (q : ℚ × ℚ × ℕ) (U : ℝ) : 0 ≤ fam q U ∧ fam q U ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

theorem fam_lim (a b : ℚ) (U : ℝ) : Tendsto (fun m : ℕ => fam (a, b, m) U) atTop (𝓝 ((Ioo (a : ℝ) b).indicator 1 U)) := by
  by_cases h : U ∈ Ioo (a : ℝ) b
  · rw [indicator_of_mem h, Pi.one_apply]
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / (U - a)) (1 / (b - U)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
    have h1 := (le_max_left _ _).trans (hN.le.trans hm')
    have h2 := (le_max_right _ _).trans (hN.le.trans hm')
    rw [div_le_iff₀ (by linarith [h.1])] at h1
    rw [div_le_iff₀ (by linarith [h.2])] at h2
    rw [fam, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, one_mul]
  · rw [indicator_of_notMem h]
    exact tendsto_const_nhds.congr fun m => (fam_out (a, b, m) h).symm

/-- A locally integrable function that is orthogonal to the family is zero. -/
theorem fam_zero {F : ℝ → ℝ} (hF : LocallyIntegrable F) (h : ∀ q, ∫ U, fam q U * F U = 0) : F =ᵐ[volume] 0 := by
  have h1 : ∀ a b : ℚ, ∫ U in Ioo (a : ℝ) b, F U = 0 := by
    intro a b
    have iF : Integrable ((Ioo (a : ℝ) b).indicator F) := (integrable_indicator_iff measurableSet_Ioo).mpr ((hF.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    have := tendsto_integral_of_dominated_convergence (μ := volume) (F := fun (m : ℕ) U => fam (a, b, m) U * F U) (f := (Ioo (a : ℝ) b).indicator F)
      (fun U => ‖(Ioo (a : ℝ) b).indicator F U‖) (fun m => (fam_smooth _).continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable) iF.norm
      (fun m => ae_of_all _ fun U => ?_) (ae_of_all _ fun U => ?_)
    · simp only [h] at this
      rw [← integral_indicator measurableSet_Ioo]; exact (tendsto_nhds_unique this tendsto_const_nhds)
    · by_cases hU : U ∈ Ioo (a : ℝ) b
      · rw [indicator_of_mem hU, norm_mul, Real.norm_of_nonneg (fam_mem _ U).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (fam_mem _ U).2
      · rw [fam_out _ hU]; simp
    · have := (fam_lim a b U).mul_const (F U)
      by_cases hU : U ∈ Ioo (a : ℝ) b
      · rw [indicator_of_mem hU] at this ⊢; simpa using this
      · rw [indicator_of_notMem hU] at this ⊢; simpa using this
  have hg : ∀ x y : ℝ, IntervalIntegrable F volume x y := fun x y =>
    intervalIntegrable_iff.mpr ((hF.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have h2 : (fun x : ℝ => ∫ t in (0 : ℝ)..x, F t) = fun _ => 0 := by
    refine Continuous.ext_on Rat.denseRange_cast (intervalIntegral.continuous_primitive hg 0) continuous_const ?_
    rintro _ ⟨r, rfl⟩
    simp only
    rcases le_total (0 : ℝ) r with hr | hr
    · rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]; simpa using h1 0 r
    · rw [intervalIntegral.integral_of_ge hr, integral_Ioc_eq_integral_Ioo]; simpa using h1 r 0
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hF] with x hx
  have := hx 0
  rw [h2] at this
  exact this.unique (hasDerivAt_const x 0)

end HalfStrip.FreeTail.Outer
