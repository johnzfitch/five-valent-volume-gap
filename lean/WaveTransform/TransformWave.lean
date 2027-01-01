/-
The transform, part 16: what is used of the waves: joint measurability, the overlaps on `y < Y` up to `O(e^{-Y/2})`, the local mass, and the free form at `y = ∞`, all uniformly on compact
sets of energies.
-/
import WaveTransform.TransformUnif

namespace WaveTransform.Wave

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.OvC ZeroWaves.OvB
open scoped ContDiff

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ} {R L : ℕ}

/-- The two components as functions of the energy and the point, zero outside the end. -/
noncomputable def u1 (E : End) (U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (R : ℕ) (σ : ℝ) (p : ℝ × ℝ) : ℝ := (cyl E.rad).indicator (U R σ).1 p
noncomputable def u2 (E : End) (U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (R : ℕ) (σ : ℝ) (p : ℝ × ℝ) : ℝ := (cyl E.rad).indicator (U R σ).2 p

theorem in_box {p : ℝ × ℝ} (hp : p ∈ cyl E.rad) : p ∈ E.rad ×ˢ Icc 0 Real.pi := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩

theorem meas (hU : IsWaveFamily E U θ) (hR : E.Freq R) : Measurable (Function.uncurry (u1 E U R)) ∧ Measurable (Function.uncurry (u2 E U R)) := by
  have hm := CutW.meas E
  have key : ∀ f : ℝ → ℝ × ℝ → ℝ, (∀ p ∈ E.rad ×ˢ Icc 0 Real.pi, AnalyticOnNhd ℝ (fun σ => f σ p) univ) → (∀ σ, ContinuousOn (f σ) (E.rad ×ˢ Icc 0 Real.pi)) →
      Measurable (Function.uncurry fun σ p => (cyl E.rad).indicator (f σ) p) := fun f h1 h2 => by
    refine measurable_uncurry_of_continuous_of_measurable (u := fun σ p => (cyl E.rad).indicator (f σ) p) (fun p => ?_) fun σ => ?_
    · by_cases hp : p ∈ cyl E.rad
      · simp only [indicator_of_mem hp]
        exact continuousOn_univ.1 (h1 p (in_box hp)).continuousOn
      · simp only [indicator_of_notMem hp]; exact continuous_const
    · classical
      rw [← piecewise_eq_indicator]
      exact ((h2 σ).mono fun p hp => in_box hp).measurable_piecewise continuousOn_const hm
  exact ⟨key _ (fun p hp => (hU.analytic R hR p hp).1) fun σ => (hU.solution R hR σ).smooth.1.continuousOn,
    key _ (fun p hp => (hU.analytic R hR p hp).2) fun σ => (hU.solution R hR σ).smooth.2.continuousOn⟩

/-- The density of an overlap. -/
noncomputable def ov (U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (R L : ℕ) (σ τ : ℝ) (p : ℝ × ℝ) : ℝ := (U R σ).1 p * (U L τ).1 p + (U R σ).2 p * (U L τ).2 p

/-- The main term of an overlap on `y < Y`. -/
noncomputable def main (R : ℕ) (θ : ℕ → ℝ → ℝ) (σ τ Y : ℝ) : ℝ := (∫ y in (0 : ℝ)..Y, Real.cos ((σ - τ) * (y / R) + (θ R σ - θ R τ))) + lm R R (θ R) (θ R) σ τ

theorem unif (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (hL : E.Freq L) (S : ℝ) : ∃ K, 0 ≤ K ∧ ∀ Y ≥ 1, ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S,
    |(∫ p in cyl (E.rad ∩ Iio Y), ov U R L σ τ p) - if R = L then main R θ σ τ Y else 0| ≤ K * Real.exp (-(Y / 2)) := by
  obtain ⟨Θ, k, c, h⟩ := Overlap.compare hE hU
  obtain ⟨P, k1, s1, c1, t1, v1⟩ := h R hR
  obtain ⟨P', k2, s2, c2, t2, v2⟩ := h L hL
  obtain ⟨K, hK, hb⟩ := Unif.overlap P P' hR hL (fun h => by rw [h]) (S + 1)
  refine ⟨K, hK, fun Y hY σ hσ τ hτ => ?_⟩
  have hb := hb Y hY σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have mJ : MeasurableSet (cyl (E.rad ∩ Iio Y)) := ((rad_meas E).inter measurableSet_Iio).prod measurableSet_Ioo
  have e1 : ∫ p in cyl (E.rad ∩ Iio Y), ov U R L σ τ p = (k R * k L) * ∫ p in cyl (E.rad ∩ Iio Y), ud E R L (Θ R) (Θ L) σ τ p := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun mJ fun p hp => ?_
    have hp' : p ∈ E.rad ×ˢ Icc 0 Real.pi := ⟨hp.1.1, Ioo_subset_Icc_self hp.2⟩
    simp only [ov]
    rw [(v1 σ p hp').1, (v1 σ p hp').2, (v2 τ p hp').1, (v2 τ p hp').2, ud]; ring
  have e2 : ∫ p in cyl (Ioo 0 Y), fd R L σ τ (Θ R σ) (Θ L τ) p = if R = L then ∫ y in (0 : ℝ)..Y, Real.cos ((σ - τ) * (y / R) + (Θ R σ - Θ L τ)) else 0 := by
    have := strip (φ := fun _ => 1) continuous_const (fd_cont R L σ τ (Θ R σ) (Θ L τ)) (by linarith : 0 ≤ Y)
    simp only [one_mul, fd_int hR.1 (hR.2.trans hL.2.symm)] at this
    rw [this]
    split_ifs with hRL
    · simp only [mul_div_assoc', div_mul_eq_mul_div]
    · simp
  have hk : |k R * k L| = 1 := by
    rw [abs_mul, (sq_eq_one_iff_of_side (k R) k1), (sq_eq_one_iff_of_side (k L) k2), one_mul]
  have e3 : (if R = L then main R θ σ τ Y else 0) = (k R * k L) * ((∫ p in cyl (Ioo 0 Y), fd R L σ τ (Θ R σ) (Θ L τ) p) + lm R L (Θ R) (Θ L) σ τ) := by
    rw [e2]
    by_cases hRL : R = L
    · subst hRL
      have h1 : deriv (θ R) σ = deriv (Θ R) σ := by rw [show θ R = fun σ => Θ R σ + c R from funext t1, deriv_add_const]
      simp only [main, lm, ite_true, h1, t1, add_sub_add_right_eq_sub, ← pow_two, k1, one_mul]
    · simp only [lm, hRL, ite_false, add_zero, mul_zero]
  rw [e1, e3, ← mul_sub, abs_mul, hk, one_mul, ← sub_sub]
  exact hb
where
  sq_eq_one_iff_of_side (x : ℝ) (h : x ^ 2 = 1) : |x| = 1 := by
    have := sq_abs x
    rw [h] at this
    nlinarith [abs_nonneg x]

theorem theta_smooth (hU : IsWaveFamily E U θ) (hR : E.Freq R) : ContDiff ℝ ∞ (θ R) := by
  have := (hU.phase_analytic R hR).contDiffOn (n := ∞) uniqueDiffOn_univ
  exact contDiffOn_univ.1 this

/-- The kernel `R sin (θ σ - θ τ) / (σ - τ)`. -/
theorem kernel (hU : IsWaveFamily E U θ) (hR : E.Freq R) : Measurable (fun p : ℝ × ℝ => lm R R (θ R) (θ R) p.1 p.2) ∧
    (∀ p : ℝ × ℝ, lm R R (θ R) (θ R) p.1 p.2 * (p.1 - p.2) = R * Real.sin (θ R p.1 - θ R p.2)) ∧
    ∀ B : ℝ, ∃ M, 0 ≤ M ∧ ∀ p : ℝ × ℝ, |p.1| ≤ B → |p.2| ≤ B → |lm R R (θ R) (θ R) p.1 p.2| ≤ M := by
  have hs := theta_smooth hU hR
  have hd : Continuous (deriv (θ R)) := hs.continuous_deriv (by simp)
  have hc := hs.continuous
  refine ⟨?_, fun p => ?_, fun B => ?_⟩
  · simp only [lm, ite_true]
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) (by fun_prop) (by fun_prop)
  · simp only [lm, ite_true]
    split_ifs with h
    · rw [h]; simp
    · have := sub_ne_zero.2 h
      field_simp
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hd.continuousOn
    refine ⟨R * |M|, by positivity, fun p h1 h2 => ?_⟩
    simp only [lm, ite_true]
    split_ifs with h
    · rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left ((hM _ (abs_le.1 h1)).trans (le_abs_self M)) (Nat.cast_nonneg _)
    · have h3 : 0 < |p.1 - p.2| := abs_pos.2 (sub_ne_zero.2 h)
      rw [abs_div, abs_mul, Nat.abs_cast, div_le_iff₀ h3, mul_assoc]
      gcongr
      refine Real.abs_sin_le_abs.trans ?_
      have := (convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le (fun x _ => hs.differentiable (by simp) x) (fun x hx => (hM x hx).trans (le_abs_self M)) (abs_le.1 h2) (abs_le.1 h1)
      simpa [Real.norm_eq_abs] using this

/-- The local mass is bounded on compact sets of energies. -/
theorem mass (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (S Y : ℝ) : ∃ C, 0 ≤ C ∧ ∀ σ ∈ Icc (-S) S,
    IntegrableOn (fun p => (U R σ).1 p ^ 2 + (U R σ).2 p ^ 2) (cyl (E.rad ∩ Iio Y)) ∧ ∫ p in cyl (E.rad ∩ Iio Y), ((U R σ).1 p ^ 2 + (U R σ).2 p ^ 2) ≤ C := by
  obtain ⟨K, hK, h⟩ := unif hE hU hR hR S
  obtain ⟨-, -, hk⟩ := kernel hU hR
  obtain ⟨M, hM, hk⟩ := hk S
  set Z := max Y 1
  have hZ : 1 ≤ Z := le_max_right _ _
  have hI : ∀ σ Y, IntegrableOn (fun p => (U R σ).1 p ^ 2 + (U R σ).2 p ^ 2) (cyl (E.rad ∩ Iio Y)) := fun σ Y => by
    simpa only [sq] using (Overlap.overlaps hE hU hR hR σ σ).1 Y
  refine ⟨Z + M + K, by positivity, fun σ hσ => ⟨hI σ Y, ?_⟩⟩
  have h1 := h Z hZ σ hσ σ hσ
  have h2 := hk (σ, σ) (abs_le.2 hσ) (abs_le.2 hσ)
  have h3 : K * Real.exp (-(Z / 2)) ≤ K := mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 (by linarith))
  have h4 : ∫ p in cyl (E.rad ∩ Iio Y), ((U R σ).1 p ^ 2 + (U R σ).2 p ^ 2) ≤ ∫ p in cyl (E.rad ∩ Iio Z), ((U R σ).1 p ^ 2 + (U R σ).2 p ^ 2) :=
    setIntegral_mono_set (hI σ Z) (.of_forall fun p => by positivity) (Eventually.of_forall (prod_mono (inter_subset_inter_right _ (Iio_subset_Iio (le_max_left _ _))) le_rfl))
  simp only [ov, main, ite_true, sub_self, zero_mul, add_zero, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, ← sq] at h1
  rw [abs_le] at h1 h2
  simp only at h2
  linarith [h1.2, h2.2]

/-- The form at `y = ∞`. -/
theorem far (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (S : ℝ) : ∃ C, 0 ≤ C ∧ ∀ σ ∈ Icc (-S) S, ∀ p ∈ cyl E.rad, 1 ≤ p.1 →
    |(U R σ).1 p - (freeWave R σ (θ R σ)).1 p| ≤ C * Real.exp (-(p.1 / 2)) ∧ |(U R σ).2 p - (freeWave R σ (θ R σ)).2 p| ≤ C * Real.exp (-(p.1 / 2)) ∧
      |dt (U R σ).1 p| ≤ C ∧ |dt (U R σ).2 p| ≤ C := by
  obtain ⟨Θ, k, c, h⟩ := Overlap.compare hE hU
  obtain ⟨P, k1, s1, c1, t1, v1⟩ := h R hR
  obtain ⟨C, b1, b2, b3, b4⟩ := OvA.four P.good S
  have hC := b1.nonneg
  have dθ : DifferentiableAt ℝ (Θ R) 0 := (P.good.hol.analyticAt 0).differentiableAt
  have hk : |k R| = 1 := unif.sq_eq_one_iff_of_side _ k1
  have hq : 0 ≤ √(2 / Real.pi) := Real.sqrt_nonneg _
  refine ⟨C + √(2 / Real.pi) * (R / 2), by positivity, fun σ hσ p hp hp1 => ?_⟩
  have e0 : Real.exp (-(3 / 4 * p.1)) ≤ Real.exp (-(p.1 / 2)) := Real.exp_le_exp.2 (by linarith)
  have e1 : Real.exp (-(3 / 4 * p.1)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hle : ∀ x, |x| ≤ C * Real.exp (-(3 / 4 * p.1)) → |k R * x| ≤ (C + √(2 / Real.pi) * (R / 2)) * Real.exp (-(p.1 / 2)) := fun x hx => by
    rw [abs_mul, hk, one_mul]
    refine hx.trans (mul_le_mul (by linarith [mul_nonneg hq (by positivity : (0 : ℝ) ≤ R / 2)]) e0 (Real.exp_pos _).le (by positivity))
  have hdt : ∀ f g : ℝ × ℝ → ℝ, (∀ q ∈ E.rad ×ˢ Icc 0 Real.pi, f q = k R * g q) → dt f p = k R * dt g p := fun f g hfg => by
    unfold dt
    rw [← deriv_const_mul_field]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hp.2] with t ht using hfg _ ⟨hp.1, Ioo_subset_Icc_self ht⟩
  have hD : ∀ x y, |x - y| ≤ C * Real.exp (-(3 / 4 * p.1)) → |y| ≤ √(2 / Real.pi) * (R / 2) → |k R * x| ≤ C + √(2 / Real.pi) * (R / 2) := fun x y h1 h2 => by
    rw [abs_mul, hk, one_mul]
    have h3 : C * Real.exp (-(3 / 4 * p.1)) ≤ C := mul_le_of_le_one_right hC e1
    have := abs_sub_abs_le_abs_sub x y
    linarith
  have tr : ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |a * (√(2 / Real.pi) * (b * (R / 2)))| ≤ √(2 / Real.pi) * (R / 2) := fun a b c h1 h2 _ => by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ R / 2)]
    calc _ ≤ 1 * (√(2 / Real.pi) * (1 * (R / 2))) := by gcongr
      _ = _ := by ring
  have f1 := Fun.Fs0 R (Θ R) dθ σ
  have f2 := Fun.Gs0 R (Θ R) dθ σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(v1 σ p (in_box hp)).1, t1, (Overlap.free_shift s1 c1 σ p).1, ← f1, ← mul_sub]
    exact hle _ (b1.d σ hσ p hp1)
  · rw [(v1 σ p (in_box hp)).2, t1, (Overlap.free_shift s1 c1 σ p).2, ← f2, ← mul_sub]
    exact hle _ (b2.d σ hσ p hp1)
  · rw [hdt _ _ fun q hq => (v1 σ q hq).1]
    refine hD _ _ (b3.d σ hσ p hp1) ?_
    simp only [f1]
    rw [(dfree R σ _ p).1]
    exact tr _ _ 0 (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (by simp)
  · rw [hdt _ _ fun q hq => (v1 σ q hq).2]
    refine hD _ _ (b4.d σ hσ p hp1) ?_
    simp only [f2]
    rw [(dfree R σ _ p).2]
    exact tr _ _ 0 (Real.abs_cos_le_one _) (by rw [abs_neg]; exact Real.abs_sin_le_one _) (by simp)

end WaveTransform.Wave
