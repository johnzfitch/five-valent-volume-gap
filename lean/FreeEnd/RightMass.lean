/-
The mass at the right end, uniform in `c`: the part `U ≥ 6`, `U = c² cosh s`, is controlled by `ℒ F` and by the band `5 ≤ U ≤ 6`.
The function `f = χ(U) F` is moved to `c = 1`, where `core_bound` holds; the potential `V₀` is small on `U ≥ 5` and is absorbed.
-/
import FreeEnd.RightMassCompact
import FreeEnd.RightMassNorm

namespace FreeEnd.RightMass

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology
open scoped ContDiff

theorem deriv_chi_zero {U : ℝ} (h : U ∉ Icc (5 : ℝ) 6) : deriv chi U = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · have h1 : chi =ᶠ[𝓝 U] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with x hx
      exact chi_zero (le_of_lt hx)
    rw [h1.deriv_eq, deriv_const]
  · have h1 : chi =ᶠ[𝓝 U] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h] with x hx
      exact chi_one (le_of_lt hx)
    rw [h1.deriv_eq, deriv_const]

theorem exists_deriv_chi : ∃ D : ℝ, 0 ≤ D ∧ ∀ U, |deriv chi U| ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (5 : ℝ)) (b := 6)).exists_bound_of_continuousOn (contDiff_chi.continuous_deriv (by simp)).continuousOn
  refine ⟨max D 0, le_max_right _ _, fun U => ?_⟩
  by_cases h : U ∈ Icc (5 : ℝ) 6
  · exact (hD U h).trans (le_max_left _ _)
  · rw [deriv_chi_zero h, abs_zero]; exact le_max_right _ _

/-- The product rule for the cutoff. -/
theorem lop_cutU (lam c : ℝ) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hf : ContDiff ℝ 2 (cutU c F)) (p : ℝ × ℝ) :
    lop lam c (cutU c F) p = chi (c ^ 2 * Real.cosh p.1) * lop lam c F p +
      2 * (deriv chi (c ^ 2 * Real.cosh p.1) * (c ^ 2 * Real.sinh p.1)) * deriv (fun x => F (p.1, x)) p.2 := by
  have h1 : ∀ s, fderiv ℝ (cutU c F) (s, p.2) (0, 1) = chi (c ^ 2 * Real.cosh s) * fderiv ℝ F (s, p.2) (0, 1) := fun s =>
    (hasDerivAt_snd hf s p.2).unique ((hasDerivAt_snd hF s p.2).const_mul (chi (c ^ 2 * Real.cosh s)))
  have h2 : HasDerivAt (fun s => chi (c ^ 2 * Real.cosh s)) (deriv chi (c ^ 2 * Real.cosh p.1) * (c ^ 2 * Real.sinh p.1)) p.1 :=
    ((contDiff_chi.differentiable (by simp) _).hasDerivAt).comp p.1 ((Real.hasDerivAt_cosh p.1).const_mul (c ^ 2))
  have h3 := h2.mul (hasDerivAt_fst hF p.1 p.2)
  have h4 := hasDerivAt_fst hf p.1 p.2
  simp_rw [h1] at h4
  have h5 := h4.unique h3
  rw [lop, lop, show mixed (cutU c F) p = _ from h5, (hasDerivAt_snd hF p.1 p.2).deriv, cutU]
  ring

/-- The image of `χ(U) F` in terms of `ℒ F`, of a small multiple of `χ(U) F` and of `F_t` on the band. -/
theorem image_bound {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsCore closed F) (m n lam : ℝ) {c D : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hD0 : 0 ≤ D) (hD : ∀ U, |deriv chi U| ≤ D) :
    ∫ p in strip, lop lam c (cutU c F) p ^ 2 ≤ 3 * (∫ p in strip, stripL m n lam c F p ^ 2) +
      3 * (cV m n * c ^ 2) ^ 2 * (∫ p in strip, cutU c F p ^ 2) +
        432 * D ^ 2 * ∫ p in strip ∩ {p | c ^ 2 * Real.cosh p.1 ∈ Icc 5 6}, (F p ^ 2 + deriv (fun x => F (p.1, x)) p.2 ^ 2) := by
  have hf := core_cutU hF c
  have hF2 := core_two hF
  set B : Set (ℝ × ℝ) := {p | c ^ 2 * Real.cosh p.1 ∈ Icc 5 6} with hB
  have hBm : MeasurableSet B := (isClosed_Icc.preimage (by fun_prop : Continuous fun p : ℝ × ℝ => c ^ 2 * Real.cosh p.1)).measurableSet
  set G : ℝ × ℝ → ℝ := fun p => F p ^ 2 + deriv (fun x => F (p.1, x)) p.2 ^ 2 with hG
  have hGi : IntegrableOn G strip := by
    obtain ⟨S, hS, h⟩ := core_supp hF
    have e : (fun p : ℝ × ℝ => deriv (fun x => F (p.1, x)) p.2) = fun p => fderiv ℝ F p (0, 1) :=
      funext fun p => (hasDerivAt_snd hF2 p.1 p.2).deriv
    have h1 : MemLp (fun p : ℝ × ℝ => deriv (fun x => F (p.1, x)) p.2) 2 (volume.restrict strip) := by
      refine memLp_of_cont (S := S) (by rw [e]; exact (contDiff_dt hF2).continuous) fun p hp hp1 => ?_
      have h4 : (fun t => F (p.1, t)) =ᶠ[𝓝 p.2] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hp.2.1 hp.2.2] with t ht
        exact h (p.1, t) ⟨hp.1, ht⟩ hp1
      rw [h4.deriv_eq, deriv_const]
    exact (core_memLp hF).integrable_sq.add h1.integrable_sq
  have i1 : IntegrableOn (fun p => 3 * stripL m n lam c F p ^ 2) strip := (stripL_memLp hF m n lam c).integrable_sq.const_mul 3
  have i2 : IntegrableOn (fun p => 3 * (cV m n * c ^ 2) ^ 2 * cutU c F p ^ 2) strip := (core_memLp hf).integrable_sq.const_mul _
  have i3 : IntegrableOn (fun p => 432 * D ^ 2 * B.indicator G p) strip := (hGi.indicator hBm).const_mul _
  have i12 : IntegrableOn (fun p => 3 * stripL m n lam c F p ^ 2 + 3 * (cV m n * c ^ 2) ^ 2 * cutU c F p ^ 2) strip := i1.add i2
  rw [← setIntegral_indicator hBm, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3]
  refine setIntegral_mono_on (lop_memLp hf lam c).integrable_sq (i12.add i3) measurableSet_strip fun p hp => ?_
  change _ ≤ 3 * stripL m n lam c F p ^ 2 + 3 * (cV m n * c ^ 2) ^ 2 * cutU c F p ^ 2 + 432 * D ^ 2 * B.indicator G p
  have hp0 : 0 < p.1 := hp.1
  set U := c ^ 2 * Real.cosh p.1 with hU
  set x := chi U * stripL m n lam c F p with hx
  set y := potential m n 0 0 p * cutU c F p with hy
  set z := 2 * (deriv chi U * (c ^ 2 * Real.sinh p.1)) * deriv (fun x => F (p.1, x)) p.2 with hz
  have h1 : lop lam c (cutU c F) p = x - y + z := by
    rw [lop_cutU lam c hF2 (core_two hf), hx, hy, cutU, stripL_eq_lop]; ring
  have hx2 : x ^ 2 ≤ stripL m n lam c F p ^ 2 := by
    rw [hx, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (chi_nonneg _) (chi_le_one _))
  have hy2 : y ^ 2 ≤ (cV m n * c ^ 2) ^ 2 * cutU c F p ^ 2 := by
    rcases le_or_gt U 5 with h | h
    · have : cutU c F p = 0 := by rw [cutU, chi_zero h, zero_mul]
      rw [hy, this]; simp
    · have h2 : 2 ≤ Real.cosh p.1 := by nlinarith [pow_le_one₀ (n := 2) hc.le hc1.le, Real.cosh_pos p.1]
      have h3 : |potential m n 0 0 p| ≤ cV m n * c ^ 2 := by
        refine (abs_V0 m n hp0.le h2).trans ?_
        rw [div_le_iff₀ (Real.cosh_pos _), mul_assoc]
        exact le_mul_of_one_le_right (cV_nonneg _ _) (by linarith)
      rw [hy, mul_pow, ← sq_abs (potential m n 0 0 p)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h3 2) (sq_nonneg _)
  have hz2 : z ^ 2 ≤ 144 * D ^ 2 * B.indicator G p := by
    by_cases h : p ∈ B
    · rw [indicator_of_mem h]
      have h2 : 0 ≤ c ^ 2 * Real.sinh p.1 := mul_nonneg (sq_nonneg _) (Real.sinh_nonneg_iff.2 hp0.le)
      have h3 : c ^ 2 * Real.sinh p.1 ≤ 6 := (mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh _).le (sq_nonneg _)).trans h.2
      have h4 : (deriv chi U * (c ^ 2 * Real.sinh p.1)) ^ 2 ≤ (D * 6) ^ 2 := by
        rw [← sq_abs, abs_mul, abs_of_nonneg h2]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hD U) h3 h2 hD0) 2
      calc z ^ 2 = 4 * (deriv chi U * (c ^ 2 * Real.sinh p.1)) ^ 2 * deriv (fun x => F (p.1, x)) p.2 ^ 2 := by rw [hz]; ring
        _ ≤ 4 * (D * 6) ^ 2 * G p := by
            refine mul_le_mul (by linarith) ?_ (sq_nonneg _) (by positivity)
            simp only [hG]; linarith [sq_nonneg (F p)]
        _ = _ := by ring
    · rw [indicator_of_notMem h, hz, deriv_chi_zero (show U ∉ Icc (5 : ℝ) 6 from h)]; simp
  rw [h1]
  nlinarith [sq_nonneg (x + y), sq_nonneg (x - z), sq_nonneg (y + z)]

/-- The mass at the right end, uniform in `c`: the part `U ≥ 6` is controlled by `ℒ F` and by the band `5 ≤ U ≤ 6`, `U = c² cosh s`. -/
theorem right_mass {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) : ∃ c₀ > (0 : ℝ), ∃ C : ℝ, ∀ c ∈ Ioo 0 c₀, ∀ F, IsCore (Even dn) F →
    ∫ p in strip ∩ {p | 6 ≤ c ^ 2 * Real.cosh p.1}, F p ^ 2 ≤
      C * ((∫ p in strip, stripL m (dn / 2) lam c F p ^ 2) +
        ∫ p in strip ∩ {p | c ^ 2 * Real.cosh p.1 ∈ Icc 5 6}, (F p ^ 2 + deriv (fun x => F (p.1, x)) p.2 ^ 2)) := by
  obtain ⟨K, hK, hcore⟩ := core_bound hpar
  obtain ⟨D, hD0, hD⟩ := exists_deriv_chi
  set M := cV m (dn / 2) with hM
  have hKM : 0 ≤ K * M ^ 2 := by positivity
  refine ⟨1 / (1 + 6 * (K * M ^ 2)), by positivity, 2 * K * (3 + 432 * D ^ 2), fun c hc F hF => ?_⟩
  obtain ⟨hc0, hc2⟩ := hc
  rw [lt_div_iff₀ (by positivity)] at hc2
  have hc1 : c < 1 := by nlinarith [mul_nonneg hc0.le hKM]
  have hf := core_cutU hF c
  set a := ∫ p in strip, cutU c F p ^ 2 with ha
  set P := ∫ p in strip, stripL m (dn / 2) lam c F p ^ 2 with hP
  set Q := ∫ p in strip ∩ {p | c ^ 2 * Real.cosh p.1 ∈ Icc 5 6}, (F p ^ 2 + deriv (fun x => F (p.1, x)) p.2 ^ 2) with hQ
  have ha0 : 0 ≤ a := integral_nonneg fun p => sq_nonneg _
  have hP0 : 0 ≤ P := integral_nonneg fun p => sq_nonneg _
  have hQ0 : 0 ≤ Q := integral_nonneg fun p => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1 : a ≤ K * (3 * P + 3 * (M * c ^ 2) ^ 2 * a + 432 * D ^ 2 * Q) := by
    refine (mass_move hc0 hc1 hF).trans ((hcore _ (core_move hc0 hc1 hF) fun p _ hp => ?_).trans (mul_le_mul_of_nonneg_left
      ((image_move hc0 hc1 hF lam).trans (image_bound hF m (dn / 2) lam hc0 hc1 hD0 hD)) hK))
    rw [cutU, T, U_th hc0 hc1, chi_zero hp, zero_mul]
  have h2 : 6 * (K * (M * c ^ 2) ^ 2) ≤ 1 := by
    have h3 : c ^ 4 ≤ c := by
      have := pow_le_pow_of_le_one hc0.le hc1.le (show 1 ≤ 4 by norm_num)
      rwa [pow_one] at this
    calc 6 * (K * (M * c ^ 2) ^ 2) = 6 * (K * M ^ 2) * c ^ 4 := by ring
      _ ≤ 6 * (K * M ^ 2) * c := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 1 := by nlinarith
  have h4 : ∫ p in strip ∩ {p | 6 ≤ c ^ 2 * Real.cosh p.1}, F p ^ 2 ≤ a := by
    have hm : MeasurableSet {p : ℝ × ℝ | 6 ≤ c ^ 2 * Real.cosh p.1} := (isClosed_le continuous_const (by fun_prop)).measurableSet
    rw [setIntegral_congr_fun (g := fun p => cutU c F p ^ 2) (measurableSet_strip.inter hm) fun p hp => by
      simp only [cutU]; rw [chi_one hp.2, one_mul]]
    exact setIntegral_mono_set (core_memLp hf).integrable_sq (.of_forall fun p => sq_nonneg _) inter_subset_left.eventuallyLE
  have h5 := mul_le_mul_of_nonneg_right h2 ha0
  have h6 : a ≤ 2 * K * (3 * P + 432 * D ^ 2 * Q) := by nlinarith
  refine (h4.trans h6).trans ?_
  have h7 : 0 ≤ K * (3 * Q + 432 * D ^ 2 * P) := by positivity
  nlinarith

end FreeEnd.RightMass
