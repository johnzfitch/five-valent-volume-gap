/-
"Two Reflections at Fixed Common Spin", the equation of one record: the phase `arg Γ(J + 1 + ip)` is continuous and Lipschitz on `[0, 1]`, so that
the equation has exactly one root for large `M`.
-/
import PhaseRule.RuleRoot

namespace TwoReflections.Prediction

open Filter Topology Set PhaseRule

/-- The integrand of the phase of `Γ(J + 1 + ip)` is continuous. -/
lemma continuous_rate {J : ℝ} (hJ : 0 ≤ J) : Continuous fun x : ℝ => (logDeriv Complex.Gamma (J + 1 + x * Complex.I)).re := by
  refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun x => ?_)
  have h1 : AnalyticAt ℂ Complex.digamma ((J : ℂ) + 1 + x * Complex.I) :=
    PhaseAux.analyticAt_digamma (PhaseAux.ne_neg_of_re_pos (by simp; linarith))
  exact ContinuousAt.comp (f := fun x : ℝ => (J : ℂ) + 1 + x * Complex.I) (g := Complex.digamma) h1.continuousAt (by fun_prop)

/-- The primitive of a continuous function is zero at zero, continuous, and has a Lipschitz bound on `[0, 1]`. -/
lemma primitive_facts {f : ℝ → ℝ} (hf : Continuous f) : (∫ x in (0 : ℝ)..0, f x) = 0 ∧ (Continuous fun p => ∫ x in (0 : ℝ)..p, f x) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1, |(∫ x in (0 : ℝ)..p', f x) - ∫ x in (0 : ℝ)..p, f x| ≤ M * |p' - p| := by
  have hd : ∀ x, HasDerivAt (fun p => ∫ x in (0 : ℝ)..p, f x) (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  refine ⟨by simp, continuous_iff_continuousAt.2 fun x => (hd x).continuousAt, ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun p hp p' hp' => ?_⟩
  exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => (hM x hx).trans (le_max_left _ _)) hp hp'

/-- For large `M` the equation of a record has exactly one root. -/
theorem unique_root (D : Fin 3 → ℝ) (r : ℝ) {J T : ℝ} (hJ : 0 ≤ J) (hT : 0 < T) : ∀ᶠ M : ℝ in atTop, ∃! p, p ∈ Ioo (0 : ℝ) 1 ∧
    p * Real.log M - 2 * (∫ x in (0 : ℝ)..p, (logDeriv Complex.Gamma (J + 1 + x * Complex.I)).re) + phase D r p = T := by
  obtain ⟨h0, hc, K, -, hK⟩ := Rule.phase_facts D r
  obtain ⟨h0', hc', K', -, hK'⟩ := primitive_facts (continuous_rate hJ)
  set g : ℝ → ℝ := fun p => ∫ x in (0 : ℝ)..p, (logDeriv Complex.Gamma (J + 1 + x * Complex.I)).re with hg
  have hL : ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1,
      |(phase D r p' - 2 * g p') - (phase D r p - 2 * g p)| ≤ (K + 2 * K') * |p' - p| := fun p hp p' hp' => by
    have h1 := abs_le.1 (hK p hp p' hp')
    have h2 := abs_le.1 (hK' p hp p' hp')
    exact abs_le.2 ⟨by simp only [hg]; nlinarith [h1.1, h2.2], by simp only [hg]; nlinarith [h1.2, h2.1]⟩
  have hz : phase D r 0 - 2 * g 0 = 0 := by simp only [hg]; rw [h0, h0']; ring
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (K + 2 * K' + T)] with M hM
  obtain ⟨p, hp, h1⟩ := Rule.root_exists (φ := fun p => phase D r p - 2 * g p) (hc.sub (hc'.const_mul 2)) hz hL hT hM
  refine ⟨p, ⟨hp, by linarith⟩, fun p' ⟨hp', h2⟩ => ?_⟩
  exact Rule.root_unique (φ := fun p => phase D r p - 2 * g p) (T := T) hL (by linarith) hp' hp (by linarith) h1

end TwoReflections.Prediction
