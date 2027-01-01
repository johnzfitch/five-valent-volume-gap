/-
With the Gamma term of a fixed common spin the phases of two different frequencies still differ near zero.
-/
import TwoReflections.GlueIdentity

namespace TwoReflections.GlueGerms

open Complex PhaseRule Set Filter Topology

/-- The derivative of the phase of the Gamma function. -/
noncomputable def rate (J x : ℝ) : ℝ := (digamma ((J : ℂ) + 1 + x * I)).re

lemma isRe_rate {J : ℝ} (hJ : 0 ≤ J) (x : ℝ) : PhaseAux.IsRe (rate J) x := by
  refine ⟨fun z => digamma ((J : ℂ) + 1 + z * I), ?_, Eventually.of_forall fun p => rfl⟩
  have h1 : AnalyticAt ℂ digamma ((J : ℂ) + 1 + (x : ℂ) * I) := PhaseAux.analyticAt_digamma (PhaseAux.ne_neg_of_re_pos (by simp; linarith))
  exact AnalyticAt.comp (g := digamma) (f := fun z : ℂ => (J : ℂ) + 1 + z * I) h1 (by fun_prop)

lemma hasDerivAt_gammaPhase {J : ℝ} (hJ : 0 ≤ J) (x : ℝ) : HasDerivAt (gammaPhase J) (rate J x) x := by
  have hc := Prediction.continuous_rate hJ
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma analyticAt_gammaPhase {J : ℝ} (hJ : 0 ≤ J) (x : ℝ) : AnalyticAt ℝ (gammaPhase J) x :=
  PhaseAux.analyticAt_primitive (isRe_rate hJ) (hasDerivAt_gammaPhase hJ) x

lemma tendsto_rate (J : ℝ) : Tendsto (fun x => rate J x - Real.log x) atTop (𝓝 0) := by
  have h := PhaseAux.tendsto_re_digamma (J + 1)
  refine h.congr fun x => ?_
  rw [rate]
  push_cast
  rfl

/-- The predictions of two frequencies are different functions of the length. -/
theorem fixed_germs {S m dn : ℕ} {lam : ℤ} {R R' : ℕ} (hR0 : 0 < R) (hR0' : 0 < R') (hne : R ≠ R') {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Ioo 0 ε, R * (phase (triple m dn lam) (R / 2) (y / R) - 2 * gammaPhase (S / 2) (y / R)) ≠
      R' * (phase (triple m dn lam) (R' / 2) (y / R') - 2 * gammaPhase (S / 2) (y / R')) := by
  by_contra hcon
  push Not at hcon
  have hJ : (0 : ℝ) ≤ S / 2 := by positivity
  obtain ⟨g, h1, -, h3, h4⟩ := PhaseAux.exists_odd_extension (triple m dn lam) (R / 2)
  obtain ⟨g', h1', -, h3', h4'⟩ := PhaseAux.exists_odd_extension (triple m dn lam) (R' / 2)
  have hr : (0 : ℝ) < R := by exact_mod_cast hR0
  have hr' : (0 : ℝ) < R' := by exact_mod_cast hR0'
  have han : ∀ (q : ℝ → ℝ) (_ : ∀ p, AnalyticAt ℝ q p) (ρ : ℝ), AnalyticOnNhd ℝ (fun y : ℝ => ρ * (q (y / ρ) - 2 * gammaPhase (S / 2) (y / ρ))) univ :=
    fun q hq ρ y _ => analyticAt_const.mul ((AnalyticAt.comp (g := q) (f := fun y : ℝ => y / ρ) (hq _) (by fun_prop)).sub
      (analyticAt_const.mul (AnalyticAt.comp (g := gammaPhase (S / 2)) (f := fun y : ℝ => y / ρ) (analyticAt_gammaPhase hJ _) (by fun_prop))))
  have heq := (han g h1 R).eq_of_eventuallyEq (han g' h1' R') (z₀ := ε / 2) (by
    filter_upwards [Ioo_mem_nhds (half_pos hε) (half_lt_self hε)] with y hy
    rw [← h3, ← h3', hcon y hy])
  have hdg : ∀ (q : ℝ → ℝ) (ρ d y : ℝ), 0 < ρ → HasDerivAt q d (y / ρ) →
      HasDerivAt (fun y : ℝ => ρ * (q (y / ρ) - 2 * gammaPhase (S / 2) (y / ρ))) (d - 2 * rate (S / 2) (y / ρ)) y := fun q ρ d y hρ hq => by
    have k : HasDerivAt (fun y : ℝ => y / ρ) (1 / ρ) y := (hasDerivAt_id' y).div_const ρ
    have h5 := ((hq.comp y k).sub (((hasDerivAt_gammaPhase hJ (y / ρ)).comp y k).const_mul 2)).const_mul ρ
    have e : d - 2 * rate (S / 2) (y / ρ) = ρ * (d * (1 / ρ) - 2 * (rate (S / 2) (y / ρ) * (1 / ρ))) := by field_simp
    rw [e]
    exact h5
  have hder : ∀ y > 0, phaseDeriv (triple m dn lam) (R / 2) (y / R) - 2 * rate (S / 2) (y / R) =
      phaseDeriv (triple m dn lam) (R' / 2) (y / R') - 2 * rate (S / 2) (y / R') := fun y hy => by
    have h5 := hdg g R _ y hr (h4 (y / R) (by positivity))
    have h6 := hdg g' R' _ y hr' (h4' (y / R') (by positivity))
    exact (heq ▸ h5 : HasDerivAt (fun y : ℝ => (R' : ℝ) * (g' (y / R') - 2 * gammaPhase (S / 2) (y / R'))) _ y).unique h6
  have hl : ∀ ρ : ℕ, 0 < (ρ : ℝ) → Tendsto (fun y : ℝ => phaseDeriv (triple m dn lam) (ρ / 2) (y / ρ) - 2 * rate (S / 2) (y / ρ) + Real.log (y / ρ)) atTop
      (𝓝 (3 * Real.log 2)) := fun ρ hρ => by
    have k : Tendsto (fun y : ℝ => y / ρ) atTop atTop := tendsto_id.atTop_div_const hρ
    have h5 := ((PhaseAux.tendsto_phaseDeriv (triple m dn lam) (ρ / 2)).comp k).sub (((tendsto_rate (S / 2)).comp k).const_mul 2)
    rw [mul_zero, sub_zero] at h5
    refine h5.congr fun y => ?_
    simp only [Function.comp]
    ring
  have hconst : Tendsto (fun _ : ℝ => Real.log R' - Real.log R) atTop (𝓝 0) := by
    refine (((hl R hr).sub (hl R' hr')).congr' ?_).trans_eq (by rw [sub_self])
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [hder y hy, Real.log_div hy.ne' hr.ne', Real.log_div hy.ne' hr'.ne']
    ring
  have hlog := tendsto_nhds_unique hconst tendsto_const_nhds
  exact hne (by exact_mod_cast Real.log_injOn_pos hr hr' (by linarith))

end TwoReflections.GlueGerms
