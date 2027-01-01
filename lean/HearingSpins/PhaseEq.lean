/-
Two phases that agree on an interval, as functions of `y = 2rp`, have the same frequency and the same Taylor coefficients ("Hearing the Four Outer
Spins", `inverse.tex`, Section 6).
-/
import SixCoefficients.Corrections
import SixCoefficients.Expansion

namespace HearingSpins

open PhaseRule Set Filter Topology

/-- The asymptotics of the phase at infinity contain the frequency. -/
theorem frequency_eq {D D' : Fin 3 → ℝ} {R R' : ℕ} (hR0 : 0 < R) (hR0' : 0 < R') {ε : ℝ} (hε : 0 < ε)
    (h : ∀ y ∈ Ioo 0 ε, R * phase D (R / 2) (y / R) = R' * phase D' (R' / 2) (y / R')) :
    R = R' ∧ ∀ y ∈ Ioo 0 ε, phase D (R / 2) (y / R) = phase D' (R / 2) (y / R) := by
  obtain ⟨g, h1, -, h3, h4⟩ := PhaseAux.exists_odd_extension D (R / 2)
  obtain ⟨g', h1', -, h3', h4'⟩ := PhaseAux.exists_odd_extension D' (R' / 2)
  have hr : (0 : ℝ) < R := by exact_mod_cast hR0
  have hr' : (0 : ℝ) < R' := by exact_mod_cast hR0'
  have ha : AnalyticOnNhd ℝ (fun y : ℝ => (R : ℝ) * g (y / R)) univ := fun y _ =>
    analyticAt_const.mul (AnalyticAt.comp (g := g) (f := fun y : ℝ => y / R) (h1 _) (by fun_prop))
  have ha' : AnalyticOnNhd ℝ (fun y : ℝ => (R' : ℝ) * g' (y / R')) univ := fun y _ =>
    analyticAt_const.mul (AnalyticAt.comp (g := g') (f := fun y : ℝ => y / R') (h1' _) (by fun_prop))
  have heq := ha.eq_of_eventuallyEq ha' (z₀ := ε / 2) (by
    filter_upwards [Ioo_mem_nhds (half_pos hε) (half_lt_self hε)] with y hy
    rw [← h3, ← h3', h y hy])
  have hder : ∀ y > 0, phaseDeriv D (R / 2) (y / R) = phaseDeriv D' (R' / 2) (y / R') := fun y hy => by
    have h5 := ((h4 (y / R) (by positivity)).comp y ((hasDerivAt_id' y).div_const (R : ℝ))).const_mul (R : ℝ)
    have h6 := ((h4' (y / R') (by positivity)).comp y ((hasDerivAt_id' y).div_const (R' : ℝ))).const_mul (R' : ℝ)
    have h7 : HasDerivAt (fun y : ℝ => (R' : ℝ) * g' (y / R')) _ y := heq ▸ h5
    have h8 := h7.unique h6
    field_simp at h8
    exact h8
  have hlim := ((PhaseAux.tendsto_phaseDeriv D (R / 2)).comp (tendsto_id.atTop_div_const hr)).sub
    ((PhaseAux.tendsto_phaseDeriv D' (R' / 2)).comp (tendsto_id.atTop_div_const hr'))
  have hconst : Tendsto (fun _ : ℝ => Real.log R - Real.log R') atTop (𝓝 0) := by
    refine (hlim.congr' ?_).trans_eq (by rw [sub_self])
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp, id]
    rw [hder y hy, Real.log_div hy.ne' hr.ne', Real.log_div hy.ne' hr'.ne']
    ring
  have hlog := tendsto_nhds_unique hconst tendsto_const_nhds
  have hRR : R = R' := by exact_mod_cast Real.log_injOn_pos hr hr' (by linarith)
  subst hRR
  exact ⟨rfl, fun y hy => mul_left_cancel₀ hr.ne' (h y hy)⟩

/-- Equal phases have equal Taylor coefficients. -/
theorem coeffs_eq {m dn m' dn' : ℕ} {lam lam' : ℤ} {R : ℕ} (hpar : (lam - dn) % 2 = 0) (hpar' : (lam' - dn') % 2 = 0) (hR0 : 0 < R)
    (hR : R % 2 = dn % 2) (hR' : R % 2 = dn' % 2) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ y ∈ Ioo 0 ε, phase (triple m dn lam) (R / 2) (y / R) = phase (triple m' dn' lam') (R / 2) (y / R)) :
    ∀ j < 6, SixCoefficients.coeffD m dn lam R j = SixCoefficients.coeffD m' dn' lam' R j := by
  refine SixCoefficients.coeffs_unique (SixCoefficients.phase_expansion hpar hR0 hR 6) ?_
  refine (SixCoefficients.phase_expansion (m := m') hpar' hR0 hR' 6).congr' ?_ .rfl
  filter_upwards [Ioo_mem_nhdsGT hε] with y hy
  rw [h y hy]

end HearingSpins
