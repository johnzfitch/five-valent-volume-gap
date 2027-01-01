/-
"One Equation for the Five-Spin Strip" (`phase.tex`), Section 5 and display (4): the phases `φ_r` and the parity of the order of `Q`.
-/
import PhaseRule.PhaseAnalytic
import PhaseRule.PhaseParity

namespace PhaseRule

open Complex Filter Topology

-- The analytic statements hold for all real differences and frequencies, so some hypotheses on the pattern are not used.
set_option linter.unusedVariables false

/-! ### FROZEN statements -/

/-- The parity of the order of `Q` at `r = R / 2` is `δ_r = 1` exactly if `r` is free at one end only. -/
theorem order_parity {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {R : ℕ} (hR0 : 0 < R)
    (hR : R % 2 = dn % 2) : ∃ e : ℤ, meromorphicOrderAt (bigQ (triple m dn lam)) ((R : ℂ) / 2) = e ∧ e % 2 = delta m dn lam R := by
  exact ⟨_, (PhaseAux.order_bigQ (triple m dn lam) ((R : ℂ) / 2)).2, PhaseAux.order_parity_aux hpar hmn hR0 hR⟩

/-- Display (22): the derivative of the phase in digamma functions. -/
theorem phaseDeriv_eq (D : Fin 3 → ℝ) (r : ℝ) {p : ℝ} (hp : 0 < p) :
    phaseDeriv D r p = (2 * digamma (1 + r + p * I) - 1 / 2 * ∑ i, digamma ((1 + D i + r + p * I) / 2) +
      (2 * digamma (1 - r + p * I) - 1 / 2 * ∑ i, digamma ((1 + D i - r + p * I) / 2))).re := by
  rw [PhaseAux.re_logDeriv_bigQ D r hp.ne', PhaseAux.logG, PhaseAux.logG]
  simp only [← add_assoc, ← sub_eq_add_neg]

/-- The phase is real analytic, for the frequencies and differences of a pattern. -/
theorem phase_analytic {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) {R : ℕ} (hR0 : 0 < R) (hR : R % 2 = dn % 2) :
    ∃ g : ℝ → ℝ, (∀ p, AnalyticAt ℝ g p) ∧ (∀ p, g (-p) = -g p) ∧ ∀ p, 0 ≤ p → phase (triple m dn lam) (R / 2) p = g p ∧
      (0 < p → deriv g p = phaseDeriv (triple m dn lam) (R / 2) p) := by
  obtain ⟨g, h1, h2, h3, h4⟩ := PhaseAux.exists_odd_extension (triple m dn lam) (R / 2)
  exact ⟨g, h1, h2, fun p _ => ⟨h3 p, fun hp => (h4 p hp.ne').deriv⟩⟩

/-- `φ_r'(p) = log p + 3 log 2 + o(1)` as `p → ∞`. -/
theorem phaseDeriv_asymptotic {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) {R : ℕ} (hR0 : 0 < R) (hR : R % 2 = dn % 2) :
    Tendsto (fun p => phaseDeriv (triple m dn lam) (R / 2) p - Real.log p) atTop (𝓝 (3 * Real.log 2)) := by
  exact PhaseAux.tendsto_phaseDeriv (triple m dn lam) (R / 2)

/-- The phases of two different frequencies differ near zero, in the form that separates the levels: `2r φ_r(y / 2r)` and `2r' φ_{r'}(y / 2r')` do
not agree on any interval `(0, ε)`. -/
theorem phase_germs {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) {R R' : ℕ} (hR0 : 0 < R) (hR0' : 0 < R') (hR : R % 2 = dn % 2)
    (hR' : R' % 2 = dn % 2) (hne : R ≠ R') {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Set.Ioo 0 ε, R * phase (triple m dn lam) (R / 2) (y / R) ≠ R' * phase (triple m dn lam) (R' / 2) (y / R') := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g, h1, -, h3, h4⟩ := PhaseAux.exists_odd_extension (triple m dn lam) (R / 2)
  obtain ⟨g', h1', -, h3', h4'⟩ := PhaseAux.exists_odd_extension (triple m dn lam) (R' / 2)
  have hr : (0 : ℝ) < R := by exact_mod_cast hR0
  have hr' : (0 : ℝ) < R' := by exact_mod_cast hR0'
  have ha : AnalyticOnNhd ℝ (fun y : ℝ => (R : ℝ) * g (y / R)) Set.univ := fun y _ =>
    analyticAt_const.mul (AnalyticAt.comp (g := g) (f := fun y : ℝ => y / R) (h1 _) (by fun_prop))
  have ha' : AnalyticOnNhd ℝ (fun y : ℝ => (R' : ℝ) * g' (y / R')) Set.univ := fun y _ =>
    analyticAt_const.mul (AnalyticAt.comp (g := g') (f := fun y : ℝ => y / R') (h1' _) (by fun_prop))
  have heq := ha.eq_of_eventuallyEq ha' (z₀ := ε / 2) (by
    filter_upwards [Ioo_mem_nhds (half_pos hε) (half_lt_self hε)] with y hy
    rw [← h3, ← h3', hcon y hy])
  have hder : ∀ y > 0, phaseDeriv (triple m dn lam) (R / 2) (y / R) = phaseDeriv (triple m dn lam) (R' / 2) (y / R') := fun y hy => by
    have h5 := ((h4 (y / R) (by positivity)).comp y ((hasDerivAt_id' y).div_const (R : ℝ))).const_mul (R : ℝ)
    have h6 := ((h4' (y / R') (by positivity)).comp y ((hasDerivAt_id' y).div_const (R' : ℝ))).const_mul (R' : ℝ)
    have h7 : HasDerivAt (fun y : ℝ => (R' : ℝ) * g' (y / R')) _ y := heq ▸ h5
    have h8 := h7.unique h6
    field_simp at h8
    exact h8
  have hlim := ((PhaseAux.tendsto_phaseDeriv (triple m dn lam) (R / 2)).comp (tendsto_id.atTop_div_const hr)).sub
    ((PhaseAux.tendsto_phaseDeriv (triple m dn lam) (R' / 2)).comp (tendsto_id.atTop_div_const hr'))
  have hconst : Tendsto (fun _ : ℝ => Real.log R - Real.log R') atTop (𝓝 0) := by
    refine (hlim.congr' ?_).trans_eq (by rw [sub_self])
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp, id]
    rw [hder y hy, Real.log_div hy.ne' hr.ne', Real.log_div hy.ne' hr'.ne']
    ring
  have hlog := tendsto_nhds_unique hconst tendsto_const_nhds
  exact hne (by exact_mod_cast Real.log_injOn_pos hr hr' (by linarith))

end PhaseRule
