/-
Existence of the decaying solution: a limit of solutions with the data `1, 0` at the points `n → ∞` of the real axis. The a priori estimate
bounds their data at a fixed point, and a subsequence converges.
-/
import PhaseRule.InfinityUnique

namespace PhaseRule.InfinityAux

open Complex Set Filter Topology

theorem rect_half {k x₀ M n : ℝ} {z : ℂ} (hz : z ∈ Rect (start k x₀ M) n) : z ∈ Half x₀ ∧ x₀ + 2 ≤ z.re := by
  have h1 := (start_spec k x₀ M).1.trans hz.1
  exact ⟨show x₀ < z.re by linarith, h1⟩

/-- The estimate for a solution with the data `1, 0` at the point `n`. -/
theorem approx_bound {k x₀ M n : ℝ} {q U : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Half x₀)) (hb : ∀ w ∈ Half x₀, ‖q w‖ ≤ M)
    (hU : Sol k x₀ q U) (hn : start k x₀ M ≤ n) (h0 : red k U n = 1) (h1 : redD k U n = 0) {w : ℂ} (hw : w ∈ Rect (start k x₀ M) n) :
    ‖red k U w - 1‖ ≤ 1360 * big k M * Real.exp (-w.re) ∧ ‖redD k U w‖ ≤ 1360 * big k M * Real.exp (-w.re) := by
  obtain ⟨-, -, h2, h3⟩ := start_spec k x₀ M
  have hO := isOpen_half x₀
  have hqd : ∀ z ∈ Rect (start k x₀ M) n, HasDerivAt (fun z => q z - (k + 1) ^ 2 / 4) (deriv q z) z := fun z hz =>
    (hq.differentiableAt (hO.mem_nhds (rect_half hz).1)).hasDerivAt.sub_const _
  have hqb : ∀ z ∈ Rect (start k x₀ M) n, ‖q z - (k + 1) ^ 2 / 4‖ ≤ big k M := fun z hz => norm_shift (hb z (rect_half hz).1)
  have hqb₁ : ∀ z ∈ Rect (start k x₀ M) n, ‖deriv q z‖ ≤ big k M := fun z hz =>
    (norm_deriv_rest hq hb (rect_half hz).2).trans ((le_abs_self M).trans (by unfold big; linarith [show 0 ≤ (k + 1) ^ 2 / 4 by positivity]))
  have key := apriori (ε := 0) h2 h3 hn (big_nonneg k M) (big_nonneg k M) (d := fun z => red k U z - 1) (D := redD k U)
    (fun z hz => (hU.hasDerivAt_red (rect_half hz).1).sub_const 1)
    (fun z hz => by convert! hU.hasDerivAt_redD (rect_half hz).1 using 1; ring) hqd hqd hqb hqb₁ hqb hqb₁ (by simp [h0]) (by simp [h1]) hw
  simpa using key

/-- The decaying solution with its bounds. -/
theorem construct (k : ℝ) {x₀ M : ℝ} {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Half x₀)) (hb : ∀ w ∈ Half x₀, ‖q w‖ ≤ M) :
    ∃ U, Sol k x₀ q U ∧ ∀ w : ℂ, start k x₀ M ≤ w.re → |w.im| ≤ Real.pi →
      ‖red k U w - 1‖ ≤ 1360 * big k M * Real.exp (-w.re) ∧ ‖redD k U w‖ ≤ 1360 * big k M * Real.exp (-w.re) := by
  set X := start k x₀ M with hX
  have hXs := start_spec k x₀ M
  have hXn : ∀ n : ℕ, X ≤ X + n := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hXm : (X : ℂ) ∈ Half x₀ := real_mem_half (by linarith [hXs.1])
  have hR : ∀ n : ℕ, (X : ℂ) ∈ Rect X (X + n) := fun n => ⟨by simp, by simp, by simp [Real.pi_pos.le]⟩
  have hex : ∀ n : ℕ, ∃ U, Sol k x₀ q U ∧ red k U ((X + n : ℝ) : ℂ) = 1 ∧ redD k U ((X + n : ℝ) : ℂ) = 0 := fun n =>
    exists_sol hq (real_mem_half (by linarith [hXs.1, hXn n])) 1 0
  choose V hV hV0 hV1 using hex
  have hVb : ∀ n : ℕ, ∀ w ∈ Rect X (X + n), _ := fun n w hw => approx_bound hq hb (hV n) (hXn n) (hV0 n) (hV1 n) hw
  obtain ⟨f, hf, hf0, hf1⟩ := exists_sol (k := k) hq hXm 1 0
  obtain ⟨g, hg, hg0, hg1⟩ := exists_sol (k := k) hq hXm 0 1
  -- the solutions as combinations of a fixed pair
  let P : ℕ → ℂ × ℂ := fun n => (red k (V n) X, redD k (V n) X)
  have hcomb : ∀ n, EqOn (V n) (fun w => (P n).1 * f w + (P n).2 * g w) (Half x₀) := fun n =>
    (hV n).eqOn hq (hf.comb hg _ _).1 hXm (by rw [red_comb, hf0, hg0]; simp [P]) (by rw [hf.redD_comb hg _ _ hXm, hf1, hg1]; simp [P])
  have hbd : ∀ n, P n ∈ Metric.closedBall ((1 : ℂ), (0 : ℂ)) (1360 * big k M * Real.exp (-X)) := by
    intro n
    have h1 := hVb n X (hR n)
    simp only [ofReal_re] at h1
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def]
    exact max_le h1.1 (by simpa [P] using h1.2)
  obtain ⟨p, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbd
  have l1 : Tendsto (fun n => (P (φ n)).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have l2 : Tendsto (fun n => (P (φ n)).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  refine ⟨_, (hf.comb hg p.1 p.2).1, fun w hw1 hw2 => ?_⟩
  have hw : w ∈ Half x₀ := show x₀ < w.re by linarith [hXs.1]
  have hev : ∀ᶠ n in atTop, w ∈ Rect X (X + φ n) := by
    obtain ⟨m, hm⟩ := exists_nat_ge (w.re - X)
    filter_upwards [eventually_ge_atTop m] with n hn
    have h1 : (m : ℝ) ≤ φ n := by exact_mod_cast hn.trans (hφ.id_le n)
    exact ⟨hw1, by linarith, hw2⟩
  rw [red_comb, hf.redD_comb hg _ _ hw]
  constructor
  · refine le_of_tendsto (((l1.mul_const _).add (l2.mul_const _)).sub_const 1).norm (hev.mono fun n hn => ?_)
    have h1 := (hVb _ w hn).1
    rwa [red_congr (hcomb _) hw, red_comb] at h1
  · refine le_of_tendsto ((l1.mul_const _).add (l2.mul_const _)).norm (hev.mono fun n hn => ?_)
    have h1 := (hVb _ w hn).2
    rwa [redD_congr (hcomb _) hw, hf.redD_comb hg _ _ hw] at h1

theorem tendsto_exp_neg : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero

/-- The normalisation on the real axis follows from the bound. -/
theorem tendsto_of_bound {k X C : ℝ} {U : ℂ → ℂ}
    (h : ∀ w : ℂ, X ≤ w.re → |w.im| ≤ Real.pi → ‖red k U w - 1‖ ≤ C * Real.exp (-w.re)) : Tendsto (fun x : ℝ => red k U x) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ (by simpa using tendsto_exp_neg.const_mul C)
  filter_upwards [eventually_ge_atTop X] with x hx
  simpa using h x (by simpa using hx) (by simp [Real.pi_pos.le])

/-- Every solution with the normalisation has the bounds. -/
theorem recessive_est {k x₀ M : ℝ} {q U : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Half x₀)) (hb : ∀ w ∈ Half x₀, ‖q w‖ ≤ M)
    (hU : Sol k x₀ q U) (hl : Tendsto (fun x : ℝ => red k U x) atTop (𝓝 1)) {w : ℂ} (hw : start k x₀ M ≤ w.re) (hw' : |w.im| ≤ Real.pi) :
    ‖red k U w - 1‖ ≤ 1360 * big k M * Real.exp (-w.re) ∧ ‖redD k U w‖ ≤ 1360 * big k M * Real.exp (-w.re) := by
  obtain ⟨V, hV, hVb⟩ := construct k hq hb
  have hE := recessive_unique hq hV hU (tendsto_of_bound fun w h1 h2 => (hVb w h1 h2).1) hl
  have hwh : w ∈ Half x₀ := show x₀ < w.re by linarith [(start_spec k x₀ M).1]
  rw [redD_congr hE hwh, red_congr hE hwh]
  exact hVb w hw hw'

end PhaseRule.InfinityAux
