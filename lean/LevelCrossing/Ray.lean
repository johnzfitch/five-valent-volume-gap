/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 4, "The infinite tail": on the positive ray `|U|` grows exponentially, and `V / U` has a limit
with an explicit error. The parameter `ρ` may be complex.
-/
import LevelCrossing.Pair

namespace LevelCrossing.Loc

open PhaseRule PhaseRule.LinearTest Complex Filter Topology

/-- The condition that `|U|²` grows at least like `e^(2kx)` from `x` on. -/
def Up (k : ℝ) (U : ℂ → ℂ) (x : ℝ) : Prop := U x ≠ 0 ∧ k * ‖U x‖ ^ 2 ≤ (starRingEnd ℂ (U x) * deriv U x).re

/-- The parameters for which the coefficient has a real part of at least `k²`. -/
def Good (k : ℝ) (E ρ : ℂ) : Prop := k ^ 2 ≤ E.re ∧ 0 ≤ ρ.re ∧ 0 ≤ (ρ ^ 2).re

theorem cf_re {k : ℝ} {E ρ : ℂ} (h : Good k E ρ) {x : ℝ} (hx : 0 < x) : k ^ 2 ≤ (cf E ρ x).re := by
  have h1 : 1 < Real.cosh x := Real.one_lt_cosh.2 hx.ne'
  have e : cf E ρ x = (((3 * Real.cosh x : ℝ) : ℂ) * ρ + ((Real.cosh x ^ 2 / 2 : ℝ) : ℂ) * ρ ^ 2 + ((3 / (Real.cosh x - 1) : ℝ) : ℂ)) * ((1 / 8 : ℝ) : ℂ) + E := by
    rw [cf]; push_cast; ring
  rw [e, add_re, re_mul_ofReal, add_re, add_re, re_ofReal_mul, re_ofReal_mul, ofReal_re]
  have h2 : 0 < 3 / (Real.cosh x - 1) := div_pos (by norm_num) (by linarith)
  have h3 : 0 ≤ 3 * Real.cosh x * ρ.re := mul_nonneg (by linarith) h.2.1
  have h4 : 0 ≤ Real.cosh x ^ 2 / 2 * (ρ ^ 2).re := mul_nonneg (by positivity) h.2.2
  linarith [h.1]

variable {k : ℝ} {E ρ : ℂ} {U V : ℂ → ℂ}

section one
variable (hk : 0 < k) (hg : Good k E ρ) (hU : Sol P0 (cf E ρ) U) {x₀ : ℝ} (h0 : 0 < x₀) (hup : Up k U x₀)
include hU

theorem dU {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => U x) (deriv U x) x ∧ HasDerivAt (fun x : ℝ => deriv U x) (cf E ρ x * U x) x :=
  ⟨(hU.hasDerivAt isOpen_P0 (w := x) (by simpa [P0])).comp_ofReal, (hU.hasDerivAt' isOpen_P0 (w := x) (by simpa [P0])).comp_ofReal⟩

/-- the derivatives of `|U|²` and of `Re (Ū U')` -/
theorem dh {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => ‖U x‖ ^ 2) (2 * (starRingEnd ℂ (U x) * deriv U x).re) x ∧
    HasDerivAt (fun x : ℝ => (starRingEnd ℂ (U x) * deriv U x).re) (‖deriv U x‖ ^ 2 + (cf E ρ x).re * ‖U x‖ ^ 2) x := by
  obtain ⟨h1, h2⟩ := dU hU hx
  have e : ∀ z w : ℂ, inner ℝ z w = (starRingEnd ℂ z * w).re := fun z w => by rw [Complex.inner, mul_comm]
  constructor
  · simpa only [e] using h1.norm_sq
  · have h3 := h1.inner ℝ h2
    simp only [e] at h3
    refine h3.congr_deriv ?_
    rw [add_comm, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    congr 1
    · rw [mul_comm, mul_conj, ofReal_re]
    · rw [show starRingEnd ℂ (U x) * (cf E ρ x * U x) = cf E ρ x * (U x * starRingEnd ℂ (U x)) by ring, mul_conj, re_mul_ofReal]

include hk hg h0 hup

/-- The condition stays true, and `|U|²` grows. -/
theorem up_grow {x : ℝ} (hx : x₀ ≤ x) : Up k U x ∧ ‖U x₀‖ ^ 2 * Real.exp (2 * k * (x - x₀)) ≤ ‖U x‖ ^ 2 := by
  have hD : MonotoneOn (fun x : ℝ => (starRingEnd ℂ (U x) * deriv U x).re - k * ‖U x‖ ^ 2) (Set.Ici x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · have h := dh hU (h0.trans_le hx); exact (h.2.fun_sub (h.1.const_mul k)).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hx
      have h := dh hU (h0.trans hx); exact (h.2.fun_sub (h.1.const_mul k)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      have h := dh hU (h0.trans hx)
      rw [(h.2.fun_sub (h.1.const_mul k)).deriv]
      have h1 := mul_le_mul_of_nonneg_right (cf_re hg (h0.trans hx)) (sq_nonneg ‖U x‖)
      have h2 : (starRingEnd ℂ (U x) * deriv U x).re ≤ ‖U x‖ * ‖deriv U x‖ := (re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
      nlinarith [sq_nonneg (‖deriv U x‖ - k * ‖U x‖), mul_le_mul_of_nonneg_left h2 hk.le]
  have h1 : ∀ x, x₀ ≤ x → k * ‖U x‖ ^ 2 ≤ (starRingEnd ℂ (U x) * deriv U x).re := fun x hx => by
    have := hD (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
    simp only at this
    linarith [hup.2]
  have hM : MonotoneOn (fun x : ℝ => ‖U x‖ ^ 2 * Real.exp (-(2 * k * (x - x₀)))) (Set.Ici x₀) := by
    have hd : ∀ x : ℝ, x₀ ≤ x → HasDerivAt (fun x : ℝ => ‖U x‖ ^ 2 * Real.exp (-(2 * k * (x - x₀))))
        ((2 * (starRingEnd ℂ (U x) * deriv U x).re - 2 * k * ‖U x‖ ^ 2) * Real.exp (-(2 * k * (x - x₀)))) x := fun x hx => by
      have h2 : HasDerivAt (fun x : ℝ => -(2 * k * (x - x₀))) (-(2 * k)) x := by
        simpa using (((hasDerivAt_id' x).sub_const x₀).const_mul (2 * k)).fun_neg
      exact ((dh hU (h0.trans_le hx)).1.fun_mul h2.exp).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ici] at hx; exact (hd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      rw [(hd x (le_of_lt hx)).deriv]
      exact mul_nonneg (by linarith [h1 x (le_of_lt hx)]) (Real.exp_pos _).le
  have h3 := hM (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, Real.exp_neg] at h3
  have h4 : ‖U x₀‖ ^ 2 * Real.exp (2 * k * (x - x₀)) ≤ ‖U x‖ ^ 2 := by
    rwa [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h3
  refine ⟨⟨fun h => ?_, h1 x hx⟩, h4⟩
  rw [h, norm_zero] at h4
  have := mul_pos (pow_pos (norm_pos_iff.2 hup.1) 2) (Real.exp_pos (2 * k * (x - x₀)))
  norm_num at h4; linarith

end one

/-- The variation of `V / U` between two points of the ray. -/
theorem ratio_var (hk : 0 < k) (hg : Good k E ρ) (hU : Sol P0 (cf E ρ) U) (hV : Sol P0 (cf E ρ) V) {x₀ : ℝ} (h0 : 0 < x₀) (hup : Up k U x₀)
    {W : ℂ} (hW : ∀ w ∈ P0, wr U V w = W) {x : ℝ} (hx : x₀ ≤ x) : ‖V x / U x - V x₀ / U x₀‖ ≤ ‖W‖ / (2 * k * ‖U x₀‖ ^ 2) := by
  set M := ‖W‖ / (2 * k * ‖U x₀‖ ^ 2) with hM
  have hU0 : 0 < ‖U x₀‖ ^ 2 := pow_pos (norm_pos_iff.2 hup.1) 2
  have hd : ∀ y : ℝ, x₀ ≤ y → HasDerivAt (fun y : ℝ => V y / U y - V x₀ / U x₀) (W / U y ^ 2) y := fun y hy => by
    have hy0 := h0.trans_le hy
    have h1 := (up_grow hk hg hU h0 hup hy).1.1
    refine (((dU hV hy0).1.fun_div (dU hU hy0).1 h1).sub_const _).congr_deriv ?_
    rw [← hW y (by simpa [P0]), wr]; ring
  have hB : ∀ y : ℝ, HasDerivAt (fun y : ℝ => M * (1 - Real.exp (-(2 * k * (y - x₀))))) (M * (2 * k) * Real.exp (-(2 * k * (y - x₀)))) y := fun y => by
    have h2 : HasDerivAt (fun x : ℝ => -(2 * k * (x - x₀))) (-(2 * k)) y := by
      simpa using (((hasDerivAt_id' y).sub_const x₀).const_mul (2 * k)).fun_neg
    exact ((h2.exp.const_sub 1).const_mul M).congr_deriv (by ring)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := x₀) (b := x)
    (fun y hy => (hd y hy.1).continuousAt.continuousWithinAt) (fun y hy => (hd y hy.1).hasDerivWithinAt) (by simp) hB
    (fun y hy => by
      have h1 := (up_grow hk hg hU h0 hup hy.1).2
      rw [norm_div, norm_pow, Real.exp_neg, ← div_eq_mul_inv, hM]
      calc _ ≤ ‖W‖ / (‖U x₀‖ ^ 2 * Real.exp (2 * k * (y - x₀))) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h1
        _ = _ := by field_simp) (Set.right_mem_Icc.2 hx)
  refine key.trans ?_
  have hM0 : 0 ≤ M := by positivity
  nlinarith [Real.exp_pos (-(2 * k * (x - x₀)))]

/-- **The limit of `V / U`** with its error. -/
theorem ratio_limit (hk : 0 < k) (hg : Good k E ρ) (hU : Sol P0 (cf E ρ) U) (hV : Sol P0 (cf E ρ) V) {x₀ : ℝ} (h0 : 0 < x₀) (hup : Up k U x₀)
    {W : ℂ} (hW : ∀ w ∈ P0, wr U V w = W) : ∃ L : ℂ, Tendsto (fun x : ℝ => V x / U x) atTop (𝓝 L) ∧
      ∀ x, x₀ ≤ x → U x ≠ 0 ∧ ‖V x / U x - L‖ ≤ ‖W‖ / (2 * k * ‖U x₀‖ ^ 2) * Real.exp (-(2 * k * (x - x₀))) ∧ ‖V x / U x - L‖ ≤ ‖W‖ / (2 * k * ‖U x‖ ^ 2) := by
  have hU0 : 0 < ‖U x₀‖ ^ 2 := pow_pos (norm_pos_iff.2 hup.1) 2
  have hv : ∀ x y : ℝ, x₀ ≤ x → x ≤ y → ‖V y / U y - V x / U x‖ ≤ ‖W‖ / (2 * k * ‖U x‖ ^ 2) := fun x y hx hy =>
    ratio_var hk hg hU hV (h0.trans_le hx) (up_grow hk hg hU h0 hup hx).1 hW hy
  have hb : ∀ x : ℝ, x₀ ≤ x → ‖W‖ / (2 * k * ‖U x‖ ^ 2) ≤ ‖W‖ / (2 * k * ‖U x₀‖ ^ 2) * Real.exp (-(2 * k * (x - x₀))) := fun x hx => by
    calc _ ≤ ‖W‖ / (2 * k * (‖U x₀‖ ^ 2 * Real.exp (2 * k * (x - x₀)))) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (mul_le_mul_of_nonneg_left (up_grow hk hg hU h0 hup hx).2 (by positivity))
      _ = _ := by rw [Real.exp_neg]; field_simp
  have hlim : Tendsto (fun x : ℝ => ‖W‖ / (2 * k * ‖U x₀‖ ^ 2) * Real.exp (-(2 * k * (x - x₀)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 2 * k * (x - x₀)) atTop atTop := (tendsto_atTop_add_const_right _ (-x₀) tendsto_id).const_mul_atTop (by positivity)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (‖W‖ / (2 * k * ‖U x₀‖ ^ 2))
  have hc : Cauchy (map (fun x : ℝ => V x / U x) atTop) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨X, hX, hX0⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and (eventually_ge_atTop x₀)).exists
    refine ⟨_, image_mem_map (Ici_mem_atTop X), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h1 := (hv X x hX0 hx).trans (hb X hX0)
    have h2 := (hv X y hX0 hy).trans (hb X hX0)
    simp only [dist_eq_norm]
    calc _ = ‖(V x / U x - V X / U X) - (V y / U y - V X / U X)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ < ε := by linarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hc
  have hL' : Tendsto (fun x : ℝ => V x / U x) atTop (𝓝 L) := hL
  have h3 : ∀ x, x₀ ≤ x → ‖V x / U x - L‖ ≤ ‖W‖ / (2 * k * ‖U x‖ ^ 2) := fun x hx => by
    rw [norm_sub_rev]
    refine le_of_tendsto (hL'.sub_const _).norm ?_
    filter_upwards [eventually_ge_atTop x] with y hy using hv x y hx hy
  exact ⟨L, hL', fun x hx => ⟨(up_grow hk hg hU h0 hup hx).1.1, (h3 x hx).trans (hb x hx), h3 x hx⟩⟩

end LevelCrossing.Loc
