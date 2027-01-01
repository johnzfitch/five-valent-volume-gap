/-
"Which Wave at Zero?" (`masses.tex`), uniqueness of the waves, part 4: the energy identity at one radius, and Gronwall's inequality from infinity.
-/
import ZeroWaves.WaveWallB

namespace ZeroWaves.Slice

open MeasureTheory Set Filter Topology intervalIntegral

theorem cs {f : ℝ → ℝ} (hf : Continuous f) : (∫ t in (0 : ℝ)..Real.pi, |f t|) ^ 2 ≤ Real.pi * ∫ t in (0 : ℝ)..Real.pi, f t ^ 2 := by
  have hp := Real.pi_pos
  set N := ∫ t in (0 : ℝ)..Real.pi, |f t| with hN
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, (|f t| - N / Real.pi) ^ 2 := integral_nonneg hp.le fun t _ => sq_nonneg _
  have h2 : ∫ t in (0 : ℝ)..Real.pi, (|f t| - N / Real.pi) ^ 2 = (∫ t in (0 : ℝ)..Real.pi, f t ^ 2) - 2 * (N / Real.pi) * N + Real.pi * (N / Real.pi) ^ 2 := by
    have e : ∀ t, (|f t| - N / Real.pi) ^ 2 = f t ^ 2 - 2 * (N / Real.pi) * |f t| + (N / Real.pi) ^ 2 := fun t => by rw [← sq_abs (f t)]; ring
    simp only [e]
    have c1 : Continuous fun t => f t ^ 2 := hf.pow 2
    have c2 : Continuous fun t => 2 * (N / Real.pi) * |f t| := hf.abs.const_mul _
    have c3 : Continuous fun t => f t ^ 2 - 2 * (N / Real.pi) * |f t| := c1.sub c2
    rw [integral_add (c3.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp [← hN]
  rw [h2] at h1
  have h3 : Real.pi * ((∫ t in (0 : ℝ)..Real.pi, f t ^ 2) - 2 * (N / Real.pi) * N + Real.pi * (N / Real.pi) ^ 2) = Real.pi * (∫ t in (0 : ℝ)..Real.pi, f t ^ 2) - N ^ 2 := by
    field_simp; ring
  have h4 := mul_nonneg hp.le h1
  rw [h3] at h4; linarith

/-- **The energy identity.** The terms with `σ` cancel. -/
theorem slice {σ B B₀ M : ℝ} {f g v fy gy : ℝ → ℝ} (hσ : σ ≠ 0) (hf : Continuous f) (hg : Continuous g) (hv : Continuous v) (hfy : ContinuousOn fy (Icc 0 Real.pi))
    (hgy : ContinuousOn gy (Icc 0 Real.pi)) (d1 : ∀ t ∈ Ioo 0 Real.pi, HasDerivAt fy ((σ * (g t + M) - v t * f t) / 2) t)
    (d2 : ∀ t ∈ Ioo 0 Real.pi, HasDerivAt gy ((σ * f t - v t * (g t + M)) / 2) t) (h0 : fy 0 = 0) (hπ : gy Real.pi * ∫ t in (0 : ℝ)..Real.pi, g t = 0)
    (hB : ∀ t ∈ Icc 0 Real.pi, |v t| ≤ B) (hB0 : B ≤ B₀) (hM : |σ * M| ≤ B * ∫ t in (0 : ℝ)..Real.pi, |f t|) :
    |∫ t in (0 : ℝ)..Real.pi, (f t * fy t + g t * gy t)| ≤ B * (Real.pi * (Real.pi + 1 + Real.pi * B₀ / |σ|)) * ((∫ t in (0 : ℝ)..Real.pi, f t ^ 2) + ∫ t in (0 : ℝ)..Real.pi, g t ^ 2) := by
  have hp := Real.pi_pos
  have hp0 := hp.le
  have hB1 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hp0⟩)
  have ii : ∀ {h : ℝ → ℝ} (_ : Continuous h) (a b : ℝ), IntervalIntegrable h volume a b := fun h a b => h.intervalIntegrable a b
  set N1 := ∫ t in (0 : ℝ)..Real.pi, |f t| with hN1
  set N2 := ∫ t in (0 : ℝ)..Real.pi, |g t| with hN2
  have n1 : 0 ≤ N1 := integral_nonneg hp0 fun t _ => abs_nonneg _
  have n2 : 0 ≤ N2 := integral_nonneg hp0 fun t _ => abs_nonneg _
  let P : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  let Q : ℝ → ℝ := fun t => ∫ s in Real.pi..t, f s
  let W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, v s * f s
  let X : ℝ → ℝ := fun t => ∫ s in Real.pi..t, v s * (g s + M)
  have cvf : Continuous fun s => v s * f s := hv.mul hf
  have cvg : Continuous fun s => v s * (g s + M) := hv.mul (hg.add continuous_const)
  have dP : ∀ t, HasDerivAt P (g t) t := fun t => hg.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have dQ : ∀ t, HasDerivAt Q (f t) t := fun t => hf.integral_hasStrictDerivAt Real.pi t |>.hasDerivAt
  have dW : ∀ t, HasDerivAt W (v t * f t) t := fun t => cvf.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have dX : ∀ t, HasDerivAt X (v t * (g t + M)) t := fun t => cvg.integral_hasStrictDerivAt Real.pi t |>.hasDerivAt
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (dP t).continuousAt
  have cQ : Continuous Q := continuous_iff_continuousAt.2 fun t => (dQ t).continuousAt
  have cW : Continuous W := continuous_iff_continuousAt.2 fun t => (dW t).continuousAt
  have cX : Continuous X := continuous_iff_continuousAt.2 fun t => (dX t).continuousAt
  have hP0 : P 0 = 0 := integral_same
  have hW0 : W 0 = 0 := integral_same
  have hQπ : Q Real.pi = 0 := integral_same
  have hXπ : X Real.pi = 0 := integral_same
  have m1 : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, hp0⟩
  have m2 : Real.pi ∈ Icc 0 Real.pi := ⟨hp0, le_rfl⟩
  have const : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc 0 Real.pi) → (∀ t ∈ Ioo 0 Real.pi, HasDerivAt h 0 t) → ∀ x ∈ Icc 0 Real.pi, ∀ y ∈ Icc 0 Real.pi, h x = h y := by
    intro h hc hd
    have : ∀ x ∈ Icc 0 Real.pi, h x = h 0 := fun x hx => by
      have := integral_eq_sub_of_hasDerivAt_of_le hx.1 (hc.mono (Icc_subset_Icc_right hx.2)) (fun t ht => hd t ⟨ht.1, ht.2.trans_le hx.2⟩) (ii continuous_const _ _)
      rw [intervalIntegral.integral_zero] at this; linarith
    exact fun x hx y hy => (this x hx).trans (this y hy).symm
  have e1 : ∀ t ∈ Icc 0 Real.pi, fy t = (σ * (P t + M * t) - W t) / 2 := fun t ht => by
    have := const (h := fun t => fy t - (σ * (P t + M * t) - W t) / 2) (hfy.sub (by fun_prop)) (fun t ht =>
      ((d1 t ht).sub (((((dP t).add ((hasDerivAt_id t).const_mul M)).const_mul σ).sub (dW t)).div_const 2)).congr_deriv (by ring)) t ht 0 m1
    simp only [h0, hP0, hW0] at this; linarith
  have e2 : ∀ t ∈ Icc 0 Real.pi, gy t = gy Real.pi + (σ * Q t - X t) / 2 := fun t ht => by
    have := const (h := fun t => gy t - (σ * Q t - X t) / 2) (hgy.sub (by fun_prop)) (fun t ht =>
      ((d2 t ht).sub ((((dQ t).const_mul σ).sub (dX t)).div_const 2)).congr_deriv (by ring)) t ht Real.pi m2
    simp only [hQπ, hXπ] at this; linarith
  -- the cancellation
  have e3 : ∫ t in (0 : ℝ)..Real.pi, (f t * P t + Q t * g t) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t => Q t * P t) (fun t _ => (dQ t).mul (dP t)) (ii (by fun_prop) _ _)]
    simp [hP0, hQπ]
  let h : ℝ → ℝ := fun t => f t * (σ * M * t - W t) / 2 - g t * X t / 2
  have ch : Continuous h := by fun_prop
  have e4 : ∫ t in (0 : ℝ)..Real.pi, (f t * fy t + g t * gy t) = ∫ t in (0 : ℝ)..Real.pi, h t := by
    have : ∫ t in (0 : ℝ)..Real.pi, (f t * fy t + g t * gy t) = ∫ t in (0 : ℝ)..Real.pi, ((σ / 2 * (f t * P t + Q t * g t) + gy Real.pi * g t) + h t) :=
      integral_congr fun t ht => by
        rw [uIcc_of_le hp0] at ht
        simp only [e1 t ht, e2 t ht, h]; ring
    rw [this, integral_add (ii (by fun_prop) _ _) (ii ch _ _), integral_add (ii (by fun_prop) _ _) (ii (by fun_prop) _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e3, hπ]
    ring
  -- the bounds
  have aM : |M| ≤ B * N1 / |σ| := by
    rw [le_div_iff₀ (abs_pos.2 hσ), mul_comm, ← abs_mul]; exact hM
  have aW : ∀ t ∈ Icc 0 Real.pi, |W t| ≤ B * N1 := fun t ht => by
    rw [hN1, ← intervalIntegral.integral_const_mul]
    refine (abs_integral_le_integral_abs ht.1).trans ((integral_mono_on ht.1 (ii cvf.abs _ _) (ii (hf.abs.const_mul B) _ _) fun s hs => ?_).trans
      (integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall fun s => by positivity) (ii (hf.abs.const_mul B) _ _)))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB s ⟨hs.1, hs.2.trans ht.2⟩) (abs_nonneg _)
  have cga : Continuous fun s => B * (|g s| + |M|) := by fun_prop
  have aX : ∀ t ∈ Icc 0 Real.pi, |X t| ≤ B * (N2 + Real.pi * |M|) := fun t ht => by
    have e : ∫ s in (0 : ℝ)..Real.pi, B * (|g s| + |M|) = B * (N2 + Real.pi * |M|) := by
      rw [intervalIntegral.integral_const_mul, integral_add (ii hg.abs _ _) (ii continuous_const _ _), intervalIntegral.integral_const]; simp [hN2]
    rw [← e, show X t = -∫ s in t..Real.pi, v s * (g s + M) from integral_symm _ _, abs_neg]
    refine (abs_integral_le_integral_abs ht.2).trans ((integral_mono_on ht.2 (ii cvg.abs _ _) (ii cga _ _) fun s hs => ?_).trans
      (integral_mono_interval ht.1 ht.2 le_rfl (Eventually.of_forall fun s => by positivity) (ii cga _ _)))
    rw [abs_mul]; exact mul_le_mul (hB s ⟨ht.1.trans hs.1, hs.2⟩) (abs_add_le _ _) (abs_nonneg _) hB1
  have ah : |∫ t in (0 : ℝ)..Real.pi, h t| ≤ (B * N1 * (Real.pi + 1) / 2) * N1 + (B * (N2 + Real.pi * |M|) / 2) * N2 := by
    have e : ∫ t in (0 : ℝ)..Real.pi, ((B * N1 * (Real.pi + 1) / 2) * |f t| + (B * (N2 + Real.pi * |M|) / 2) * |g t|) =
        (B * N1 * (Real.pi + 1) / 2) * N1 + (B * (N2 + Real.pi * |M|) / 2) * N2 := by
      rw [integral_add (ii (by fun_prop) _ _) (ii (by fun_prop) _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← e]
    refine (abs_integral_le_integral_abs hp0).trans (integral_mono_on hp0 (ii ch.abs _ _) (ii (by fun_prop) _ _) fun t ht => ?_)
    have h1 : |σ * M * t - W t| ≤ B * N1 * (Real.pi + 1) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht.1]
      have := mul_le_mul hM ht.2 ht.1 (by positivity)
      linarith [aW t ht]
    simp only [h]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (f t)); linarith
    · rw [abs_div, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left (aX t ht) (abs_nonneg (g t)); linarith
  rw [e4]
  refine ah.trans ?_
  have c1 := cs hf
  have c2 := cs hg
  rw [← hN1] at c1
  rw [← hN2] at c2
  set a := ∫ t in (0 : ℝ)..Real.pi, f t ^ 2
  set b := ∫ t in (0 : ℝ)..Real.pi, g t ^ 2
  have hs : 0 < |σ| := abs_pos.2 hσ
  set k := Real.pi * B₀ / |σ| with hk
  have hk0 : 0 ≤ k := by have := hB1.trans hB0; positivity
  have a1 : Real.pi * |M| ≤ k * N1 := by
    refine (mul_le_mul_of_nonneg_left aM hp0).trans ?_
    rw [hk, show Real.pi * (B * N1 / |σ|) = B * N1 * (Real.pi / |σ|) by ring, show Real.pi * B₀ / |σ| * N1 = B₀ * N1 * (Real.pi / |σ|) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB0 n1) (by positivity)
  have a2 : N1 * N2 ≤ (N1 ^ 2 + N2 ^ 2) / 2 := by nlinarith [sq_nonneg (N1 - N2)]
  have a3 : N1 ^ 2 + N2 ^ 2 ≤ Real.pi * (a + b) := by linarith
  have a4 : (B * N1 * (Real.pi + 1) / 2) * N1 + (B * (N2 + Real.pi * |M|) / 2) * N2 ≤ B * ((Real.pi + 1 + k) * (N1 ^ 2 + N2 ^ 2)) := by
    have : (N1 * (Real.pi + 1) / 2) * N1 + ((N2 + Real.pi * |M|) / 2) * N2 ≤ (Real.pi + 1 + k) * (N1 ^ 2 + N2 ^ 2) := by
      have b1 := mul_le_mul_of_nonneg_right a1 n2
      have b2 := mul_le_mul_of_nonneg_left a2 hk0
      nlinarith [sq_nonneg N1, sq_nonneg N2, mul_nonneg hp0 (sq_nonneg N1), mul_nonneg hp0 (sq_nonneg N2), mul_nonneg hk0 (add_nonneg (sq_nonneg N1) (sq_nonneg N2))]
    have := mul_le_mul_of_nonneg_left this hB1
    linarith
  refine a4.trans ?_
  have := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ B * (Real.pi + 1 + k))
  linarith

/-- **Gronwall's inequality from infinity.** -/
theorem gron {e e' : ℝ → ℝ} {y₁ C : ℝ} (hC : 0 ≤ C) (hd : ∀ y ≥ y₁, HasDerivAt e (e' y) y) (hb : ∀ y ≥ y₁, |e' y| ≤ C * Real.exp (-y) * e y) (h0 : ∀ y ≥ y₁, 0 ≤ e y)
    (hl : Tendsto e atTop (𝓝 0)) : ∀ y ≥ y₁, e y = 0 := by
  have dd : ∀ y ≥ y₁, HasDerivAt (fun y => e y * Real.exp (-C * Real.exp (-y))) ((e' y + C * Real.exp (-y) * e y) * Real.exp (-C * Real.exp (-y))) y := fun y hy => by
    have h1 := (((hasDerivAt_neg y).exp).const_mul (-C)).exp
    exact ((hd y hy).mul h1).congr_deriv (by ring)
  have mono : MonotoneOn (fun y => e y * Real.exp (-C * Real.exp (-y))) (Ici y₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici y₁) (fun y hy => (dd y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) fun y hy => ?_
    · rw [interior_Ici] at hy; exact (dd y (le_of_lt hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hy
      rw [(dd y (le_of_lt hy)).deriv]
      exact mul_nonneg (by linarith [neg_abs_le (e' y), hb y (le_of_lt hy)]) (Real.exp_pos _).le
  intro y hy
  have h1 : Tendsto (fun z => e z * Real.exp (-C * Real.exp (-z))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hl
    · filter_upwards [eventually_ge_atTop y₁] with z hz using mul_nonneg (h0 z hz) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop y₁] with z hz
      exact mul_le_of_le_one_right (h0 z hz) (Real.exp_le_one_iff.2 (by have := Real.exp_pos (-z); nlinarith))
  have h2 : e y * Real.exp (-C * Real.exp (-y)) ≤ 0 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop y] with z hz using mono hy (le_trans hy hz) hz
  exact le_antisymm (nonpos_of_mul_nonpos_left h2 (Real.exp_pos _)) (h0 y hy)

end ZeroWaves.Slice
