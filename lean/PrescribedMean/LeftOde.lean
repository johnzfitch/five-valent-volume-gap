/-
The left end, part 28: linear differential equations with analytic coefficients. In a Banach algebra the equation `W' = -W B` with `W(z₀) = 1` has an analytic
solution, by the power series; so the solutions of `u' = B u` in a Banach space are analytic, also at an end point of the interval.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Operator.Mul

namespace PrescribedMean.LeftOde

open Filter Topology Set Finset

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

/-- The coefficients of the solution. -/
noncomputable def wc (b : ℕ → 𝒜) : ℕ → 𝒜
  | 0 => 1
  | k + 1 => -((k + 1 : ℝ)⁻¹ • ∑ i : Fin (k + 1), wc b i * b (k - i))

omit [CompleteSpace 𝒜] in
theorem wc_succ (b : ℕ → 𝒜) (k : ℕ) : wc b (k + 1) = -((k + 1 : ℝ)⁻¹ • ∑ i ∈ range (k + 1), wc b i * b (k - i)) := by
  rw [wc, Finset.sum_range]

omit [CompleteSpace 𝒜] in
theorem wc_bound {b : ℕ → 𝒜} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hb : ∀ k, ‖b k‖ ≤ C * r ^ k) (k : ℕ) : ‖wc b k‖ ≤ ‖(1 : 𝒜)‖ * (C + r) ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [wc]
    · have h1 : ∀ i ∈ range (k + 1), ‖wc b i * b (k - i)‖ ≤ ‖(1 : 𝒜)‖ * C * (C + r) ^ k := fun i hi => by
        have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        calc _ ≤ ‖wc b i‖ * ‖b (k - i)‖ := norm_mul_le _ _
          _ ≤ (‖(1 : 𝒜)‖ * (C + r) ^ i) * (C * (C + r) ^ (k - i)) := by
            refine mul_le_mul (ih i (by omega)) ((hb _).trans ?_) (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (by linarith) _) hC
          _ = ‖(1 : 𝒜)‖ * C * ((C + r) ^ i * (C + r) ^ (k - i)) := by ring
          _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hi']
      have hk : (0 : ℝ) < k + 1 := by positivity
      rw [wc_succ, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_le_iff₀ hk]
      refine (norm_sum_le_of_le _ h1).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      rw [pow_succ]
      have : 0 ≤ ‖(1 : 𝒜)‖ * (C + r) ^ k * r := by positivity
      nlinarith

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℕ → E} {M ρ δ x : ℝ}

theorem term_bd (_ : 0 ≤ M) (_ : 0 < ρ) (hδ : δ * ρ = 1 / 2) (hδ0 : 0 < δ) (ha : ∀ k, ‖a k‖ ≤ M * ρ ^ k) (hx : |x| ≤ δ) (n : ℕ) : ‖x ^ n • a n‖ ≤ M * (1 / 2) ^ n := by
  rw [norm_smul, norm_pow, Real.norm_eq_abs]
  calc _ ≤ δ ^ n * (M * ρ ^ n) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx n) (ha n) (norm_nonneg _) (by positivity)
    _ = M * (δ * ρ) ^ n := by rw [mul_pow]; ring
    _ = _ := by rw [hδ]

theorem term_sum (hM : 0 ≤ M) (hρ : 0 < ρ) (hδ : δ * ρ = 1 / 2) (hδ0 : 0 < δ) (ha : ∀ k, ‖a k‖ ≤ M * ρ ^ k) (hx : |x| ≤ δ) : Summable fun n => ‖x ^ n • a n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bd hM hρ hδ hδ0 ha hx) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M)

theorem ser_deriv [CompleteSpace E] (hM : 0 ≤ M) (hρ : 0 < ρ) (hδ : δ * ρ = 1 / 2) (hδ0 : 0 < δ) (ha : ∀ k, ‖a k‖ ≤ M * ρ ^ k) (hx : |x| < δ) :
    HasDerivAt (fun x : ℝ => ∑' n, x ^ n • a n) (∑' n : ℕ, ((n : ℝ) * x ^ (n - 1)) • a n) x := by
  have hu : Summable fun n : ℕ => (n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n * (2 * ρ * M) := by
    have h : ‖(1 / 2 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num
    exact (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 h).mul_right _
  have hd : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) δ → HasDerivAt (fun x : ℝ => x ^ n • a n) (((n : ℝ) * y ^ (n - 1)) • a n) y := fun n y _ =>
    (hasDerivAt_pow n y).smul_const (a n)
  have hb : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) δ → ‖((n : ℝ) * y ^ (n - 1)) • a n‖ ≤ (n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n * (2 * ρ * M) := fun n y hy => by
    have hy' : |y| ≤ δ := by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le
    rcases n with _ | n
    · simp
    · rw [norm_smul, norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, Nat.add_sub_cancel, pow_one]
      calc _ ≤ ((n + 1 : ℕ) : ℝ) * δ ^ n * (M * ρ ^ (n + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy' n) (Nat.cast_nonneg _)) (ha _) (norm_nonneg _) (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) * (δ * ρ) ^ n * (ρ * M) := by rw [mul_pow, pow_succ]; ring
        _ = _ := by rw [hδ, pow_succ]; ring
  have h0 : Summable fun n : ℕ => (0 : ℝ) ^ n • a n := (term_sum hM hρ hδ hδ0 ha (by rw [abs_zero]; exact hδ0.le)).of_norm
  have hx' : x ∈ Metric.ball (0 : ℝ) δ := by rw [Metric.mem_ball, dist_zero_right]; exact hx
  have hpc : IsPreconnected (Metric.ball (0 : ℝ) δ) := (convex_ball _ _).isPreconnected
  exact hasDerivAt_tsum_of_isPreconnected (g := fun n x => x ^ n • a n) (g' := fun n x => ((n : ℝ) * x ^ (n - 1)) • a n) (𝕜 := ℝ) hu Metric.isOpen_ball hpc hd hb (Metric.mem_ball_self hδ0) h0 hx'

theorem ser_analytic [CompleteSpace E] (hM : 0 ≤ M) (hρ : 0 < ρ) (hδ : δ * ρ = 1 / 2) (hδ0 : 0 < δ) (ha : ∀ k, ‖a k‖ ≤ M * ρ ^ k) (z₀ : ℝ) :
    AnalyticAt ℝ (fun z : ℝ => ∑' n, (z - z₀) ^ n • a n) z₀ := by
  set q : FormalMultilinearSeries ℝ ℝ E := fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n) with hq
  refine ⟨q, hasFPowerSeriesAt_iff.2 ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ0] with x hx
  have hx' : |x| ≤ δ := by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
  have e : ∀ n, q.coeff n = a n := fun n => by
    rw [FormalMultilinearSeries.coeff, hq]; simp only
    rw [ContinuousMultilinearMap.mkPiRing_apply]; simp
  simp only [e, add_sub_cancel_left]
  exact (term_sum hM hρ hδ hδ0 ha hx').of_norm.hasSum

end

theorem wc_val {b : ℕ → 𝒜} {x : ℝ} (hw : Summable fun n => ‖x ^ n • wc b n‖) (hb : Summable fun n => ‖x ^ n • b n‖) :
    ∑' n : ℕ, ((n : ℝ) * x ^ (n - 1)) • wc b n = -((∑' n, x ^ n • wc b n) * ∑' n, x ^ n • b n) := by
  have h1 : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1)) • wc b (n + 1) = -∑ kl ∈ antidiagonal n, (x ^ kl.1 • wc b kl.1) * (x ^ kl.2 • b kl.2) := fun n => by
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [wc_succ, Nat.add_sub_cancel, smul_neg, smul_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only
    rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_cancel' hi']
    congr 1; push_cast; field_simp
  have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hw hb
  have h3 : Summable fun n : ℕ => ((n : ℝ) * x ^ (n - 1)) • wc b n := by
    rw [← summable_nat_add_iff 1]
    simp only [h1]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hw hb).of_norm.neg
  rw [h3.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add, h1, tsum_neg]
  rw [← h2]

omit [CompleteSpace 𝒜] in
/-- The coefficients of an analytic function. -/
theorem coeff_bound {B : ℝ → 𝒜} {z₀ : ℝ} (hB : AnalyticAt ℝ B z₀) : ∃ (b : ℕ → 𝒜) (C r : ℝ), 0 ≤ C ∧ 0 < r ∧ (∀ k, ‖b k‖ ≤ C * r ^ k) ∧
    ∀ᶠ x in 𝓝 (0 : ℝ), HasSum (fun n => x ^ n • b n) (B (z₀ + x)) := by
  obtain ⟨p, hp⟩ := hB
  have hs := hasFPowerSeriesAt_iff.1 hp
  obtain ⟨R, hR, hRs⟩ := Metric.eventually_nhds_iff.1 hs
  have h1 : HasSum (fun n => (R / 2) ^ n • p.coeff n) (B (z₀ + R / 2)) := hRs (by rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith)
  obtain ⟨C, hC⟩ := h1.summable.tendsto_atTop_zero.norm.bddAbove_range
  refine ⟨p.coeff, max C 0, (R / 2)⁻¹, le_max_right _ _, by positivity, fun k => ?_, hs⟩
  have h2 : ‖(R / 2) ^ k • p.coeff k‖ ≤ C := hC ⟨k, rfl⟩
  rw [norm_smul, norm_pow, Real.norm_of_nonneg (by positivity)] at h2
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h2.trans (le_max_left _ _)

/-- **The analytic solution.** -/
theorem exists_W {B : ℝ → 𝒜} {z₀ : ℝ} (hB : AnalyticAt ℝ B z₀) :
    ∃ W : ℝ → 𝒜, AnalyticAt ℝ W z₀ ∧ W z₀ = 1 ∧ ∀ᶠ z in 𝓝 z₀, HasDerivAt W (-(W z * B z)) z := by
  obtain ⟨b, C, r, hC, hr, hb, hs⟩ := coeff_bound hB
  have hρ0 : 0 < C + r := by positivity
  have hwb : ∀ k, ‖wc b k‖ ≤ ‖(1 : 𝒜)‖ * (C + r) ^ k := wc_bound hC hr.le hb
  have hbb : ∀ k, ‖b k‖ ≤ C * (C + r) ^ k := fun k => (hb k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (by linarith) _) hC)
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (C + r) = 1 / 2 := ⟨(2 * (C + r))⁻¹, by positivity, by field_simp⟩
  refine ⟨fun z => ∑' n, (z - z₀) ^ n • wc b n, ser_analytic (M := ‖(1 : 𝒜)‖) (norm_nonneg _) hρ0 hδ hδ0 hwb z₀, ?_, ?_⟩
  · simp only [sub_self]
    rw [tsum_eq_single 0 fun n hn => by rw [zero_pow hn, zero_smul]]
    rw [pow_zero, one_smul, wc]
  · have h4 : Tendsto (fun z : ℝ => z - z₀) (𝓝 z₀) (𝓝 0) := by
      have := (show Continuous fun z : ℝ => z - z₀ by fun_prop).tendsto z₀
      rwa [sub_self] at this
    filter_upwards [h4 (Metric.ball_mem_nhds (0 : ℝ) hδ0), h4.eventually hs] with z h5 h6
    have h5' : |z - z₀| < δ := by rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at h5; exact h5
    have s1 : Summable fun n => ‖(z - z₀) ^ n • wc b n‖ := term_sum (M := ‖(1 : 𝒜)‖) (norm_nonneg _) hρ0 hδ hδ0 hwb h5'.le
    have s2 : Summable fun n => ‖(z - z₀) ^ n • b n‖ := term_sum (M := C) hC hρ0 hδ hδ0 hbb h5'.le
    have h7 := wc_val s1 s2
    have h8 := h6.tsum_eq
    rw [add_sub_cancel] at h8
    have h9 := (ser_deriv (M := ‖(1 : 𝒜)‖) (norm_nonneg _) hρ0 hδ hδ0 hwb h5').comp_sub_const z z₀
    rw [h7, h8] at h9
    exact h9

/-- **Analytic solutions.** A solution of `u' = B u` on the part of a neighbourhood of `z₀` in an interval `J` agrees there with an analytic function. -/
theorem analytic_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {B : ℝ → E →L[ℝ] E} {z₀ : ℝ} (hB : AnalyticAt ℝ B z₀)
    {J : Set ℝ} (hJ : Convex ℝ J) (hJo : IsOpen J) {u : ℝ → E} (hu : ∀ z ∈ J, HasDerivAt u (B z (u z)) z) :
    ∃ v : ℝ → E, AnalyticAt ℝ v z₀ ∧ ∀ᶠ z in 𝓝 z₀, z ∈ J → u z = v z := by
  obtain ⟨W, h1, h2, h3⟩ := exists_W hB
  have hun : IsUnit (W z₀) := by rw [h2]; exact isUnit_one
  have hinv : AnalyticAt ℝ (fun z => Ring.inverse (W z)) z₀ := by
    obtain ⟨U, hU⟩ := hun
    have h4 : AnalyticAt ℝ Ring.inverse (W z₀) := by rw [← hU]; exact analyticAt_inverse U
    exact h4.comp h1
  have hue : ∀ᶠ z in 𝓝 z₀, IsUnit (W z) := h1.continuousAt.eventually (Units.isOpen.mem_nhds hun)
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and hue)
  have hconst : ∃ c : E, ∀ z ∈ Metric.ball z₀ ε ∩ J, W z (u z) = c := by
    rcases (Metric.ball z₀ ε ∩ J).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · exact ⟨0, fun z hz => by rw [h0] at hz; exact hz.elim⟩
    · refine ⟨W y (u y), fun z hz => ?_⟩
      have hd : ∀ x ∈ Metric.ball z₀ ε ∩ J, HasDerivAt (fun x => W x (u x)) 0 x := fun x hx => by
        have := (h5 x hx.1).1.clm_apply (hu x hx.2)
        convert this using 1
        simp
      exact ((Metric.isOpen_ball.inter hJo).is_const_of_deriv_eq_zero ((convex_ball _ _).inter hJ).isPreconnected
        (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv) hz hy)
  obtain ⟨c, hc⟩ := hconst
  refine ⟨fun z => Ring.inverse (W z) c, ((ContinuousLinearMap.apply ℝ E c).analyticAt _).comp hinv, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z₀ hε] with z hz hzJ
  rw [← hc z ⟨hz, hzJ⟩]
  have := Ring.inverse_mul_cancel _ (h5 z hz).2
  exact (congrArg (fun f : E →L[ℝ] E => f (u z)) this).symm

end PrescribedMean.LeftOde
