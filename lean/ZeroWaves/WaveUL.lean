/-
"Which Wave at Zero?" (`masses.tex`), Section 2: if `e^{-zω/2} ψ(e^{-ω})`, `ψ` holomorphic near `0`, solves the equation, then the Taylor coefficients of `ψ` satisfy
the recursion; so `ψ` is the normalised series if `z` is not a negative integer.
-/
import ZeroWaves.WaveEnd

namespace ZeroWaves.UL

open Finset Complex PhaseRule.Connection ZeroWaves.Coeff ZeroWaves.Series Filter Topology

theorem coeff_zero {S : ℝ} (hS : 0 < S) (n : ℕ) : ∀ q : ℕ → ℂ, Conv q S → (∀ ξ, ξ ≠ 0 → ‖ξ‖ < S → psum q ξ = 0) → q n = 0 := by
  induction n with
  | zero =>
    intro q hq h
    have h1 : Tendsto (psum q) (𝓝[≠] 0) (𝓝 (psum q 0)) := (hq.hasDerivAt (by simpa using hS)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (psum q) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hS)] with ξ h3 h4
      exact (h ξ h3 (by simpa using h4)).symm
    rw [← psum_zero q]; exact tendsto_nhds_unique h1 h2
  | succ n ih =>
    intro q hq h
    have h1 := ih (dco q) hq.dco fun ξ h3 h4 => by
      have h5 := hq.hasDerivAt h4
      have h6 : psum q =ᶠ[𝓝 ξ] fun _ => 0 := by
        filter_upwards [isOpen_ne.mem_nhds h3, Metric.isOpen_ball.mem_nhds (show ξ ∈ Metric.ball (0 : ℂ) S by simpa using h4)] with x h7 h8
        exact h x h7 (by simpa using h8)
      exact (h5.congr_of_eventuallyEq h6.symm).unique (hasDerivAt_const ξ (0 : ℂ))
    rw [dco] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast n.succ_ne_zero)

theorem conv_add {p q : ℕ → ℂ} {S : ℝ} (hp : Conv p S) (hq : Conv q S) (s t : ℂ) : Conv (fun j => s * p j + t * q j) S := fun r h0 hr => by
  obtain ⟨B, hB⟩ := hp r h0 hr
  obtain ⟨B', hB'⟩ := hq r h0 hr
  refine ⟨‖s‖ * B + ‖t‖ * B', fun n => ?_⟩
  calc _ ≤ (‖s * p n‖ + ‖t * q n‖) * r ^ n := by gcongr; exact norm_add_le _ _
    _ = ‖s‖ * (‖p n‖ * r ^ n) + ‖t‖ * (‖q n‖ * r ^ n) := by rw [norm_mul, norm_mul]; ring
    _ ≤ _ := by gcongr; exacts [hB n, hB' n]

theorem conv_mono {p : ℕ → ℂ} {S S' : ℝ} (hp : Conv p S) (h : S' ≤ S) : Conv p S' := fun r h0 hr => hp r h0 (hr.trans_le h)

/-- The Taylor series, with Cauchy's estimate. -/
theorem taylor {ψ : ℂ → ℂ} {ρ : ℝ} (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 ρ)) : ∃ p : ℕ → ℂ, Conv p ρ ∧ (∀ ξ, ‖ξ‖ < ρ → psum p ξ = ψ ξ) ∧
    ∀ s M, 0 < s → s < ρ → (∀ ξ, ‖ξ‖ = s → ‖ψ ξ‖ ≤ M) → ∀ j, ‖p j‖ ≤ M / s ^ j := by
  have hs : ∀ ξ, ‖ξ‖ < ρ → HasSum (fun n => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0) * ξ ^ n) (ψ ξ) := fun ξ hξ => by
    have := hasSum_taylorSeries_on_ball hψ (z := ξ) (by simpa using hξ)
    refine this.congr_fun fun n => ?_
    simp only [sub_zero, smul_eq_mul]; ring
  refine ⟨fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n ψ 0, fun r h0 hr => ?_, fun ξ hξ => (hs ξ hξ).tsum_eq, fun s M h0 h1 hM j => ?_⟩
  · have h1 := (hs r (by rwa [norm_real, Real.norm_of_nonneg h0])).summable.norm.tendsto_atTop_zero.bddAbove_range
    obtain ⟨B, hB⟩ := h1
    refine ⟨B, fun n => ?_⟩
    have := hB ⟨n, rfl⟩
    simpa [norm_mul, norm_pow, abs_of_nonneg h0] using this
  · have h2 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j h0 (f := ψ) (c := 0) (C := M)
      ((hψ.mono (Metric.closedBall_subset_ball h1)).diffContOnCl_ball subset_rfl) fun z hz => hM z (by simpa using hz)
    have h3 : (0 : ℝ) < j.factorial := by positivity
    rw [norm_mul, norm_inv, norm_natCast]
    calc _ ≤ (j.factorial : ℝ)⁻¹ * (j.factorial * M / s ^ j) := by gcongr
      _ = _ := by field_simp

/-- **The recursion.** -/
theorem recursion {a p : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (ha : Conv a ρ) (a0 : a 0 = 0) (hp : Conv p ρ) {z : ℂ} {g : ℂ → ℂ}
    (h1 : ∀ w, ‖exp (-w)‖ < ρ → HasDerivAt (fn z p) (g w) w)
    (h2 : ∀ w, ‖exp (-w)‖ < ρ → HasDerivAt g ((z ^ 2 / 4 + psum a (exp (-w))) * fn z p w) w) (j : ℕ) :
    den z j * p j = ∑ i ∈ range j, a (j - i) * p i := by
  have hmul : ∀ ξ, ‖ξ‖ < ρ → psum a ξ * psum p ξ = psum (fun j => ∑ i ∈ range j, a (j - i) * p i) ξ := fun ξ hξ => psum_mul ha hp a0 hξ
  have hc : Conv (fun j => ∑ i ∈ range j, a (j - i) * p i) ρ := by
    have hd : DifferentiableOn ℂ (fun ξ => psum a ξ * psum p ξ) (Metric.ball 0 ρ) := fun ξ hξ =>
      ((ha.hasDerivAt (by simpa using hξ)).mul (hp.hasDerivAt (by simpa using hξ))).differentiableAt.differentiableWithinAt
    intro r h0 hr
    obtain ⟨t, t1, t2⟩ := exists_between hr
    have ht : 0 < t := h0.trans_lt t1
    obtain ⟨B, hB⟩ := ha t ht.le t2
    obtain ⟨B', hB'⟩ := hp t ht.le t2
    obtain ⟨C, hC⟩ := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := r / t) (by rw [Real.norm_of_nonneg (by positivity)]; exact (div_lt_one ht).2 t1)).tendsto_atTop_zero.bddAbove_range
    refine ⟨B * B' * C, fun n => ?_⟩
    have hBB : 0 ≤ B := le_trans (by positivity) (hB 0)
    have hBB' : 0 ≤ B' := le_trans (by positivity) (hB' 0)
    have e1 : ‖∑ i ∈ range n, a (n - i) * p i‖ * t ^ n ≤ n * (B * B') := by
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
      rw [sum_mul]
      calc _ ≤ ∑ _i ∈ range n, B * B' := sum_le_sum fun i hi => by
            have hi := mem_range.1 hi
            rw [norm_mul]
            calc _ = (‖a (n - i)‖ * t ^ (n - i)) * (‖p i‖ * t ^ i) := by
                  rw [show t ^ n = t ^ (n - i) * t ^ i by rw [← pow_add]; congr 1; omega]; ring
              _ ≤ _ := by gcongr; exacts [hB _, hB' _]
        _ = _ := by simp
    have e2 := hC ⟨n, rfl⟩
    simp only [pow_one] at e2
    calc _ = ‖∑ i ∈ range n, a (n - i) * p i‖ * t ^ n * (r / t) ^ n := by rw [div_pow]; field_simp
      _ ≤ n * (B * B') * (r / t) ^ n := by gcongr
      _ = B * B' * (n * (r / t) ^ n) := by ring
      _ ≤ _ := by gcongr
  have hw : ∀ ξ : ℂ, ξ ≠ 0 → ∃ w, exp (-w) = ξ := fun ξ hξ => ⟨-log ξ, by rw [neg_neg, exp_log hξ]⟩
  set q : ℕ → ℂ := fun j => 1 * (1 * wt z (wt z p) j + (-(z ^ 2 / 4)) * p j) + (-1) * ∑ i ∈ range j, a (j - i) * p i with hq
  have qc : Conv q ρ := conv_add (conv_add (conv_wt (conv_wt hp z) z) hp _ _) hc _ _
  have key := coeff_zero hρ j q qc fun ξ h3 h4 => by
    obtain ⟨w, rfl⟩ := hw ξ h3
    have e1 : g =ᶠ[𝓝 w] fun w => -fn z (wt z p) w := by
      have : IsOpen {w : ℂ | ‖exp (-w)‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [this.mem_nhds h4] with x hx using (h1 x hx).unique (hasDerivAt_fn hp z hx)
    have e2 := (h2 w h4).unique (((hasDerivAt_fn (conv_wt hp z) z h4).neg.congr_deriv (neg_neg _)).congr_of_eventuallyEq e1)
    have e3 : (z ^ 2 / 4 + psum a (exp (-w))) * psum p (exp (-w)) = psum (wt z (wt z p)) (exp (-w)) := by
      have := exp_ne_zero (-(z / 2) * w)
      simp only [fn] at e2
      exact mul_left_cancel₀ this (by linear_combination e2)
    have s1 := ((conv_wt (conv_wt hp z) z).hasSum h4).mul_left 1
    have s2 := (hp.hasSum h4).mul_left (-(z ^ 2 / 4))
    have s3 := (hc.hasSum h4).mul_left (-1)
    have s4 := (((s1.add s2).mul_left 1).add s3).tsum_eq
    rw [← hmul _ h4] at s4
    rw [psum, show (∑' n, q n * exp (-w) ^ n) = _ from (tsum_congr fun n => by simp only [hq]; ring).trans s4]
    linear_combination -e3
  simp only [hq, wt] at key
  rw [den]
  linear_combination key

/-- **The identification.** -/
theorem ident {a : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (ha : Conv a ρ) (a0 : a 0 = 0) {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 ρ)) (h0 : ψ 0 = 1) {z : ℂ}
    (hz : ∀ j, den z (j + 1) ≠ 0) {g : ℂ → ℂ} (h1 : ∀ w, ‖exp (-w)‖ < ρ → HasDerivAt (fun w => exp (-(z / 2) * w) * ψ (exp (-w))) (g w) w)
    (h2 : ∀ w, ‖exp (-w)‖ < ρ → HasDerivAt g ((z ^ 2 / 4 + psum a (exp (-w))) * (exp (-(z / 2) * w) * ψ (exp (-w)))) w) :
    Conv (cc a z) ρ ∧ (∀ ξ, ‖ξ‖ < ρ → psum (cc a z) ξ = ψ ξ) ∧ ∀ s M, 0 < s → s < ρ → (∀ ξ, ‖ξ‖ = s → ‖ψ ξ‖ ≤ M) → ∀ j, ‖cc a z j‖ ≤ M / s ^ j := by
  obtain ⟨p, p1, p2, p3⟩ := taylor hψ
  have hopen : IsOpen {w : ℂ | ‖exp (-w)‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  have e : ∀ w, ‖exp (-w)‖ < ρ → fn z p w = exp (-(z / 2) * w) * ψ (exp (-w)) := fun w hw => by rw [fn, p2 _ hw]
  have r := recursion hρ ha a0 p1 (z := z) (g := g)
    (fun w hw => (h1 w hw).congr_of_eventuallyEq (by filter_upwards [hopen.mem_nhds hw] with x hx using e x hx))
    (fun w hw => by rw [e w hw]; exact h2 w hw)
  have : p = cc a z := by
    funext j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => rw [cc_zero, ← psum_zero p, p2 0 (by simpa using hρ), h0]
      | succ j =>
        refine mul_left_cancel₀ (hz j) ?_
        rw [r, cc_rec (hz j)]
        exact sum_congr rfl fun i hi => by rw [ih i (mem_range.1 hi)]
  subst this
  exact ⟨p1, p2, p3⟩

end ZeroWaves.UL
