/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the functions `e^{-zω/2} ∑ e_j ξ^j`, `ξ = e^{-ω}`: the equation, and holomorphy and bounds in a parameter.
-/
import ZeroWaves.WaveCoeff
import PhaseRule.ConnectionPower

namespace ZeroWaves.Series

open Finset Complex PhaseRule.Connection ZeroWaves.Coeff

theorem conv_of_bound {e : ℕ → ℂ} {C K : ℝ} (hK : 0 < K) (h : ∀ j, ‖e j‖ ≤ C * K ^ j) : Conv e K⁻¹ := fun r h0 hr => ⟨|C|, fun n => by
  have h1 : (K * r) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by have := mul_le_mul_of_nonneg_left hr.le hK.le; rwa [mul_inv_cancel₀ hK.ne'] at this)
  calc ‖e n‖ * r ^ n ≤ C * K ^ n * r ^ n := by gcongr; exact h n
    _ = C * (K * r) ^ n := by rw [mul_pow]; ring
    _ ≤ |C| * 1 := mul_le_mul (le_abs_self C) h1 (by positivity) (abs_nonneg C)
    _ = _ := mul_one _⟩

/-- The multiplication of the coefficients by `z/2 + j`. -/
noncomputable def wt (z : ℂ) (e : ℕ → ℂ) (j : ℕ) : ℂ := (z / 2 + j) * e j

/-- The function with the coefficients `e`. -/
noncomputable def fn (z : ℂ) (e : ℕ → ℂ) (ω : ℂ) : ℂ := exp (-(z / 2) * ω) * psum e (exp (-ω))

theorem psum_wt {e : ℕ → ℂ} {S : ℝ} (h : Conv e S) (z : ℂ) {ξ : ℂ} (hξ : ‖ξ‖ < S) : psum (wt z e) ξ = z / 2 * psum e ξ + ξ * psum (dco e) ξ := by
  have s0 := h.hasSum hξ
  have s1 := h.dco.hasSum hξ
  have t1 := hasSum_shift (b' := fun n => (n : ℂ) * e n) s1 (by simp) (fun n => by rw [dco]; push_cast; ring)
  refine (((s0.mul_left (z / 2)).add t1).congr_fun fun n => ?_).tsum_eq
  rw [wt]; ring

theorem conv_wt {e : ℕ → ℂ} {S : ℝ} (h : Conv e S) (z : ℂ) : Conv (wt z e) S := fun r h0 hr => by
  obtain ⟨B, hB⟩ := h r h0 hr
  obtain ⟨B', hB'⟩ := h.dco r h0 hr
  refine ⟨‖z / 2‖ * B + (r * B' + 0), fun n => ?_⟩
  have hB0 : 0 ≤ B' := (by positivity : 0 ≤ ‖dco e 0‖ * r ^ 0).trans (hB' 0)
  have h1 : ‖(n : ℂ) * e n‖ * r ^ n ≤ r * B' + 0 := by
    cases n with
    | zero => simp; positivity
    | succ n =>
      have := hB' n
      rw [dco] at this
      rw [pow_succ]; push_cast
      nlinarith
  calc ‖wt z e n‖ * r ^ n ≤ (‖z / 2 * e n‖ + ‖(n : ℂ) * e n‖) * r ^ n := by
        gcongr; rw [wt, add_mul]; exact norm_add_le _ _
    _ = ‖z / 2‖ * (‖e n‖ * r ^ n) + ‖(n : ℂ) * e n‖ * r ^ n := by rw [norm_mul]; ring
    _ ≤ _ := by gcongr; exact hB n

theorem hasDerivAt_fn {e : ℕ → ℂ} {S : ℝ} (h : Conv e S) (z : ℂ) {ω : ℂ} (hω : ‖exp (-ω)‖ < S) : HasDerivAt (fn z e) (-fn z (wt z e) ω) ω := by
  have h1 : HasDerivAt (fun ω => exp (-ω)) (-exp (-ω)) ω := by simpa using (hasDerivAt_neg ω).cexp
  have h2 : HasDerivAt (fun ω => exp (-(z / 2) * ω)) (exp (-(z / 2) * ω) * -(z / 2)) ω := by simpa using ((hasDerivAt_id ω).const_mul (-(z / 2))).cexp
  refine (h2.mul ((h.hasDerivAt hω).comp ω h1)).congr_deriv ?_
  rw [fn, psum_wt h z hω]
  simp only [Function.comp]; ring

/-- The product with the series of the potential. -/
theorem psum_mul {a e : ℕ → ℂ} {S : ℝ} (ha : Conv a S) (he : Conv e S) (a0 : a 0 = 0) {ξ : ℂ} (hξ : ‖ξ‖ < S) :
    psum a ξ * psum e ξ = psum (fun j => ∑ i ∈ range j, a (j - i) * e i) ξ := by
  unfold psum
  rw [mul_comm, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (he.summable hξ).norm (ha.summable hξ).norm]
  refine tsum_congr fun n => ?_
  rw [sum_range_succ, sum_mul]
  simp only [Nat.sub_self, a0, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [show ξ ^ n = ξ ^ i * ξ ^ (n - i) by rw [← pow_add]; congr 1; omega]; ring

/-- The equation, with a right side. -/
theorem fn_ode {a e g : ℕ → ℂ} {S : ℝ} (ha : Conv a S) (he : Conv e S) (hg : Conv g S) (a0 : a 0 = 0) (z : ℂ)
    (h : ∀ j, den z j * e j = ∑ i ∈ range j, a (j - i) * e i + g j) {ω : ℂ} (hω : ‖exp (-ω)‖ < S) :
    HasDerivAt (fun ω => -fn z (wt z e) ω) ((z ^ 2 / 4 + psum a (exp (-ω))) * fn z e ω + fn z g ω) ω := by
  refine (hasDerivAt_fn (conv_wt he z) z hω).neg.congr_deriv ?_
  rw [neg_neg, fn, fn, fn, add_mul, mul_left_comm (psum a _), psum_mul ha he a0 hω, ← mul_assoc, mul_comm (z ^ 2 / 4), mul_assoc, ← mul_add, ← mul_add]
  congr 1
  have s0 := (he.hasSum hω).mul_left (z ^ 2 / 4)
  have s2 := hg.hasSum hω
  have s3 := (conv_wt (conv_wt he z) z).hasSum hω
  have s4 := (s3.sub s0).sub s2
  have e1 : (fun j => ∑ i ∈ range j, a (j - i) * e i) = fun j => wt z (wt z e) j - z ^ 2 / 4 * e j - g j := by
    funext j
    rw [← sub_eq_iff_eq_add.2 (h j), wt, wt, den]; ring
  rw [e1]
  have s5 : psum (fun j => wt z (wt z e) j - z ^ 2 / 4 * e j - g j) (exp (-ω)) = _ := (s4.congr_fun fun n => by ring).tsum_eq
  rw [s5]; ring

/-! ### A parameter -/

variable {Ω : Set ℂ} {e : ℂ → ℕ → ℂ} {z : ℂ → ℂ} {C K : ℝ}

theorem psum_param (hΩ : IsOpen Ω) (hd : ∀ j, DifferentiableOn ℂ (fun ζ => e ζ j) Ω) (hb : ∀ ζ ∈ Ω, ∀ j, ‖e ζ j‖ ≤ C * K ^ j) (hK : 0 < K) {ξ : ℂ}
    (hξ : ‖ξ‖ * K < 1) : DifferentiableOn ℂ (fun ζ => psum (e ζ) ξ) Ω := by
  refine differentiableOn_tsum_of_summable_norm (u := fun j => C * (‖ξ‖ * K) ^ j) ((summable_geometric_of_lt_one (by positivity) hξ).mul_left C)
    (fun j => (hd j).mul_const _) hΩ fun j ζ hζ => ?_
  rw [norm_mul, norm_pow]
  calc _ ≤ C * K ^ j * ‖ξ‖ ^ j := by gcongr; exact hb ζ hζ j
    _ = _ := by rw [mul_pow]; ring

theorem fn_param (hΩ : IsOpen Ω) (hz : DifferentiableOn ℂ z Ω) (hd : ∀ j, DifferentiableOn ℂ (fun ζ => e ζ j) Ω) (hb : ∀ ζ ∈ Ω, ∀ j, ‖e ζ j‖ ≤ C * K ^ j)
    (hK : 0 < K) {ω : ℂ} (hω : ‖exp (-ω)‖ * K < 1) : DifferentiableOn ℂ (fun ζ => fn (z ζ) (e ζ) ω) Ω :=
  (((hz.div_const 2).neg.mul_const ω).cexp).mul (psum_param hΩ hd hb hK hω)

/-- The first coefficient is the main part. -/
theorem psum_bound {e : ℕ → ℂ} (hC : 0 ≤ C) (hK : 0 < K) (hb : ∀ j, ‖e j‖ ≤ C * K ^ j) {ξ : ℂ} {d : ℝ} (hd : d < 1) (hξ : ‖ξ‖ * K ≤ d) :
    ‖psum e ξ - e 0‖ ≤ C * K / (1 - d) * ‖ξ‖ := by
  have hlt : ‖ξ‖ < K⁻¹ := by rw [← one_div, lt_div_iff₀ hK]; exact hξ.trans_lt hd
  have hs := (conv_of_bound hK hb).summable hlt
  have hx : ‖ξ‖ * K < 1 := hξ.trans_lt hd
  have hg := (hasSum_geometric_of_lt_one (by positivity) hx).mul_left (C * (‖ξ‖ * K))
  have h1 : psum e ξ - e 0 = ∑' j, e (j + 1) * ξ ^ (j + 1) := by
    unfold psum
    rw [hs.tsum_eq_zero_add]; simp
  rw [h1]
  refine (tsum_of_norm_bounded hg fun j => ?_).trans ?_
  · rw [norm_mul, norm_pow]
    calc _ ≤ C * K ^ (j + 1) * ‖ξ‖ ^ (j + 1) := by gcongr; exact hb _
      _ = _ := by rw [mul_pow]; ring
  · rw [div_mul_eq_mul_div, ← div_eq_mul_inv, show C * (‖ξ‖ * K) = C * K * ‖ξ‖ by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- The weights cost a little of the radius. -/
theorem wt_bound {K K' : ℝ} (hK : 0 < K) (h : K < K') : ∃ D, 0 ≤ D ∧ ∀ (z : ℂ) (e : ℕ → ℂ) (C : ℝ), 0 ≤ C → (∀ j, ‖e j‖ ≤ C * K ^ j) →
    ∀ j, ‖wt z e j‖ ≤ D * (1 + ‖z‖) * C * K' ^ j := by
  have hK' := hK.trans h
  have hx : ‖K / K'‖ < 1 := by rw [Real.norm_of_nonneg (by positivity), div_lt_one hK']; exact h
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hx)
  refine ⟨1 + ∑' j : ℕ, (j : ℝ) ^ 1 * (K / K') ^ j, by positivity, fun z e C hC hb j => ?_⟩
  set T := ∑' j : ℕ, (j : ℝ) ^ 1 * (K / K') ^ j with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun _ => by positivity
  have h1 : (j : ℝ) * K ^ j ≤ T * K' ^ j := by
    have h2 : (j : ℝ) ^ 1 * (K / K') ^ j ≤ T := hs.le_tsum j fun _ _ => by positivity
    rw [pow_one, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h2
    exact h2
  have h2 : ‖z / 2 + j‖ ≤ ‖z‖ + j := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (by simp))
    rw [norm_div]; simp only [RCLike.norm_ofNat]; linarith [norm_nonneg z]
  have h3 : K ^ j ≤ K' ^ j := by gcongr
  rw [wt, norm_mul]
  calc _ ≤ (‖z‖ + j) * (C * K ^ j) := by gcongr; exact hb j
    _ = C * (‖z‖ * K ^ j + j * K ^ j) := by ring
    _ ≤ C * (‖z‖ * K' ^ j + T * K' ^ j) := by gcongr
    _ ≤ C * ((1 + T) * (1 + ‖z‖) * K' ^ j) := by
        gcongr
        have : 0 ≤ T * ‖z‖ * K' ^ j := by positivity
        have : 0 ≤ K' ^ j := by positivity
        nlinarith
    _ = _ := by ring

end ZeroWaves.Series
