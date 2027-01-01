/-
The digamma function off the real axis: `ψ(s) = log s + ∑_k (log (1 + 1 / (s + k)) - 1 / (s + k))` for `Re s > 2`, and the consequence
`Re ψ(x + iy) = log y + o(1)` for every real `x`.
-/
import Mathlib

namespace PhaseRule.PhaseAux

open Complex Filter Topology ComplexConjugate

lemma analyticAt_Gamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) : AnalyticAt ℂ Gamma s := by
  have h1 : AnalyticAt ℂ (fun z => (Gamma z)⁻¹) s := differentiable_one_div_Gamma.analyticAt s
  simpa using h1.fun_inv (inv_ne_zero (Gamma_ne_zero hs))

lemma analyticAt_digamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) : AnalyticAt ℂ digamma s :=
  (analyticAt_Gamma hs).deriv.div (analyticAt_Gamma hs) (Gamma_ne_zero hs)

lemma digamma_conj (s : ℂ) : digamma (conj s) = conj (digamma s) := by
  have h1 : conj ∘ Gamma ∘ conj = Gamma := by
    funext z
    simp [Gamma_conj]
  have h2 : deriv Gamma (conj s) = conj (deriv Gamma s) := by
    have := congrFun (deriv_conj_conj (f := Gamma)) (conj s)
    rw [h1] at this
    simpa using this
  rw [digamma_def, logDeriv_apply, logDeriv_apply, h2, Gamma_conj, map_div₀]

/-! ### The positive reals -/

lemma ne_neg_of_re_pos {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -m := fun h => by
  rw [h] at hs
  simp only [neg_re, natCast_re] at hs
  linarith [m.cast_nonneg (α := ℝ)]

lemma digamma_ofReal {x : ℝ} (hx : 0 < x) : digamma x = (logDeriv Real.Gamma x : ℝ) := by
  have h1 : HasDerivAt Gamma (deriv Gamma x) (x : ℂ) :=
    (differentiableAt_Gamma _ (ne_neg_of_re_pos (by simpa using hx))).hasDerivAt
  have h2 : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma fun m => by have := m.cast_nonneg (α := ℝ); linarith).hasDerivAt
  have h3 : HasDerivAt (fun y : ℝ => Gamma y) (deriv Gamma x) x := h1.comp_ofReal
  have h4 : HasDerivAt (fun y : ℝ => Gamma y) ((deriv Real.Gamma x : ℝ) : ℂ) x := by
    simpa only [Gamma_ofReal] using h2.ofReal_comp
  rw [digamma_def, logDeriv_apply, logDeriv_apply, h3.unique h4, Gamma_ofReal, ofReal_div]

lemma hasDerivAt_log_Gamma {x : ℝ} (hx : 0 < x) : HasDerivAt (Real.log ∘ Real.Gamma) (logDeriv Real.Gamma x) x := by
  have h2 : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma fun m => by have := m.cast_nonneg (α := ℝ); linarith).hasDerivAt
  exact h2.log (Real.Gamma_pos_of_pos hx).ne'

lemma slope_log_Gamma {x : ℝ} (hx : 0 < x) : slope (Real.log ∘ Real.Gamma) x (x + 1) = Real.log x := by
  rw [slope_def_field, Function.comp, Function.comp, Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  ring

lemma psi_le_log {x : ℝ} (hx : 0 < x) : logDeriv Real.Gamma x ≤ Real.log x := by
  rw [← slope_log_Gamma hx]
  exact Real.convexOn_log_Gamma.le_slope_of_hasDerivAt hx (by simp; linarith) (by linarith) (hasDerivAt_log_Gamma hx)

lemma log_le_psi {x : ℝ} (hx : 0 < x) : Real.log x ≤ logDeriv Real.Gamma (x + 1) := by
  rw [← slope_log_Gamma hx]
  exact Real.convexOn_log_Gamma.slope_le_of_hasDerivAt hx (by simp; linarith) (by linarith) (hasDerivAt_log_Gamma (by linarith))

lemma tendsto_psi_sub_log : Tendsto (fun x : ℝ => logDeriv Real.Gamma x - Real.log x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log (1 - x⁻¹)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => 1 - x⁻¹) atTop (𝓝 1) := by simpa using tendsto_inv_atTop_zero.const_sub (1 : ℝ)
    simpa using h2.log one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    have h3 := log_le_psi (sub_pos.2 hx)
    rw [sub_add_cancel] at h3
    have h4 : 1 - x⁻¹ = (x - 1) / x := by field_simp
    rw [h4, Real.log_div (by linarith) (by linarith)]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with x hx
    linarith [psi_le_log hx]

/-! ### The series -/

/-- The terms of the series for `ψ(s) - log s`. -/
noncomputable def term (k : ℕ) (s : ℂ) : ℂ := log (1 + (s + k)⁻¹) - (s + k)⁻¹

/-- The sum of the series. -/
noncomputable def tail (s : ℂ) : ℂ := ∑' k, term k s

lemma norm_inv_add_le {s : ℂ} (hs : 2 < s.re) (k : ℕ) : ‖(s + k)⁻¹‖ ≤ ((k + 2 : ℕ) : ℝ)⁻¹ := by
  have h1 : (k + 2 : ℝ) ≤ ‖s + k‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp only [add_re, natCast_re]
    linarith
  rw [norm_inv]
  push_cast
  gcongr

lemma norm_term_le_sq {s : ℂ} (hs : 2 < s.re) (k : ℕ) : ‖term k s‖ ≤ ‖(s + k)⁻¹‖ ^ 2 := by
  have h1 : ‖(s + k)⁻¹‖ ≤ 1 / 2 := by
    refine (norm_inv_add_le hs k).trans ?_
    rw [one_div]
    push_cast
    gcongr
    linarith [k.cast_nonneg (α := ℝ)]
  refine (norm_log_one_add_sub_self_le (by linarith)).trans ?_
  have h2 : (1 - ‖(s + k)⁻¹‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖(s + k)⁻¹‖)]

lemma norm_term_le {s : ℂ} (hs : 2 < s.re) (k : ℕ) : ‖term k s‖ ≤ (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
  refine (norm_term_le_sq hs k).trans ?_
  rw [← inv_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inv_add_le hs k) 2

lemma summable_bound : Summable fun k : ℕ => (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ :=
  (summable_nat_add_iff 2).2 (Real.summable_nat_pow_inv.2 one_lt_two)

lemma tendsto_tail {ι : Type*} {l : Filter ι} {s : ι → ℂ} (h1 : ∀ᶠ i in l, 2 < (s i).re)
    (h2 : ∀ k : ℕ, Tendsto (fun i => ‖(s i + k)⁻¹‖) l (𝓝 0)) : Tendsto (fun i => tail (s i)) l (𝓝 0) := by
  have h3 := tendsto_tsum_of_dominated_convergence (𝓕 := l) (f := fun i k => term k (s i)) (g := fun _ => 0) summable_bound
    (fun k => squeeze_zero_norm' (h1.mono fun i hi => norm_term_le_sq hi k) (by simpa using (h2 k).pow 2))
    (h1.mono fun i hi k => norm_term_le hi k)
  simpa [tail] using h3

lemma tail_sub {s : ℂ} (hs : 2 < s.re) : tail s = term 0 s + tail (s + 1) := by
  rw [tail, (Summable.of_norm_bounded summable_bound (norm_term_le hs)).tsum_eq_zero_add, tail]
  congr 1
  refine tsum_congr fun k => ?_
  rw [term, term]
  push_cast
  rw [add_assoc, add_comm (1 : ℂ) k]

lemma digamma_step {y : ℝ} (hy : 2 < y) :
    digamma ((y + 1 : ℝ) : ℂ) - log ((y + 1 : ℝ) : ℂ) - tail ((y + 1 : ℝ) : ℂ) = digamma y - log y - tail y := by
  have hy0 : 0 < y := by linarith
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have h1 : log ((y + 1 : ℝ) : ℂ) = log y + log (1 + (y : ℂ)⁻¹) := by
    rw [show y + 1 = y * (1 + y⁻¹) by field_simp, ofReal_mul, log_ofReal_mul hy0, ← ofReal_log hy0.le]
    · push_cast; rfl
    · exact_mod_cast (by positivity : (1 + y⁻¹ : ℝ) ≠ 0)
  rw [h1, tail_sub (by simpa using hy : 2 < (y : ℂ).re), term]
  push_cast
  rw [digamma_apply_add_one _ (ne_neg_of_re_pos (by simpa using hy0)), add_zero]
  ring

lemma digamma_eq_ofReal {x : ℝ} (hx : 2 < x) : digamma x = log x + tail x := by
  have hper : ∀ n : ℕ, digamma ((x + n : ℝ) : ℂ) - log ((x + n : ℝ) : ℂ) - tail ((x + n : ℝ) : ℂ) = digamma x - log x - tail x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← digamma_step (by linarith [n.cast_nonneg (α := ℝ)] : 2 < x + n)]
      push_cast
      ring_nf
  have hx' : Tendsto (fun n : ℕ => x + n) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => digamma ((x + n : ℝ) : ℂ) - log ((x + n : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h2 := (continuous_ofReal.tendsto 0).comp (tendsto_psi_sub_log.comp hx')
    refine (h2.congr fun n => ?_).trans_eq (by simp)
    have h3 : 0 < x + n := by positivity
    rw [digamma_ofReal h3, ← ofReal_log h3.le]
    simp
  have h4 : Tendsto (fun n : ℕ => tail ((x + n : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine tendsto_tail (Eventually.of_forall fun n => ?_) fun k => ?_
    · rw [ofReal_re]; linarith [n.cast_nonneg (α := ℝ)]
    · refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (k : ℝ) hx')).congr fun n => ?_
      rw [Function.comp, show ((x + n : ℝ) : ℂ) + k = ((x + n + k : ℝ) : ℂ) by push_cast; rfl, norm_inv,
        Complex.norm_of_nonneg (by positivity)]
  have h5 := (h1.sub h4).congr hper
  have h6 := tendsto_nhds_unique h5 tendsto_const_nhds
  rw [sub_zero] at h6
  linear_combination -h6

/-- `ψ(s) = log s + ∑_k (log (1 + 1 / (s + k)) - 1 / (s + k))` for `Re s > 2`. -/
theorem digamma_eq_log_add_tail {s : ℂ} (hs : 2 < s.re) : digamma s = log s + tail s := by
  have hU : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const continuous_re
  have hterm : ∀ k : ℕ, DifferentiableOn ℂ (term k) {z : ℂ | 2 < z.re} := fun k z hz => by
    have hz' : 2 < z.re := hz
    have h0 : 0 < (z + k).re := by simp only [add_re, natCast_re]; linarith [k.cast_nonneg (α := ℝ)]
    have h1 : z + k ≠ 0 := fun h => by rw [h] at h0; simp at h0
    have h2 : 1 + (z + k)⁻¹ ∈ slitPlane := by
      left
      rw [add_re, one_re, inv_re]
      have := div_nonneg h0.le (normSq_nonneg (z + k))
      linarith
    have h3 : DifferentiableAt ℂ (fun z : ℂ => (z + k)⁻¹) z := (differentiableAt_id.add_const _).inv h1
    exact (((h3.const_add 1).clog h2).sub h3).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ digamma {z : ℂ | 2 < z.re} := fun z hz =>
    analyticAt_digamma (ne_neg_of_re_pos (by have : 2 < z.re := hz; linarith))
  have hg : AnalyticOnNhd ℂ (fun z => log z + tail z) {z : ℂ | 2 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (DifferentiableOn.add (fun z hz => ?_) ?_) hU
    · have : 2 < z.re := hz
      exact (differentiableAt_log (Or.inl (by linarith))).differentiableWithinAt
    · exact differentiableOn_tsum_of_summable_norm summable_bound hterm hU fun k z hz => norm_term_le hz k
  have h3 : ((3 : ℝ) : ℂ) ∈ {z : ℂ | 2 < z.re} := by simp; norm_num
  refine hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 2).isPreconnected h3 ?_ hs
  have h4 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 3) (𝓝[≠] ((3 : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto 3).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with x hx h using hx (ofReal_injective h)⟩
  refine h4.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (2 : ℝ) < 3))] with x hx using digamma_eq_ofReal hx

/-! ### The growth along vertical lines -/

lemma tendsto_inv_line (x : ℝ) : Tendsto (fun y : ℝ => ((x : ℂ) + y * I)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [norm_inv]
  gcongr
  simpa [abs_of_pos hy] using abs_im_le_norm ((x : ℂ) + y * I)

lemma tendsto_log_line (x : ℝ) : Tendsto (fun y : ℝ => (log ((x : ℂ) + y * I)).re - Real.log y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => 1 / 2 * Real.log (1 + (x * y⁻¹) ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => 1 + (x * y⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_inv_atTop_zero.const_mul x).pow 2).const_add 1
    have h3 := (h2.log one_ne_zero).const_mul (1 / 2)
    rwa [Real.log_one, mul_zero] at h3
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [log_re, norm_add_mul_I, Real.log_sqrt (by positivity), show x ^ 2 + y ^ 2 = y ^ 2 * (1 + (x * y⁻¹) ^ 2) by field_simp; ring,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

lemma tendsto_re_digamma_of_two_lt {x : ℝ} (hx : 2 < x) :
    Tendsto (fun y : ℝ => (digamma ((x : ℂ) + y * I)).re - Real.log y) atTop (𝓝 0) := by
  have hre : ∀ y : ℝ, 2 < ((x : ℂ) + y * I).re := fun y => by simpa using hx
  have h1 : Tendsto (fun y : ℝ => tail ((x : ℂ) + y * I)) atTop (𝓝 0) := by
    refine tendsto_tail (Eventually.of_forall hre) fun k => ?_
    have := (tendsto_inv_line (x + k)).norm
    rw [norm_zero] at this
    refine this.congr fun y => ?_
    push_cast
    ring_nf
  have h2 := (tendsto_log_line x).add ((continuous_re.tendsto 0).comp h1)
  rw [zero_re, add_zero] at h2
  refine h2.congr fun y => ?_
  rw [digamma_eq_log_add_tail (hre y), add_re, Function.comp]
  ring

/-- `Re ψ(x + iy) = log y + o(1)` as `y → ∞`, for every real `x`. -/
theorem tendsto_re_digamma (x : ℝ) : Tendsto (fun y : ℝ => (digamma ((x : ℂ) + y * I)).re - Real.log y) atTop (𝓝 0) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 - x)
  have h1 := tendsto_re_digamma_of_two_lt (show 2 < x + n by linarith)
  have h2 : Tendsto (fun y : ℝ => ∑ k ∈ Finset.range n, ((((x + k : ℝ) : ℂ) + y * I)⁻¹).re) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range n) fun k _ => (continuous_re.tendsto 0).comp (tendsto_inv_line (x + k))
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have h4 : ∀ m : ℕ, (x : ℂ) + y * I ≠ -m := fun m h => by
    have := congrArg im h
    simp at this
    exact hy.ne' this
  have h5 := congrArg re (digamma_apply_add_nat h4 n)
  rw [add_re, re_sum] at h5
  have h6 : ((x + n : ℝ) : ℂ) + y * I = x + y * I + n := by push_cast; ring
  have h7 : ∀ k : ℕ, ((x + k : ℝ) : ℂ) + y * I = x + y * I + k := fun k => by push_cast; ring
  simp only [h6, h7]
  linarith

end PhaseRule.PhaseAux
