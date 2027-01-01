/-
"Six Coefficients of One Level" (`six.tex`), Section 2: the Taylor expansion of the phase at `p = 0` in polygamma values at positive arguments.
-/
import SixCoefficients.PolygammaSeries
import PhaseRule.SlopeCore

namespace SixCoefficients.Corr

open ConservedQuantity PhaseRule Filter Topology Asymptotics

/-! ### Even expansions at zero -/

/-- `f(p) = ∑_{h < N} a_h p^(2h) + O(p^(2N))` as `p → 0⁺`. -/
def HasExp (N : ℕ) (f : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  (fun p : ℝ => f p - ∑ h ∈ Finset.range N, a h * p ^ (2 * h)) =O[𝓝[>] 0] fun p => p ^ (2 * N)

variable {N : ℕ} {f g : ℝ → ℝ} {a b : ℕ → ℝ}

lemma HasExp.add (hf : HasExp N f a) (hg : HasExp N g b) : HasExp N (fun p => f p + g p) fun h => a h + b h :=
  (IsBigO.add hf hg).congr_left fun p => by simp only [add_mul, Finset.sum_add_distrib]; ring

lemma HasExp.const_mul (c : ℝ) (hf : HasExp N f a) : HasExp N (fun p => c * f p) fun h => c * a h :=
  (IsBigO.const_mul_left hf c).congr_left fun p => by simp only [mul_assoc, ← Finset.mul_sum]; ring

lemma HasExp.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℕ → ℝ} (hf : ∀ i ∈ s, HasExp N (f i) (a i)) :
    HasExp N (fun p => ∑ i ∈ s, f i p) fun h => ∑ i ∈ s, a i h :=
  (IsBigO.sum hf).congr_left fun p => by
    simp only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]

/-- An even expansion can be integrated. -/
lemma HasExp.integral (hf : HasExp N f a) (hi : ∀ p, IntervalIntegrable f MeasureTheory.volume 0 p) :
    (fun p : ℝ => (∫ x in (0 : ℝ)..p, f x) - ∑ h ∈ Finset.range N, a h / (2 * h + 1) * p ^ (2 * h + 1)) =O[𝓝[>] 0]
      fun p => p ^ (2 * N + 1) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨ε, hε, h1⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hC
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with p hp
  have h2 : ∑ h ∈ Finset.range N, a h / (2 * h + 1) * p ^ (2 * h + 1) = ∫ x in (0 : ℝ)..p, ∑ h ∈ Finset.range N, a h * x ^ (2 * h) := by
    rw [intervalIntegral.integral_finsetSum fun h _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    rw [zero_pow (by omega)]
    ring
  rw [h2, ← intervalIntegral.integral_sub (hi p) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have h3 : ∀ x ∈ Set.uIoc 0 p, ‖f x - ∑ h ∈ Finset.range N, a h * x ^ (2 * h)‖ ≤ C * p ^ (2 * N) := fun x hx => by
    rw [Set.uIoc_of_le hp.1.le] at hx
    have h4 := h1 (show x ∈ Set.Ioo 0 ε from ⟨hx.1, hx.2.trans_lt hp.2⟩)
    have hC0 : 0 ≤ C := by
      by_contra hneg
      have h5 : 0 < ‖x ^ (2 * N)‖ := norm_pos_iff.2 (pow_ne_zero _ hx.1.ne')
      nlinarith [norm_nonneg (f x - ∑ h ∈ Finset.range N, a h * x ^ (2 * h))]
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [Real.norm_of_nonneg (pow_nonneg hx.1.le _)]
    exact pow_le_pow_left₀ hx.1.le hx.2 _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const h3).trans_eq ?_
  rw [sub_zero, abs_of_pos hp.1, Real.norm_of_nonneg (pow_nonneg hp.1.le _)]
  ring

/-! ### The digamma function -/

/-- The derivatives of the complex and of the real digamma function agree on the positive reals. -/
theorem iteratedDeriv_digamma (n : ℕ) : ∀ x : ℝ, 0 < x → iteratedDeriv n Complex.digamma (x : ℂ) = (iteratedDeriv n psi x : ℝ) := by
  induction n with
  | zero => exact fun x hx => by simpa [psi] using PhaseAux.digamma_ofReal hx
  | succ n ih =>
    intro x hx
    have h1 : AnalyticAt ℂ (iteratedDeriv n Complex.digamma) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (PhaseAux.analyticAt_digamma (PhaseAux.ne_neg_of_re_pos (by simpa using hx))).iterated_deriv n
    have h2 := h1.differentiableAt.hasDerivAt.comp_ofReal
    rw [← iteratedDeriv_succ] at h2
    have h3 : (fun y : ℝ => iteratedDeriv n Complex.digamma (y : ℂ)) =ᶠ[𝓝 x] fun y => ((iteratedDeriv n psi y : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds hx] with y hy using ih y hy
    have h4 := h2.congr_of_eventuallyEq h3.symm
    have h5 : HasDerivAt (iteratedDeriv n psi) (iteratedDeriv (n + 1) Complex.digamma x).re x := by
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h4
    rw [iteratedDeriv_succ (f := psi), h5.deriv]
    exact h4.unique (by simpa using h5.ofReal_comp)

lemma re_sum_even (d : ℕ → ℝ) (p c : ℝ) (N : ℕ) : (∑ k ∈ Finset.range (2 * N), (d k : ℂ) * ((p : ℂ) * (c * Complex.I)) ^ k).re =
    ∑ h ∈ Finset.range N, (-1) ^ h * c ^ (2 * h) * d (2 * h) * p ^ (2 * h) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e1 : ((p : ℂ) * (c * Complex.I)) ^ (2 * N) = (((-1) ^ N * c ^ (2 * N) * p ^ (2 * N) : ℝ) : ℂ) := by
      rw [mul_pow, mul_pow, pow_mul Complex.I, Complex.I_sq]
      push_cast
      ring
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_re,
      Complex.add_re, ih, pow_succ, e1, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_re]
    ring

/-- The two digamma functions agree at all real numbers that are not poles. -/
lemma digamma_eq_psi {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) : Complex.digamma x = (psi x : ℝ) := by
  have h1 : HasDerivAt Complex.Gamma (deriv Complex.Gamma x) (x : ℂ) :=
    (Complex.differentiableAt_Gamma _ fun m h => hx m (by exact_mod_cast h)).hasDerivAt
  have h2 := (Real.differentiableAt_Gamma hx).hasDerivAt.ofReal_comp
  have h3 := h1.comp_ofReal
  simp only [Complex.Gamma_ofReal] at h3
  rw [Complex.digamma_def, logDeriv_apply, psi, logDeriv_apply, h3.unique h2, Complex.Gamma_ofReal, Complex.ofReal_div]

/-- The reflection of `ψ` at half-odd numbers. -/
lemma psi_reflect {x : ℝ} {k : ℤ} (hx : 2 * x = 2 * k + 1) : psi (1 - x) = psi x := by
  have h0 : ∀ n : ℤ, x ≠ n := fun n h => by
    rw [h] at hx
    have : 2 * n = 2 * k + 1 := by exact_mod_cast hx
    omega
  have h1 : ∀ n : ℤ, (x : ℂ) ≠ n := fun n h => h0 n (by exact_mod_cast h)
  have h2 := Complex.digamma_one_sub h1
  have h3 : Complex.cos (Real.pi * x) = 0 := Complex.cos_eq_zero_iff.2 ⟨k, by
    have : (2 * x : ℂ) = 2 * k + 1 := by exact_mod_cast hx
    linear_combination (Real.pi / 2 : ℂ) * this⟩
  rw [Complex.cot, h3, zero_div, mul_zero, add_zero, digamma_eq_psi fun m h => h0 (-m) (by push_cast; exact h),
    show (1 - x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    digamma_eq_psi fun m h => h0 (m + 1) (by push_cast; linarith)] at h2
  exact_mod_cast h2

/-- The even Taylor expansion of `Re ψ(x + icp)`. -/
theorem hasExp_digamma (N : ℕ) {x : ℝ} (hx : 0 < x) (c : ℝ) : HasExp N (fun p => (Complex.digamma (x + p * (c * Complex.I))).re)
    fun h => (-1) ^ h * c ^ (2 * h) * iteratedDeriv (2 * h) psi x / (2 * h).factorial := by
  have h1 := (PhaseAux.analyticAt_digamma (PhaseAux.ne_neg_of_re_pos (s := (x : ℂ)) (by simpa using hx))).hasFPowerSeriesAt
  have h2 := h1.isBigO_sub_partialSum_pow (2 * N)
  have h3 : Tendsto (fun p : ℝ => (p : ℂ) * (c * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun p : ℝ => (p : ℂ) * (c * Complex.I) := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have h4 := h2.comp_tendsto h3
  have h5 : (fun p : ℝ => ‖(p : ℂ) * (c * Complex.I)‖ ^ (2 * N)) =O[𝓝[>] 0] fun p : ℝ => p ^ (2 * N) := by
    refine IsBigO.of_bound (|c| ^ (2 * N)) (Eventually.of_forall fun p => ?_)
    simp [mul_pow, mul_comm]
  refine ((IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)).trans h4).trans h5
  rw [one_mul]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [Real.norm_eq_abs]
  congr 1
  simp only [Function.comp, Complex.sub_re]
  congr 1
  rw [FormalMultilinearSeries.partialSum]
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, iteratedDeriv_digamma _ x hx]
  have h6 := re_sum_even (fun k => iteratedDeriv k psi x / k.factorial) p c N
  push_cast at h6
  rw [h6]
  exact Finset.sum_congr rfl fun h _ => by ring

/-! ### The phase -/

/-- The six positive arguments, for the doubled differences `t`. -/
noncomputable def argsOf (t : Fin 3 → ℕ) (R : ℕ) : Multiset ℝ :=
  (Finset.univ.val.map fun i => (1 + ((t i : ℝ) + R) / 2) / 2) + Finset.univ.val.map fun i => (1 + |(t i : ℝ) - R| / 2) / 2

/-- The coefficient `d_h`, for the doubled differences `t`. -/
noncomputable def coeffOf (t : Fin 3 → ℕ) (R h : ℕ) : ℝ :=
  (-1) ^ h * (2 * (iteratedDeriv (2 * h) psi ((R : ℝ) / 2) + iteratedDeriv (2 * h) psi ((R : ℝ) / 2 + 1)) -
    1 / 2 * (1 / 4) ^ h * ((argsOf t R).map (iteratedDeriv (2 * h) psi)).sum) / ((2 * h + 1).factorial * (R : ℝ) ^ (2 * h))

lemma sum_argsOf (t : Fin 3 → ℕ) (R : ℕ) (f : ℝ → ℝ) : ((argsOf t R).map f).sum =
    ∑ i, (f ((1 + ((t i : ℝ) + R) / 2) / 2) + f ((1 + |(t i : ℝ) - R| / 2) / 2)) := by
  rw [argsOf, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map, Finset.sum_add_distrib]
  rfl

lemma hasExp_holo (N : ℕ) (t : Fin 3 → ℕ) {R : ℕ} (hR0 : 0 < R) :
    HasExp N (fun p => (Slope.holo t R p).re) fun h => (2 * h + 1) * (R : ℝ) ^ (2 * h) * coeffOf t R h := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR0
  have h1 := ((hasExp_digamma N (x := (R : ℝ) / 2) (by positivity) 1).add
    (hasExp_digamma N (x := (R : ℝ) / 2 + 1) (by positivity) 1)).const_mul 2
  have h2 := (HasExp.sum Finset.univ fun i _ => (hasExp_digamma N (Slope.args_pos (t i) R).1 (1 / 2)).add
    (hasExp_digamma N (Slope.args_pos (t i) R).2 (1 / 2))).const_mul (-1 / 2)
  have h3 := h1.add h2
  have h5 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  have h6 : ∀ z : ℂ, (1 / 2 * z).re = 1 / 2 * z.re := fun z => by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  have e1 : (((1 / 2 : ℝ) : ℂ) * Complex.I) = Complex.I / 2 := by push_cast; ring
  simp only [e1, Complex.ofReal_one, one_mul] at h3
  unfold HasExp at h3 ⊢
  refine h3.congr_left fun p => ?_
  congr 1
  · simp only [Slope.holo, Complex.sub_re, h5, h6, Complex.re_sum, Complex.add_re]
    ring
  · refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    have hf : ((2 * h + 1).factorial : ℝ) = (2 * h + 1) * (2 * h).factorial := by rw [Nat.factorial_succ]; push_cast; ring
    have hf0 : ((2 * h).factorial : ℝ) ≠ 0 := by positivity
    have e2 : ∀ i, (-1 : ℝ) ^ h * (1 / 2) ^ (2 * h) * iteratedDeriv (2 * h) psi ((1 + ((t i : ℝ) + R) / 2) / 2) / (2 * h).factorial +
        (-1) ^ h * (1 / 2) ^ (2 * h) * iteratedDeriv (2 * h) psi ((1 + |(t i : ℝ) - R| / 2) / 2) / (2 * h).factorial =
        (-1) ^ h * (1 / 4) ^ h / (2 * h).factorial * (iteratedDeriv (2 * h) psi ((1 + ((t i : ℝ) + R) / 2) / 2) +
          iteratedDeriv (2 * h) psi ((1 + |(t i : ℝ) - R| / 2) / 2)) := fun i => by
      rw [pow_mul (1 / 2 : ℝ), show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
      ring
    simp only [e2, ← Finset.mul_sum]
    rw [coeffOf, sum_argsOf, hf, one_pow]
    field_simp
    ring

/-- The expansion `(R / y) φ_r(y / R) = ∑ d_h y^(2h) + O(y^(2N))`. -/
theorem phase_expansion_of (N : ℕ) {t : Fin 3 → ℕ} {D : Fin 3 → ℝ} {R : ℕ} (hR0 : 0 < R)
    (hD : ∀ p : ℝ, 0 < p → phaseDeriv D (R / 2) p = (Slope.holo t R p).re) :
    (fun y : ℝ => R / y * phase D (R / 2) (y / R) - ∑ h ∈ Finset.range N, coeffOf t R h * y ^ (2 * h)) =O[𝓝[>] 0] fun y => y ^ (2 * N) := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR0
  obtain ⟨g, h1, -, h3⟩ := PhaseAux.exists_even_extension D (R / 2)
  have hc : Continuous g := continuous_iff_continuousAt.2 fun x => (h1 x).analyticAt.continuousAt
  have h4 : HasExp N g fun h => (2 * h + 1) * (R : ℝ) ^ (2 * h) * coeffOf t R h := by
    refine IsBigO.congr' (hasExp_holo N t hR0) ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [h3 p (ne_of_gt hp), hD p hp]
  have h5 := h4.integral fun p => hc.intervalIntegrable _ _
  have h6 : Tendsto (fun y : ℝ => y / R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.div_const (R : ℝ)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using div_pos hy hr
  have h7 := (isBigO_refl (fun y : ℝ => R / y) (𝓝[>] 0)).mul (h5.comp_tendsto h6)
  have h8 : (fun y : ℝ => R / y * ((fun p => p ^ (2 * N + 1)) ∘ fun y : ℝ => y / R) y) =O[𝓝[>] 0] fun y : ℝ => y ^ (2 * N) := by
    refine IsBigO.congr' (isBigO_const_mul_self (((R : ℝ) ^ (2 * N))⁻¹) (fun y : ℝ => y ^ (2 * N)) _) ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := ne_of_gt hy
    simp only [Function.comp, div_pow, pow_succ]
    field_simp
  refine IsBigO.congr' (h7.trans h8) ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : y ≠ 0 := ne_of_gt hy
  have h9 : phase D (R / 2) (y / R) = ∫ x in (0 : ℝ)..(y / R), g x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ)] with x hx _ using (h3 x hx).symm
  simp only [Function.comp]
  rw [h9, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  have : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
  rw [div_pow, pow_succ, pow_succ]
  field_simp

end SixCoefficients.Corr
