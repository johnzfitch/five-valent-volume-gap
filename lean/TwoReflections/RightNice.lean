/-
"Two Reflections at Fixed Common Spin", the high end: integrals over the boundary sphere (`CAP.md`, Section 1).

The variables are `t`, `τ`, `θ`; `size t τ θ = 2 (cosh t cosh τ + sinh t cos θ)`. A function is `Nice d` if it is continuous and at most a constant times `size^d`, locally uniformly
in `t`. The integral `sph` over `ℝ × (0, 2π]` of a function that is `Nice (-1)` converges, can be differentiated in `t`, and kills the derivatives in `τ` and `θ`.
-/
import Mathlib

namespace TwoReflections.Right.Sph

open Real MeasureTheory Set Filter Topology

noncomputable def size (t τ θ : ℝ) : ℝ := 2 * (cosh t * cosh τ + sinh t * cos θ)

theorem cosh_ge (τ : ℝ) : 1 + τ ^ 2 / 2 ≤ cosh τ := by
  have h : cosh τ = 1 + 2 * sinh (τ / 2) ^ 2 := by
    have := cosh_two_mul (τ / 2); rw [show 2 * (τ / 2) = τ by ring] at this
    rw [this, cosh_sq]; ring
  have h2 : |τ / 2| ≤ |sinh (τ / 2)| := by
    rcases le_total 0 (τ / 2) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (sinh_nonneg_iff.2 h0)]; exact self_le_sinh_iff.2 h0
    · rw [abs_of_nonpos h0, abs_of_nonpos (sinh_nonpos_iff.2 h0)]; exact neg_le_neg (sinh_le_self_iff.2 h0)
  have h3 := sq_le_sq.2 h2
  rw [h]; nlinarith

theorem size_ge (t τ θ : ℝ) : 2 * exp (-|t|) * cosh τ ≤ size t τ θ := by
  have hc := one_le_cosh τ
  have h1 : exp (-|t|) = cosh t - |sinh t| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (sinh_nonneg_iff.2 h), cosh_sub_sinh]
    · rw [abs_of_nonpos h, abs_of_nonpos (sinh_nonpos_iff.2 h), neg_neg, ← cosh_add_sinh]; ring
  have h2 : -|sinh t| ≤ sinh t * cos θ := by
    have := abs_mul (sinh t) (cos θ)
    have h4 : |sinh t| * |cos θ| ≤ |sinh t| * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one θ) (abs_nonneg _)
    linarith [neg_abs_le (sinh t * cos θ)]
  have h3 : |sinh t| ≤ |sinh t| * cosh τ := le_mul_of_one_le_right (abs_nonneg _) hc
  rw [h1, size]; nlinarith

theorem size_pos (t τ θ : ℝ) : 0 < size t τ θ := lt_of_lt_of_le (by positivity) (size_ge t τ θ)

theorem size_inv_le {M t : ℝ} (ht : |t| ≤ M) (τ θ : ℝ) : (size t τ θ)⁻¹ ≤ exp M * (1 + τ ^ 2)⁻¹ := by
  have h1 := size_ge t τ θ
  have h2 : exp (-M) * (1 + τ ^ 2) ≤ size t τ θ := by
    have := exp_le_exp.2 (neg_le_neg ht)
    have h3 := cosh_ge τ
    calc exp (-M) * (1 + τ ^ 2) ≤ exp (-|t|) * (2 * cosh τ) := by gcongr; nlinarith
      _ ≤ _ := by linarith
  calc (size t τ θ)⁻¹ ≤ (exp (-M) * (1 + τ ^ 2))⁻¹ := inv_anti₀ (by positivity) h2
    _ = _ := by rw [mul_inv, exp_neg, inv_inv]

theorem continuous_size : Continuous fun x : ℝ × ℝ × ℝ => size x.1 x.2.1 x.2.2 := by
  unfold size; fun_prop

def Nice (d : ℝ) (g : ℝ → ℝ → ℝ → ℂ) : Prop :=
  (Continuous fun x : ℝ × ℝ × ℝ => g x.1 x.2.1 x.2.2) ∧ ∀ M : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ t τ θ, |t| ≤ M → ‖g t τ θ‖ ≤ K * size t τ θ ^ d

theorem Nice.mul {d e : ℝ} {g h : ℝ → ℝ → ℝ → ℂ} (hg : Nice d g) (hh : Nice e h) : Nice (d + e) fun t τ θ => g t τ θ * h t τ θ := by
  refine ⟨hg.1.mul hh.1, fun M => ?_⟩
  obtain ⟨K, hK, h1⟩ := hg.2 M
  obtain ⟨L, hL, h2⟩ := hh.2 M
  refine ⟨K * L, by positivity, fun t τ θ ht => ?_⟩
  have hs := size_pos t τ θ
  rw [norm_mul, rpow_add hs]
  calc _ ≤ (K * size t τ θ ^ d) * (L * size t τ θ ^ e) := by gcongr <;> [exact h1 t τ θ ht; exact h2 t τ θ ht]
    _ = _ := by ring

theorem Nice.add {d : ℝ} {g h : ℝ → ℝ → ℝ → ℂ} (hg : Nice d g) (hh : Nice d h) : Nice d fun t τ θ => g t τ θ + h t τ θ := by
  refine ⟨hg.1.add hh.1, fun M => ?_⟩
  obtain ⟨K, hK, h1⟩ := hg.2 M
  obtain ⟨L, hL, h2⟩ := hh.2 M
  refine ⟨K + L, by positivity, fun t τ θ ht => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (h1 t τ θ ht) (h2 t τ θ ht)

theorem nice_scal {u : ℝ → ℂ} (hu : Continuous u) : Nice 0 fun t _ _ => u t := by
  refine ⟨hu.comp continuous_fst, fun M => ?_⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hu.continuousOn
  exact ⟨|K|, abs_nonneg _, fun t τ θ ht => by rw [rpow_zero, mul_one]; exact (hK t (abs_le.1 ht)).trans (le_abs_self K)⟩

theorem nice_const (c : ℂ) : Nice 0 fun _ _ _ => c := nice_scal continuous_const

theorem Nice.scal {d : ℝ} {g : ℝ → ℝ → ℝ → ℂ} (hg : Nice d g) {u : ℝ → ℂ} (hu : Continuous u) : Nice d fun t τ θ => u t * g t τ θ := by
  simpa using (nice_scal hu).mul hg

theorem Nice.const_mul {d : ℝ} {g : ℝ → ℝ → ℝ → ℂ} (hg : Nice d g) (c : ℂ) : Nice d fun t τ θ => c * g t τ θ := hg.scal continuous_const

theorem Nice.neg {d : ℝ} {g : ℝ → ℝ → ℝ → ℂ} (hg : Nice d g) : Nice d fun t τ θ => -g t τ θ := by simpa using hg.const_mul (-1)

theorem Nice.sub {d : ℝ} {g h : ℝ → ℝ → ℝ → ℂ} (hg : Nice d g) (hh : Nice d h) : Nice d fun t τ θ => g t τ θ - h t τ θ := by
  simpa [sub_eq_add_neg] using hg.add hh.neg

theorem nice_zero (d : ℝ) : Nice d fun _ _ _ => 0 :=
  ⟨continuous_const, fun _ => ⟨0, le_rfl, by simp⟩⟩

theorem Nice.sum {ι : Type*} {s : Finset ι} {d : ℝ} {g : ι → ℝ → ℝ → ℝ → ℂ} (h : ∀ i ∈ s, Nice d (g i)) : Nice d fun t τ θ => ∑ i ∈ s, g i t τ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nice_zero d
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A complex power of `size`. -/
theorem nice_pow (z : ℂ) : Nice z.re fun t τ θ => (size t τ θ : ℂ) ^ z := by
  refine ⟨?_, fun M => ⟨1, zero_le_one, fun t τ θ _ => ?_⟩⟩
  · exact (Complex.continuous_ofReal.comp continuous_size).cpow continuous_const fun x => Complex.ofReal_mem_slitPlane.2 (size_pos _ _ _)
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos (size_pos t τ θ), one_mul]

/-! ### The integral -/

noncomputable def mu : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume.restrict (Ioc 0 (2 * π)))

noncomputable def sph (g : ℝ → ℝ → ℝ → ℂ) (t : ℝ) : ℂ := ∫ x, g t x.1 x.2 ∂mu

theorem integrable_dom : Integrable (fun x : ℝ × ℝ => (1 + x.1 ^ 2)⁻¹) mu := by
  have h := integrable_inv_one_add_sq.mul_prod (ν := volume.restrict (Ioc 0 (2 * π))) (g := fun _ => (1 : ℝ)) (integrable_const 1)
  simpa [mu] using h

theorem Nice.bound {g : ℝ → ℝ → ℝ → ℂ} (hg : Nice (-1) g) (M : ℝ) : ∃ K, 0 ≤ K ∧ ∀ t τ θ, |t| ≤ M → ‖g t τ θ‖ ≤ K * (1 + τ ^ 2)⁻¹ := by
  obtain ⟨K, hK, h⟩ := hg.2 M
  refine ⟨K * exp M, by positivity, fun t τ θ ht => (h t τ θ ht).trans ?_⟩
  rw [rpow_neg_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (size_inv_le ht τ θ) hK

theorem Nice.slice {d : ℝ} {g : ℝ → ℝ → ℝ → ℂ} (hg : Nice d g) (t : ℝ) : Continuous fun x : ℝ × ℝ => g t x.1 x.2 :=
  hg.1.comp (continuous_const.prodMk continuous_id)

theorem Nice.integrable {g : ℝ → ℝ → ℝ → ℂ} (hg : Nice (-1) g) (t : ℝ) : Integrable (fun x : ℝ × ℝ => g t x.1 x.2) mu := by
  obtain ⟨K, -, h⟩ := hg.bound |t|
  exact (integrable_dom.const_mul K).mono' (hg.slice t).aestronglyMeasurable (.of_forall fun x => h t x.1 x.2 le_rfl)

/-- The integral is bounded, with a constant that depends only on the bound of the integrand. -/
theorem norm_sph_le {g : ℝ → ℝ → ℝ → ℂ} {t K : ℝ} (h : ∀ τ θ, ‖g t τ θ‖ ≤ K * (1 + τ ^ 2)⁻¹) : ‖sph g t‖ ≤ K * ∫ x : ℝ × ℝ, (1 + x.1 ^ 2)⁻¹ ∂mu := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (integrable_dom.const_mul K) (.of_forall fun x => h x.1 x.2)

theorem hasDerivAt_sph {g g' : ℝ → ℝ → ℝ → ℂ} (hg : Nice (-1) g) (hg' : Nice (-1) g') (h : ∀ t τ θ, HasDerivAt (fun t => g t τ θ) (g' t τ θ) t) (t : ℝ) :
    HasDerivAt (sph g) (sph g' t) t := by
  obtain ⟨K, -, hK⟩ := hg'.bound (|t| + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => K * (1 + x.1 ^ 2)⁻¹) (Metric.ball_mem_nhds t one_pos)
    (.of_forall fun u => (hg.slice u).aestronglyMeasurable) (hg.integrable t) (hg'.slice t).aestronglyMeasurable (.of_forall fun x u hu => ?_)
    (integrable_dom.const_mul K) (.of_forall fun x u _ => h u x.1 x.2)).2
  refine hK u x.1 x.2 ?_
  have h1 : |u - t| < 1 := by simpa [Real.dist_eq] using hu
  linarith [abs_sub_abs_le_abs_sub u t]

theorem continuous_sph {g : ℝ → ℝ → ℝ → ℂ} (hg : Nice (-1) g) : Continuous (sph g) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨K, -, hK⟩ := hg.bound (|t| + 1)
  refine continuousAt_of_dominated (bound := fun x => K * (1 + x.1 ^ 2)⁻¹) (.of_forall fun u => (hg.slice u).aestronglyMeasurable) ?_ (integrable_dom.const_mul K)
    (.of_forall fun x => (hg.1.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds t one_pos] with u hu
  refine .of_forall fun x => hK u x.1 x.2 ?_
  have h1 : |u - t| < 1 := by simpa [Real.dist_eq] using hu
  linarith [abs_sub_abs_le_abs_sub u t]

theorem sph_theta {g g' : ℝ → ℝ → ℝ → ℂ} (hg' : Nice (-1) g') {t : ℝ} (h : ∀ τ θ, HasDerivAt (fun θ => g t τ θ) (g' t τ θ) θ)
    (hper : ∀ τ, g t τ (2 * π) = g t τ 0) : sph g' t = 0 := by
  rw [sph, mu, integral_prod _ (hg'.integrable t)]
  refine (integral_congr_ae (.of_forall fun τ => ?_)).trans (integral_zero _ _)
  change ∫ θ in Ioc 0 (2 * π), g' t τ θ = 0
  rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h τ θ), hper, sub_self]
  exact ((hg'.slice t).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

theorem sph_tau {g g' : ℝ → ℝ → ℝ → ℂ} (hg : Nice (-1) g) (hg' : Nice (-1) g') {t : ℝ} (h : ∀ τ θ, HasDerivAt (fun τ => g t τ θ) (g' t τ θ) τ) :
    sph g' t = 0 := by
  rw [sph, mu, integral_prod_symm _ (hg'.integrable t)]
  refine (integral_congr_ae (.of_forall fun θ => ?_)).trans (integral_zero _ _)
  change ∫ τ, g' t τ θ = 0
  obtain ⟨K, -, hK⟩ := hg.bound |t|
  obtain ⟨L, -, hL⟩ := hg'.bound |t|
  have h1 : Integrable fun τ => g' t τ θ := (integrable_inv_one_add_sq.const_mul L).mono'
    ((hg'.slice t).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (.of_forall fun τ => hL t τ θ le_rfl)
  have lim : ∀ l : Filter ℝ, Tendsto (fun τ : ℝ => τ ^ 2) l atTop → Tendsto (fun τ => g t τ θ) l (𝓝 0) := fun l hl => by
    refine squeeze_zero_norm (fun τ => hK t τ θ le_rfl) ?_
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left l 1 hl)).const_mul K
  have h2 : Tendsto (fun τ : ℝ => τ ^ 2) atBot atTop := by
    refine ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop).congr fun x => ?_
    simp
  rw [integral_of_hasDerivAt_of_tendsto (fun τ => h τ θ) h1 (lim atBot h2) (lim atTop (tendsto_pow_atTop two_ne_zero)), sub_self]

theorem sph_add {g h : ℝ → ℝ → ℝ → ℂ} (hg : Nice (-1) g) (hh : Nice (-1) h) (t : ℝ) : sph (fun t τ θ => g t τ θ + h t τ θ) t = sph g t + sph h t :=
  integral_add (hg.integrable t) (hh.integrable t)

theorem sph_mul (u : ℝ → ℂ) (g : ℝ → ℝ → ℝ → ℂ) (t : ℝ) : sph (fun t τ θ => u t * g t τ θ) t = u t * sph g t := integral_const_mul _ _

end TwoReflections.Right.Sph
