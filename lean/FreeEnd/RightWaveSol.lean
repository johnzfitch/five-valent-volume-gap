/-
"Which Ends of the Strip Are Free?" (`uniform_gap/growth/strip/ends.tex`), Section 3, the right equation: tools for the explicit solutions.
All solutions are integrals over a fixed interval of a smooth function of `(U, t, x)` that solves the equation up to a derivative in `x`.
The initial data of the decaying solutions form a linear space `sol`, so it is enough to find a spanning set of the data.
-/
import FreeEnd.PartsDefs

namespace FreeEnd.RightWave

open MeasureTheory Set intervalIntegral

/-! ### Integrals with a parameter -/

section Param

variable {a b : ℝ}

theorem hasFDerivAt_integral {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : (ℝ × ℝ) × ℝ → G} (hF : ContDiff ℝ 1 F)
    (y : ℝ × ℝ) : HasFDerivAt (fun y => ∫ x in a..b, F (y, x))
      (∫ x in a..b, (fderiv ℝ F (y, x)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) y := by
  have hc : Continuous fun p : (ℝ × ℝ) × ℝ => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) :=
    (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall y 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hc.continuousOn
  have hd : ∀ z x, HasFDerivAt (fun z => F (z, x)) ((fderiv ℝ F (z, x)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) z := fun z x =>
    ((hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp z (hasFDerivAt_prodMk_left z x)
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume) (F := fun y x => F (y, x))
    (F' := fun y x => (fderiv ℝ F (y, x)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) (bound := fun _ => C) (Metric.closedBall_mem_nhds y one_pos)
    (Filter.Eventually.of_forall fun z => ?_) ?_ ?_ ?_ intervalIntegrable_const ?_)
  · exact (hF.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact (hF.continuous.comp (by fun_prop)).intervalIntegrable _ _
  · exact (hc.comp (f := fun x : ℝ => (y, x)) (by fun_prop)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x hx z hz => hC (z, x) ⟨hz, uIoc_subset_uIcc hx⟩
  · exact Filter.Eventually.of_forall fun x _ z _ => hd z x

theorem contDiff_integral (n : ℕ) : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : (ℝ × ℝ) × ℝ → G},
    ContDiff ℝ n F → ContDiff ℝ n fun y => ∫ x in a..b, F (y, x) := by
  induction n with
  | zero =>
    intro G _ _ F hF
    refine contDiff_zero.2 ?_
    exact continuous_parametric_intervalIntegral_of_continuous' (f := fun y x => F (y, x)) hF.continuous a b
  | succ n ih =>
    intro G _ _ F hF
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, ih (F := fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) ?_,
      fun y => hasFDerivAt_integral (hF.of_le (by exact_mod_cast Nat.le_add_left 1 n)) y⟩
    exact (hF.fderiv_right (by exact_mod_cast le_rfl)).clm_comp contDiff_const

/-- The derivative of an integral in one parameter. -/
theorem hasDerivAt_integral {f f' : ℝ → ℝ → ℂ} (hd : ∀ y x, HasDerivAt (fun y => f y x) (f' y x) y)
    (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (hf' : Continuous fun p : ℝ × ℝ => f' p.1 p.2) (y : ℝ) :
    HasDerivAt (fun y => ∫ x in a..b, f y x) (∫ x in a..b, f' y x) y := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall y 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hf'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) (Metric.closedBall_mem_nhds y one_pos)
    (Filter.Eventually.of_forall fun z => ?_) ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · exact (hf.comp (f := fun x : ℝ => (z, x)) (by fun_prop)).aestronglyMeasurable
  · exact (hf.comp (f := fun x : ℝ => (y, x)) (by fun_prop)).intervalIntegrable _ _
  · exact (hf'.comp (f := fun x : ℝ => (y, x)) (by fun_prop)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x hx z hz => hC (z, x) ⟨hz, uIoc_subset_uIcc hx⟩
  · exact Filter.Eventually.of_forall fun x _ z _ => hd z x

end Param

/-! ### The equation -/

theorem isRight_of {lam : ℤ} {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ 2 A) {B B' : ℝ → ℝ → ℝ}
    (h1 : ∀ u t, HasDerivAt (fun x => A (u, x)) (B u t) t) (h2 : ∀ u t, HasDerivAt (fun u => B u t) (B' u t) u)
    (h3 : ∀ u t, 0 ≤ u → t ∈ Icc 0 Real.pi → 4 * B' u t + Real.sin t * (u * Real.cos t + lam) * A (u, t) = 0) : IsRight lam A := by
  refine ⟨hA, fun u t hu ht => ?_⟩
  have : (fun u => deriv (fun x => A (u, x)) t) = fun u => B u t := funext fun u => (h1 u t).deriv
  rw [this, (h2 u t).deriv]
  exact h3 u t hu ht

/-- The mixed derivative of a solution exists. -/
theorem exists_deriv {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ 2 A) : ∃ B B' : ℝ → ℝ → ℝ,
    (∀ u t, HasDerivAt (fun x => A (u, x)) (B u t) t) ∧ ∀ u t, HasDerivAt (fun u => B u t) (B' u t) u := by
  have hB : ContDiff ℝ 1 fun p => fderiv ℝ A p (0, 1) := (hA.fderiv_right (by norm_num)).clm_apply contDiff_const
  refine ⟨fun u t => fderiv ℝ A (u, t) (0, 1), fun u t => fderiv ℝ (fun p => fderiv ℝ A p (0, 1)) (u, t) (1, 0), fun u t => ?_, fun u t => ?_⟩
  · exact ((hA.differentiable two_ne_zero) (u, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
  · exact ((hB.differentiable one_ne_zero) (u, t)).hasFDerivAt.comp_hasDerivAt (f := fun u => (u, t)) u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))

theorem isRight_eq {lam : ℤ} {A : ℝ × ℝ → ℝ} (h : IsRight lam A) {B B' : ℝ → ℝ → ℝ}
    (h1 : ∀ u t, HasDerivAt (fun x => A (u, x)) (B u t) t) (h2 : ∀ u t, HasDerivAt (fun u => B u t) (B' u t) u)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ∈ Icc 0 Real.pi) : 4 * B' u t + Real.sin t * (u * Real.cos t + lam) * A (u, t) = 0 := by
  have := h.2 u t hu ht
  rwa [show (fun u => deriv (fun x => A (u, x)) t) = fun u => B u t from funext fun u => (h1 u t).deriv, (h2 u t).deriv] at this

/-- An integral over a fixed interval solves the equation if the integrand solves it up to a derivative in the variable of integration. -/
theorem isRight_integral {lam : ℤ} {a b : ℝ} {F Ft FUt G : ℝ → ℝ → ℝ → ℂ}
    (hF : ContDiff ℝ 3 fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2) (h1 : ∀ u t x, HasDerivAt (fun s => F u s x) (Ft u t x) t)
    (h2 : ∀ u t x, HasDerivAt (fun v => Ft v t x) (FUt u t x) u)
    (h3 : ∀ u t x, HasDerivAt (G u t) (4 * FUt u t x + Real.sin t * (u * Real.cos t + lam) * F u t x) x)
    (h4 : ∀ u t, G u t b = G u t a) : IsRight lam fun p => (∫ x in a..b, F p.1 p.2 x).re := by
  have e1 : ∀ p : (ℝ × ℝ) × ℝ, Ft p.1.1 p.1.2 p.2 = fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2) p ((0, 1), 0) := by
    rintro ⟨⟨u, t⟩, x⟩
    refine (h1 u t x).unique ?_
    exact ((hF.differentiable three_ne_zero) ((u, t), x)).hasFDerivAt.comp_hasDerivAt (f := fun s => ((u, s), x)) t
      (((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t x))
  have c1 : ContDiff ℝ 2 fun p : (ℝ × ℝ) × ℝ => Ft p.1.1 p.1.2 p.2 := by
    simp_rw [e1]
    exact (hF.fderiv_right (by norm_num)).clm_apply contDiff_const
  have e2 : ∀ p : (ℝ × ℝ) × ℝ, FUt p.1.1 p.1.2 p.2 = fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => Ft p.1.1 p.1.2 p.2) p ((1, 0), 0) := by
    rintro ⟨⟨u, t⟩, x⟩
    refine (h2 u t x).unique ?_
    exact ((c1.differentiable two_ne_zero) ((u, t), x)).hasFDerivAt.comp_hasDerivAt (f := fun s => ((s, t), x)) u
      (((hasDerivAt_id u).prodMk (hasDerivAt_const u t)).prodMk (hasDerivAt_const u x))
  have c2 : Continuous fun p : (ℝ × ℝ) × ℝ => FUt p.1.1 p.1.2 p.2 := by
    simp_rw [e2]
    exact (c1.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have c0 := hF.continuous
  have c1 := c1.continuous
  refine isRight_of (B := fun u t => (∫ x in a..b, Ft u t x).re) (B' := fun u t => (∫ x in a..b, FUt u t x).re) ?_ (fun u t => ?_)
    (fun u t => ?_) (fun u t _ _ => ?_)
  · exact Complex.reCLM.contDiff.comp ((contDiff_integral 3 (F := fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2) hF).of_le (by norm_num))
  · refine Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_integral (f := fun s x => F u s x) (fun s x => h1 u s x) ?_ ?_ t)
    · exact c0.comp (f := fun p : ℝ × ℝ => ((u, p.1), p.2)) (by fun_prop)
    · exact c1.comp (f := fun p : ℝ × ℝ => ((u, p.1), p.2)) (by fun_prop)
  · refine Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_integral (f := fun s x => Ft s t x) (fun s x => h2 s t x) ?_ ?_ u)
    · exact c1.comp (f := fun p : ℝ × ℝ => ((p.1, t), p.2)) (by fun_prop)
    · exact c2.comp (f := fun p : ℝ × ℝ => ((p.1, t), p.2)) (by fun_prop)
  · have i0 : IntervalIntegrable (fun x => F u t x) volume a b :=
      (c0.comp (f := fun x : ℝ => ((u, t), x)) (by fun_prop)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => FUt u t x) volume a b :=
      (c2.comp (f := fun x : ℝ => ((u, t), x)) (by fun_prop)).intervalIntegrable _ _
    have h := integral_eq_sub_of_hasDerivAt (fun x _ => h3 u t x) ((i2.const_mul 4).add (i0.const_mul _))
    rw [h4, sub_self, intervalIntegral.integral_add (i2.const_mul 4) (i0.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    have h' := congrArg Complex.re h
    have e : (Real.sin t * (u * Real.cos t + lam) : ℂ) = ((Real.sin t * (u * Real.cos t + lam) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul] at h'
    simpa using h'

/-! ### The space of the initial data -/

/-- The initial data of the decaying solutions, with the zero trace at `t = 0` if `p` and at `t = π` if `q`. -/
def sol (lam : ℤ) (p q : Prop) : Submodule ℝ (ℝ → ℝ) where
  carrier := {d | ∃ A, IsRight lam A ∧ (p → ∀ U, 0 ≤ U → A (U, 0) = 0) ∧ (q → ∀ U, 0 ≤ U → A (U, Real.pi) = 0) ∧
    (∀ t ∈ Icc 0 Real.pi, A (0, t) = d t) ∧ ∃ C : ℝ, ∀ U, 0 ≤ U → ∀ t ∈ Icc 0 Real.pi, |A (U, t)| ≤ C / √(1 + U)}
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨contDiff_const, fun U t _ _ => by simp⟩, by simp, by simp, by simp, 0, by simp⟩
  add_mem' := by
    rintro d e ⟨A, hA, p1, q1, d1, C, hC⟩ ⟨A', hA', p2, q2, d2, C', hC'⟩
    obtain ⟨B, B', b1, b2⟩ := exists_deriv hA.1
    obtain ⟨D, D', e1, e2⟩ := exists_deriv hA'.1
    refine ⟨fun x => A x + A' x, isRight_of (hA.1.add hA'.1) (fun u t => (b1 u t).add (e1 u t)) (fun u t => (b2 u t).add (e2 u t))
      (fun u t hu ht => ?_), fun h U hU => by simp [p1 h U hU, p2 h U hU], fun h U hU => by simp [q1 h U hU, q2 h U hU],
      fun t ht => by simp [d1 t ht, d2 t ht], C + C', fun U hU t ht => ?_⟩
    · linear_combination isRight_eq hA b1 b2 hu ht + isRight_eq hA' e1 e2 hu ht
    · rw [add_div]
      exact (abs_add_le _ _).trans (add_le_add (hC U hU t ht) (hC' U hU t ht))
  smul_mem' := by
    rintro c d ⟨A, hA, p1, q1, d1, C, hC⟩
    obtain ⟨B, B', b1, b2⟩ := exists_deriv hA.1
    refine ⟨fun x => c * A x, isRight_of (contDiff_const.mul hA.1) (fun u t => (b1 u t).const_mul c) (fun u t => (b2 u t).const_mul c)
      (fun u t hu ht => ?_), fun h U hU => by simp [p1 h U hU], fun h U hU => by simp [q1 h U hU],
      fun t ht => by simp [d1 t ht], |c| * C, fun U hU t ht => ?_⟩
    · linear_combination c * isRight_eq hA b1 b2 hu ht
    · rw [abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hC U hU t ht) (abs_nonneg _)

theorem sol_congr {lam : ℤ} {p q : Prop} {d e : ℝ → ℝ} (hd : d ∈ sol lam p q) (h : ∀ t ∈ Icc 0 Real.pi, d t = e t) : e ∈ sol lam p q := by
  obtain ⟨A, hA, p1, q1, d1, hC⟩ := hd
  exact ⟨A, hA, p1, q1, fun t ht => (d1 t ht).trans (h t ht), hC⟩

/-- The reflection `t → π - t` changes the sign of the shift and exchanges the walls. -/
theorem sol_reflect {lam : ℤ} {p q : Prop} {d : ℝ → ℝ} (hd : d ∈ sol lam p q) : (fun t => d (Real.pi - t)) ∈ sol (-lam) q p := by
  obtain ⟨A, hA, p1, q1, d1, C, hC⟩ := hd
  obtain ⟨B, B', b1, b2⟩ := exists_deriv hA.1
  have hm : ∀ t ∈ Icc 0 Real.pi, Real.pi - t ∈ Icc 0 Real.pi := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun x => A (x.1, Real.pi - x.2), isRight_of (hA.1.comp (by fun_prop)) (B := fun u t => -B u (Real.pi - t))
    (B' := fun u t => -B' u (Real.pi - t)) (fun u t => ?_) (fun u t => (b2 u _).neg) (fun u t hu ht => ?_),
    fun h U hU => by simpa using q1 h U hU, fun h U hU => by simpa using p1 h U hU, fun t ht => d1 _ (hm t ht), C,
    fun U hU t ht => hC U hU _ (hm t ht)⟩
  · simpa [Function.comp_def] using (b1 u (Real.pi - t)).comp t ((hasDerivAt_id t).const_sub Real.pi)
  · have := isRight_eq hA b1 b2 hu (hm t ht)
    rw [Real.sin_pi_sub, Real.cos_pi_sub] at this
    push_cast
    linear_combination -this

/-- If the values of a polynomial with vector coefficients lie in a subspace for all large arguments, so do the coefficients. -/
theorem mem_of_poly {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Submodule ℝ V) (n : ℕ) (x : ℕ → V) (K₀ : ℝ)
    (h : ∀ K, K₀ < K → ∑ i ∈ Finset.range n, K ^ i • x i ∈ S) {i : ℕ} (hi : i < n) : x i ∈ S := by
  by_contra hx
  obtain ⟨f, hf, hS⟩ := Submodule.exists_le_ker_of_notMem hx
  let P : Polynomial ℝ := ∑ i ∈ Finset.range n, Polynomial.monomial i (f (x i))
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ((Set.Ioi_infinite K₀).mono fun K hK => ?_)
    have := hS (h K hK)
    simp only [LinearMap.mem_ker, map_sum, map_smul, smul_eq_mul] at this
    simp only [P, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mem_ofPred_eq]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have := congrArg (fun Q => Polynomial.coeff Q i) hP
  simp [P, Polynomial.coeff_monomial, hi] at this
  exact hf this

end FreeEnd.RightWave
