/-
The corner with two zero traces, part 2: functions of `(y, x)` whose slices have compact support, derivatives under the integral, and the
positive form that is left when the components along finitely many orthonormal functions are removed.
-/
import HalfStrip.CornerEnergy

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology

/-- A continuous function of `(y, x)` that vanishes for `c ≤ y + |x|`. -/
structure Slice (c : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry f)
  zero : ∀ y x, c ≤ y + |x| → f y x = 0

namespace Slice

variable {c : ℝ} {f g : ℝ → ℝ → ℝ}

theorem cont_right (h : Slice c f) (y : ℝ) : Continuous (f y) := h.cont.comp (Continuous.prodMk_right y)

theorem mul_right (h : Slice c f) (hg : Continuous (Function.uncurry g)) : Slice c fun y x => f y x * g y x :=
  ⟨h.cont.mul hg, fun y x hx => by rw [h.zero y x hx, zero_mul]⟩

theorem mul (h : Slice c f) (hg : Slice c g) : Slice c fun y x => f y x * g y x := h.mul_right hg.cont

theorem add (h : Slice c f) (hg : Slice c g) : Slice c fun y x => f y x + g y x :=
  ⟨h.cont.add hg.cont, fun y x hx => by rw [h.zero y x hx, hg.zero y x hx, add_zero]⟩

theorem const_mul (h : Slice c f) (a : ℝ) : Slice c fun y x => a * f y x :=
  ⟨continuous_const.mul h.cont, fun y x hx => by rw [h.zero y x hx, mul_zero]⟩

theorem fn_mul (h : Slice c f) {u : ℝ → ℝ} (hu : Continuous u) : Slice c fun y x => f y x * u x :=
  h.mul_right (g := fun _ x => u x) (hu.comp continuous_snd)

theorem compact (h : Slice c f) (y : ℝ) : HasCompactSupport (f y) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(c - y)) (b := c - y)) fun x hx => ?_
  rw [mem_Icc, ← abs_le]
  by_contra h'
  exact hx (h.zero y x (by linarith [not_le.1 h']))

theorem integrable (h : Slice c f) (y : ℝ) : Integrable (f y) := (h.cont_right y).integrable_of_hasCompactSupport (h.compact y)

theorem continuous_integral (h : Slice c f) : Continuous fun y => ∫ x, f y x := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h1 := continuousOn_integral_of_compact_support (μ := volume) (f := f) (s := Ioi (y₀ - 1)) (k := Icc (-(c - y₀ + 1)) (c - y₀ + 1))
    isCompact_Icc h.cont.continuousOn fun y x hy hx => h.zero y x (by
      rw [mem_Icc, ← abs_le, not_le] at hx
      have : y₀ - 1 < y := hy
      linarith)
  exact h1.continuousAt (Ioi_mem_nhds (by linarith))

theorem integral_zero (h : Slice c f) {y : ℝ} (hy : c ≤ y) : ∫ x, f y x = 0 := by
  have : f y = fun _ => 0 := funext fun x => h.zero y x (by linarith [abs_nonneg x])
  rw [this]; simp

/-- Differentiation under the integral. -/
theorem hasDerivAt (h : Slice c f) (hg : Slice c g) (hd : ∀ y x, HasDerivAt (fun y => f y x) (g y x) y) (y₀ : ℝ) :
    HasDerivAt (fun y => ∫ x, f y x) (∫ x, g y₀ x) y₀ := by
  set K : Set ℝ := Icc (-(c - y₀ + 1)) (c - y₀ + 1) with hK
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := y₀ - 1) (b := y₀ + 1)).prod (isCompact_Icc (a := -(c - y₀ + 1)) (b := c - y₀ + 1))).exists_bound_of_continuousOn
    hg.cont.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g) (bound := K.indicator fun _ => C) (Metric.ball_mem_nhds y₀ one_pos)
    (.of_forall fun y => (h.cont_right y).aestronglyMeasurable) (h.integrable y₀) (hg.cont_right y₀).aestronglyMeasurable
    (.of_forall fun x y hy => ?_) ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) (.of_forall fun x y _ => hd y x)).2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]; exact hC (y, x) ⟨⟨by linarith, by linarith⟩, hx⟩
  · rw [indicator_of_notMem hx, hg.zero y x (by rw [hK, mem_Icc, ← abs_le, not_le] at hx; linarith), norm_zero]

/-- Growth of the slices of a bounded function. -/
theorem integral_sq_le (h : Slice c f) {M γ : ℝ} (hγ : 0 < γ) (hM : ∀ y x, |f y x| ≤ M) (y : ℝ) :
    ∫ x, f y x ^ 2 ≤ 2 * M ^ 2 * Real.exp (γ * c) / γ * Real.exp (-γ * y) := by
  have h2 : Slice c fun y x => f y x ^ 2 := by simpa only [sq] using h.mul h
  rcases le_or_gt c y with hy | hy
  · rw [h2.integral_zero hy]; positivity
  have h3 : ∫ x, f y x ^ 2 ≤ ∫ x, (Icc (-(c - y)) (c - y)).indicator (fun _ => M ^ 2) x := by
    refine integral_mono (h2.integrable y) ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) fun x => ?_
    by_cases hx : x ∈ Icc (-(c - y)) (c - y)
    · rw [indicator_of_mem hx]; simp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y x) 2
    · rw [indicator_of_notMem hx]
      simp only; rw [h.zero y x (by rw [mem_Icc, ← abs_le, not_le] at hx; linarith)]; norm_num
  refine h3.trans ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  have h4 : γ * (c - y) ≤ Real.exp (γ * (c - y)) := by linarith [Real.add_one_le_exp (γ * (c - y))]
  have h5 : Real.exp (γ * (c - y)) = Real.exp (γ * c) * Real.exp (-γ * y) := by rw [← Real.exp_add]; ring_nf
  have h6 : c - y ≤ Real.exp (γ * c) * Real.exp (-γ * y) / γ := by rw [le_div_iff₀ hγ, ← h5]; linarith
  calc (c - y - -(c - y)) * M ^ 2 = 2 * M ^ 2 * (c - y) := by ring
    _ ≤ 2 * M ^ 2 * (Real.exp (γ * c) * Real.exp (-γ * y) / γ) := by gcongr
    _ = _ := by ring

end Slice

/-! ### The form without the bound states -/

section Form

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℝ → ℝ}

/-- The form `∫ f g - ∑ (∫ f u_j) (∫ g u_j)`. -/
noncomputable def pform (u : ι → ℝ → ℝ) (f g : ℝ → ℝ) : ℝ := (∫ x, f x * g x) - ∑ j, (∫ x, f x * u j x) * ∫ x, g x * u j x

theorem integrable_mul_cs {f g : ℝ → ℝ} (hf : Continuous f) (hf' : HasCompactSupport f) (hg : Continuous g) : Integrable fun x => f x * g x :=
  (hf.mul hg).integrable_of_hasCompactSupport hf'.mul_right

theorem pform_nonneg (hu : ∀ j, Continuous (u j)) (ho : ∀ i j, ∫ x, u i x * u j x = if i = j then 1 else 0) {f : ℝ → ℝ}
    (hf : Continuous f) (hf' : HasCompactSupport f) : 0 ≤ pform u f f := by
  have hL : ∀ j, MemLp (u j) 2 := fun j => by
    rw [memLp_two_iff_integrable_sq (hu j).aestronglyMeasurable]
    by_contra h
    have := ho j j
    simp only [← sq] at this
    rw [integral_undef h] at this
    simp at this
  have hi : ∀ i j, Integrable fun x => u i x * u j x := fun i j => (hL i).integrable_mul (hL j)
  have hfu : ∀ j, Integrable fun x => f x * u j x := fun j => integrable_mul_cs hf hf' (hu j)
  have hff := integrable_mul_cs hf hf' hf
  set a : ι → ℝ := fun j => ∫ x, f x * u j x with ha
  have h0 : 0 ≤ ∫ x, (f x - ∑ j, a j * u j x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have e : ∀ x, (f x - ∑ j, a j * u j x) ^ 2 = f x * f x - 2 * (∑ j, a j * (f x * u j x)) + ∑ i, ∑ j, a i * a j * (u i x * u j x) := fun x => by
    have h1 : (∑ j, a j * u j x) ^ 2 = ∑ i, ∑ j, a i * a j * (u i x * u j x) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : f x * ∑ j, a j * u j x = ∑ j, a j * (f x * u j x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    linear_combination h1 - 2 * h2
  have i1 : Integrable fun x => ∑ j, a j * (f x * u j x) := integrable_finsetSum _ fun j _ => (hfu j).const_mul _
  have i2 : ∀ i, Integrable fun x => ∑ j, a i * a j * (u i x * u j x) := fun i => integrable_finsetSum _ fun j _ => (hi i j).const_mul _
  have i3 : Integrable fun x => ∑ i, ∑ j, a i * a j * (u i x * u j x) := integrable_finsetSum _ fun i _ => i2 i
  have i4 : Integrable fun x => f x * f x - 2 * ∑ j, a j * (f x * u j x) := hff.sub (i1.const_mul 2)
  simp_rw [e] at h0
  rw [integral_add i4 i3, integral_sub hff (i1.const_mul 2), integral_const_mul,
    integral_finsetSum _ (fun j _ => (hfu j).const_mul _), integral_finsetSum _ (fun i _ => i2 i)] at h0
  have e2 : ∀ i, ∫ x, ∑ j, a i * a j * (u i x * u j x) = a i * a i := fun i => by
    rw [integral_finsetSum _ (fun j _ => (hi i j).const_mul _)]
    simp_rw [integral_const_mul, ho]
    simp
  simp_rw [e2, integral_const_mul] at h0
  have : pform u f f = (∫ x, f x * f x) - ∑ j, a j * a j := rfl
  rw [this]
  change 0 ≤ (∫ x, f x * f x) - 2 * (∑ j, a j * a j) + ∑ j, a j * a j at h0
  linarith

omit [DecidableEq ι] in
theorem pform_comb (hu : ∀ j, Continuous (u j)) {f g : ℝ → ℝ} (hf : Continuous f) (hf' : HasCompactSupport f) (hg : Continuous g)
    (hg' : HasCompactSupport g) (t : ℝ) :
    pform u (fun x => f x + t * g x) (fun x => f x + t * g x) = pform u g g * (t * t) + 2 * pform u f g * t + pform u f f := by
  have hfu : ∀ j, Integrable fun x => f x * u j x := fun j => integrable_mul_cs hf hf' (hu j)
  have hgu : ∀ j, Integrable fun x => g x * u j x := fun j => integrable_mul_cs hg hg' (hu j)
  have hff := integrable_mul_cs hf hf' hf
  have hfg := integrable_mul_cs hf hf' hg
  have hgg := integrable_mul_cs hg hg' hg
  have e1 : ∀ j, ∫ x, (f x + t * g x) * u j x = (∫ x, f x * u j x) + t * ∫ x, g x * u j x := fun j => by
    rw [← integral_const_mul, ← integral_add (hfu j) ((hgu j).const_mul t)]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have e2 : ∫ x, (f x + t * g x) * (f x + t * g x) = (∫ x, f x * f x) + (2 * t * (∫ x, f x * g x) + t * t * ∫ x, g x * g x) := by
    have i1 : Integrable fun x => 2 * t * (f x * g x) + t * t * (g x * g x) := (hfg.const_mul _).add (hgg.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hfg.const_mul _) (hgg.const_mul _), ← integral_add hff i1]
    exact integral_congr_ae (.of_forall fun x => by ring)
  simp only [pform, e1, e2]
  have e3 : ∑ j, ((∫ x, f x * u j x) + t * ∫ x, g x * u j x) * ((∫ x, f x * u j x) + t * ∫ x, g x * u j x) =
      (∑ j, (∫ x, f x * u j x) * ∫ x, f x * u j x) + (2 * t * (∑ j, (∫ x, f x * u j x) * ∫ x, g x * u j x) +
        t * t * ∑ j, (∫ x, g x * u j x) * ∫ x, g x * u j x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3]; ring

/-- Cauchy-Schwarz for the form. -/
theorem pform_sq_le (hu : ∀ j, Continuous (u j)) (ho : ∀ i j, ∫ x, u i x * u j x = if i = j then 1 else 0) {f g : ℝ → ℝ}
    (hf : Continuous f) (hf' : HasCompactSupport f) (hg : Continuous g) (hg' : HasCompactSupport g) :
    pform u f g ^ 2 ≤ pform u f f * pform u g g := by
  have h := discrim_le_zero (a := pform u g g) (b := 2 * pform u f g) (c := pform u f f) fun t => by
    rw [← pform_comb hu hf hf' hg hg']
    exact pform_nonneg hu ho (hf.add (continuous_const.mul hg)) (hf'.add hg'.mul_left)
  rw [discrim] at h
  linarith

end Form

end HalfStrip.Corner
