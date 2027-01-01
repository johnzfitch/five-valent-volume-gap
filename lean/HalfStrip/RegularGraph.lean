/-
The potential is bounded on bounded strips away from the two corners. For a weight `θ = α(s) - φ(s) ψ(t)` that vanishes near the corners the
operator `h ↦ (θ I h, ℒ(θ I h))` is therefore bounded, and its values are graph limits of test functions (Lemma 4.1 of `patterns.tex`).
-/
import HalfStrip.RegularOps
import HalfStrip.LocalDense

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {m n lam c : ℝ} {closed : Prop}

theorem cosh_one {x : ℝ} (h : Real.cosh x = 1) : x = 0 := by
  by_contra h'; have := Real.one_lt_cosh.2 h'; linarith

theorem continuousAt_potential {p : ℝ × ℝ} (hp : p ∈ closedStrip) (h1 : p ≠ (0, 0)) (h2 : p ≠ (0, Real.pi)) :
    ContinuousAt (potential m n lam c) p := by
  have hc := Real.one_le_cosh p.1
  have e1 : Real.cosh p.1 - Real.cos p.2 ≠ 0 := fun h => by
    have h3 : Real.cosh p.1 = 1 := le_antisymm (by linarith [Real.cos_le_one p.2]) hc
    refine h1 (Prod.ext (cosh_one h3) (Real.injOn_cos hp.2 ⟨le_rfl, Real.pi_pos.le⟩ ?_))
    rw [Real.cos_zero]; linarith
  have e2 : Real.cosh p.1 + Real.cos p.2 ≠ 0 := fun h => by
    have h3 : Real.cosh p.1 = 1 := le_antisymm (by linarith [Real.neg_one_le_cos p.2]) hc
    refine h2 (Prod.ext (cosh_one h3) (Real.injOn_cos hp.2 ⟨Real.pi_pos.le, le_rfl⟩ ?_))
    rw [Real.cos_pi]; linarith
  have c1 : ContinuousAt (fun p : ℝ × ℝ => Real.cosh p.1) p := by fun_prop
  have c2 : ContinuousAt (fun p : ℝ × ℝ => Real.cos p.2) p := by fun_prop
  have c3 : ContinuousAt (fun p : ℝ × ℝ => Real.sinh p.1 * Real.sin p.2 / 2) p := by fun_prop
  unfold potential
  exact c3.mul (((continuousAt_const.add (continuousAt_const.mul (c1.mul c2))).add
    (continuousAt_const.div ((c1.sub c2).pow 2) (pow_ne_zero 2 e1))).add (continuousAt_const.div ((c1.add c2).pow 2) (pow_ne_zero 2 e2)))

/-- The potential is bounded on bounded strips away from the corners. -/
theorem exists_potential_bound (m n lam c S : ℝ) {r : ℝ} (hr : 0 < r) : ∃ C, 0 ≤ C ∧ ∀ p ∈ Icc 0 S ×ˢ Icc 0 Real.pi,
    r ≤ dist p (0, 0) → r ≤ dist p (0, Real.pi) → |potential m n lam c p| ≤ C := by
  have hK : IsCompact ((Icc 0 S ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ∩ {p | r ≤ dist p (0, 0) ∧ r ≤ dist p (0, Real.pi)}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le (f := fun _ => r) (g := fun p : ℝ × ℝ => dist p (0, 0)) (by fun_prop) (by fun_prop)).inter
        (isClosed_le (f := fun _ => r) (g := fun p : ℝ × ℝ => dist p (0, Real.pi)) (by fun_prop) (by fun_prop)))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := potential m n lam c) fun p hp =>
    (continuousAt_potential ⟨hp.1.1.1, hp.1.2⟩ (fun h => by have := hp.2.1; rw [h, dist_self] at this; linarith)
      (fun h => by have := hp.2.2; rw [h, dist_self] at this; linarith)).continuousWithinAt
  exact ⟨|C|, abs_nonneg _, fun p hp h1 h2 => (hC p ⟨hp, h1, h2⟩).trans (le_abs_self _)⟩

theorem box_strip {S : ℝ} {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂volume.restrict (box S Real.pi), P p) :
    ∀ᵐ p ∂volume.restrict strip, p ∈ box S Real.pi → P p :=
  ae_restrict_of_ae ((ae_restrict_iff' (measurableSet_box _ _)).1 h)

/-- The operator `h ↦ (θ I h, 2 K h + V θ I h)`, extended by zero, for bounded `θ` and `V θ`. -/
theorem exists_regular_op {S C D : ℝ} (hS : 0 ≤ S) (hC0 : 0 ≤ C) (hD0 : 0 ≤ D) {θ : ℝ × ℝ → ℝ} (hθ : Measurable θ)
    (hC : ∀ p ∈ box S Real.pi, |θ p| ≤ C) (hD : ∀ p ∈ box S Real.pi, |potential m n lam c p * θ p| ≤ D)
    (K : Lp ℝ 2 (volume.restrict (box S Real.pi)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S Real.pi))) :
    ∃ Ψ : Lp ℝ 2 (volume.restrict (box S Real.pi)) →L[ℝ] H × H, ∀ u : Lp ℝ 2 (volume.restrict (box S Real.pi)),
      (Ψ u).1 =ᵐ[volume.restrict strip] (box S Real.pi).indicator (fun p => θ p * dprim u p) ∧
      (Ψ u).2 =ᵐ[volume.restrict strip] (box S Real.pi).indicator fun p => 2 * K u p + potential m n lam c p * (θ p * dprim u p) := by
  obtain ⟨X, hX⟩ := exists_mul_op hC0 hθ hC
  obtain ⟨W, hW⟩ := exists_mul_op hD0 (by fun_prop) hD
  obtain ⟨I, hI⟩ := exists_dprim_op hS Real.pi_pos.le
  obtain ⟨E, hE⟩ := exists_ext_op S
  refine ⟨(E ∘L (X ∘L I)).prod (E ∘L ((2 : ℝ) • K + W ∘L I)), fun u => ⟨?_, ?_⟩⟩
  · have h1 : ∀ᵐ p ∂volume.restrict (box S Real.pi), X (I u) p = θ p * dprim u p := by
      filter_upwards [hX (I u), hI u] with p h1 h2
      rw [h1, h2]
    filter_upwards [hE (X (I u)), box_strip h1] with p h2 h3
    refine h2.trans ?_
    by_cases h : p ∈ box S Real.pi
    · rw [indicator_of_mem h, indicator_of_mem h, h3 h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  · have h1 : ∀ᵐ p ∂volume.restrict (box S Real.pi), ((2 : ℝ) • K u + W (I u) : Lp ℝ 2 _) p =
        2 * K u p + potential m n lam c p * (θ p * dprim u p) := by
      filter_upwards [Lp.coeFn_add ((2 : ℝ) • K u) (W (I u)), Lp.coeFn_smul (2 : ℝ) (K u), hW (I u), hI u] with p h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, h3, h4, Pi.smul_apply, smul_eq_mul, mul_assoc]
    filter_upwards [hE ((2 : ℝ) • K u + W (I u)), box_strip h1] with p h2 h3
    refine h2.trans ?_
    by_cases h : p ∈ box S Real.pi
    · rw [indicator_of_mem h, indicator_of_mem h, h3 h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- The double primitive of a product of derivatives. -/
theorem dprim_deriv_mul {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hA0 : A 0 = 0) (hB0 : B 0 = 0) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : dprim (fun p => deriv A p.1 * deriv B p.2) (s, t) = A s * B t := by
  have hint : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → f 0 = 0 → ∀ s, 0 ≤ s → ∫ x in Ioc 0 s, deriv f x = f s := fun {f} hf h0 s hs => by
    rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable (by simp) x)
      ((hf.continuous_deriv (by simp)).intervalIntegrable _ _), h0, sub_zero]
  rw [dprim, restrict_box_eq, integral_prod_mul (deriv A) (deriv B), hint hA hA0 _ hs, hint hB hB0 _ ht]

theorem memLp_deriv_mul {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (S T : ℝ) :
    MemLp (fun p : ℝ × ℝ => deriv A p.1 * deriv B p.2) 2 (volume.restrict (box S T)) :=
  memLp_fst_mul (hA.continuous_deriv (by simp)) (h := fun p => deriv B p.2) (by
    obtain ⟨C, -, hC⟩ := exists_bound_snd (hB.continuous_deriv (by simp)) S T
    exact MemLp.of_bound ((hB.continuous_deriv (by simp)).comp continuous_snd).aestronglyMeasurable C
      ((ae_restrict_mem (measurableSet_box _ _)).mono hC))

/-- A test function `A₁(s) B₁(t) - A₂(s) B₂(t)` and its mixed derivative. -/
theorem products_mem {A₁ B₁ A₂ B₂ : ℝ → ℝ} (hA₁ : ContDiff ℝ ∞ A₁) (hB₁ : ContDiff ℝ ∞ B₁) (hA₂ : ContDiff ℝ ∞ A₂) (hB₂ : ContDiff ℝ ∞ B₂)
    (a₁ : A₁ 0 = 0) (b₁ : B₁ 0 = 0) (a₂ : A₂ 0 = 0) (b₂ : B₂ 0 = 0) {S : ℝ} (hS : 0 ≤ S) (s₁ : ∀ s, S ≤ s → A₁ s = 0)
    (s₂ : ∀ s, S ≤ s → A₂ s = 0) (hcore : IsCore closed fun p => A₁ p.1 * B₁ p.2 - A₂ p.1 * B₂ p.2) {k : ℝ × ℝ → ℝ}
    (hk : IntegrableOn k (box S Real.pi))
    (hkd : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 Real.pi, dprim k (s, t) = A₁ s * B₁ t - A₂ s * B₂ t) {q : H × H}
    (h1 : q.1 =ᵐ[volume.restrict strip] (box S Real.pi).indicator fun p => A₁ p.1 * B₁ p.2 - A₂ p.1 * B₂ p.2)
    (h2 : q.2 =ᵐ[volume.restrict strip] (box S Real.pi).indicator fun p =>
      2 * k p + potential m n lam c p * (A₁ p.1 * B₁ p.2 - A₂ p.1 * B₂ p.2)) : q ∈ stripGraph m n lam c closed := by
  have i₁ := (memLp_deriv_mul hA₁ hB₁ S Real.pi).integrable one_le_two
  have i₂ := (memLp_deriv_mul hA₂ hB₂ S Real.pi).integrable one_le_two
  have hke : k =ᵐ[volume.restrict (box S Real.pi)] fun p => deriv A₁ p.1 * deriv B₁ p.2 - deriv A₂ p.1 * deriv B₂ p.2 :=
    ae_eq_of_dprim hS Real.pi_pos.le hk (i₁.sub i₂) fun s hs t ht => by
      rw [hkd s hs t ht, dprim_sub i₁ i₂ hs.2 ht.2, dprim_deriv_mul hA₁ hB₁ a₁ b₁ hs.1 ht.1, dprim_deriv_mul hA₂ hB₂ a₂ b₂ hs.1 ht.1]
  have hd0 : ∀ {A : ℝ → ℝ}, (∀ s, S ≤ s → A s = 0) → ∀ s, S < s → deriv A s = 0 := fun {A} hA s hs => by
    have : A =ᶠ[𝓝 s] fun _ => 0 := (eventually_gt_nhds hs).mono fun y hy => hA y (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, hcore, ?_, ?_⟩)
  · filter_upwards [h1, ae_restrict_mem measurableSet_strip] with p h3 h4
    rw [h3]
    by_cases h : p ∈ box S Real.pi
    · rw [indicator_of_mem h]
    · have h5 : S < p.1 := not_le.1 fun h5 => h ⟨⟨h4.1, h5⟩, h4.2.1, h4.2.2.le⟩
      rw [indicator_of_notMem h, s₁ _ h5.le, s₂ _ h5.le]; ring
  · filter_upwards [h2, box_strip hke, ae_restrict_mem measurableSet_strip] with p h3 h6 h4
    have e1 : ∀ s, deriv (fun t => A₁ s * B₁ t - A₂ s * B₂ t) p.2 = A₁ s * deriv B₁ p.2 - A₂ s * deriv B₂ p.2 := fun s =>
      (((hB₁.differentiable (by simp) _).hasDerivAt.const_mul _).sub ((hB₂.differentiable (by simp) _).hasDerivAt.const_mul _)).deriv
    have e2 : deriv (fun s => A₁ s * deriv B₁ p.2 - A₂ s * deriv B₂ p.2) p.1 =
        deriv A₁ p.1 * deriv B₁ p.2 - deriv A₂ p.1 * deriv B₂ p.2 :=
      (((hA₁.differentiable (by simp) _).hasDerivAt.mul_const _).sub ((hA₂.differentiable (by simp) _).hasDerivAt.mul_const _)).deriv
    rw [h3, stripL]
    simp only [e1, e2]
    by_cases h : p ∈ box S Real.pi
    · rw [indicator_of_mem h, h6 h]
    · have h5 : S < p.1 := not_le.1 fun h5 => h ⟨⟨h4.1, h5⟩, h4.2.1, h4.2.2.le⟩
      rw [indicator_of_notMem h, s₁ _ h5.le, s₂ _ h5.le, hd0 s₁ _ h5, hd0 s₂ _ h5]; ring

/-- A closed subspace of `L²` of a box that contains the products `A'(s) B'(t)` is everything. -/
theorem mem_of_products {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) {K : Submodule ℝ (Lp ℝ 2 (volume.restrict (box S T)))}
    (hcl : IsClosed (K : Set (Lp ℝ 2 (volume.restrict (box S T)))))
    (h : ∀ A B : ℝ → ℝ, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B → A 0 = 0 → B 0 = 0 → ∀ u : Lp ℝ 2 (volume.restrict (box S T)),
      u =ᵐ[volume.restrict (box S T)] (fun p => deriv A p.1 * deriv B p.2) → u ∈ K) (u : Lp ℝ 2 (volume.restrict (box S T))) : u ∈ K := by
  have : CompleteSpace K := hcl.completeSpace_coe
  have hbot : Kᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    refine (Lp.eq_zero_iff_ae_eq_zero).2 (ae_eq_zero_of_products hS hT ((Lp.memLp v).integrable one_le_two) ?_)
    intro δ hδ A B hA hB hA0 hB0
    have hm := memLp_deriv_mul hA hB S T
    have h0 := (Submodule.mem_orthogonal _ _).1 hv _ (h A B hA hB (hA0 0 hδ.le) (hB0 0 hδ.le) (hm.toLp _) hm.coeFn_toLp)
    rw [L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae (hm.coeFn_toLp.mono fun p hp => ?_)
    simp only [hp, RCLike.inner_apply, conj_trivial]; ring
  have htop : K = ⊤ := (Submodule.orthogonal_eq_bot_iff).1 hbot
  exact htop ▸ Submodule.mem_top

/-- Each `h` in `L²` of the box, with `I h = 0` on the wall `t = π` if this wall is closed, gives a graph limit of test functions. -/
theorem regular_op_mem {S : ℝ} (hS : 0 ≤ S) {α φ ψ : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hα0 : ∀ s, S ≤ s → α s = 0) (hφ0 : ∀ s, S ≤ s → φ s = 0)
    (hr : ∃ r > 0, ∀ p ∈ closedStrip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → α p.1 - φ p.1 * ψ p.2 = 0)
    {K : Lp ℝ 2 (volume.restrict (box S Real.pi)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S Real.pi))}
    (hK : ∀ u : Lp ℝ 2 (volume.restrict (box S Real.pi)), ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 Real.pi,
      dprim (K u) (s, t) = (α s - φ s * ψ t) * dprim u (s, t))
    {Ψ : Lp ℝ 2 (volume.restrict (box S Real.pi)) →L[ℝ] H × H} (hΨ : ∀ u : Lp ℝ 2 (volume.restrict (box S Real.pi)),
      (Ψ u).1 =ᵐ[volume.restrict strip] (box S Real.pi).indicator (fun p => (α p.1 - φ p.1 * ψ p.2) * dprim u p) ∧
      (Ψ u).2 =ᵐ[volume.restrict strip] (box S Real.pi).indicator fun p =>
        2 * K u p + potential m n lam c p * ((α p.1 - φ p.1 * ψ p.2) * dprim u p))
    (u : Lp ℝ 2 (volume.restrict (box S Real.pi))) (hu : closed → ∀ s ∈ Icc 0 S, dprim u (s, Real.pi) = 0) :
    Ψ u ∈ stripGraph m n lam c closed := by
  have hpi := Real.pi_pos
  -- the pair of a function whose double primitive is a product
  have key : ∀ A B : ℝ → ℝ, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B → A 0 = 0 → B 0 = 0 → (closed → B Real.pi = 0) →
      ∀ v : Lp ℝ 2 (volume.restrict (box S Real.pi)), (∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 Real.pi, dprim v (s, t) = A s * B t) →
      Ψ v ∈ stripGraph m n lam c closed := fun A B hA hB hA0 hB0 hBc v hv => by
    have e : ∀ s t, α s * A s * B t - φ s * A s * (ψ t * B t) = (α s - φ s * ψ t) * (A s * B t) := fun s t => by ring
    refine products_mem (hα.mul hA) hB (hφ.mul hA) (hψ.mul hB) (by simp [hA0]) hB0 (by simp [hA0]) (by simp [hB0]) hS
      (fun s hs => by simp [hα0 s hs]) (fun s hs => by simp [hφ0 s hs]) ?_ ((Lp.memLp (K v)).integrable one_le_two)
      (fun s hs t ht => by rw [hK v s hs t ht, hv s hs t ht]; exact (e s t).symm) ((hΨ v).1.trans (.of_forall fun p => ?_))
      ((hΨ v).2.trans (.of_forall fun p => ?_))
    · simp only [e]
      refine ⟨?_, ⟨S, fun p _ hp => ?_⟩, ?_, fun t _ => ?_, fun s _ => ?_, fun h s _ => ?_⟩
      · exact ((hα.comp contDiff_fst).sub ((hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd))).mul
          ((hA.comp contDiff_fst).mul (hB.comp contDiff_snd))
      · simp only; rw [hα0 _ hp, hφ0 _ hp]; ring
      · obtain ⟨r, hr0, hr⟩ := hr
        exact ⟨r, hr0, fun p hp h => by simp only; rw [hr p hp h, zero_mul]⟩
      · simp [hA0]
      · simp [hB0]
      · simp [hBc h]
    · by_cases h : p ∈ box S Real.pi
      · rw [indicator_of_mem h, indicator_of_mem h]
        simp only [e]
        rw [← hv p.1 ⟨h.1.1.le, h.1.2⟩ p.2 ⟨h.2.1.le, h.2.2⟩]
      · rw [indicator_of_notMem h, indicator_of_notMem h]
    · by_cases h : p ∈ box S Real.pi
      · rw [indicator_of_mem h, indicator_of_mem h]
        simp only [e]
        rw [← hv p.1 ⟨h.1.1.le, h.1.2⟩ p.2 ⟨h.2.1.le, h.2.2⟩]
      · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hgr : IsClosed (stripGraph m n lam c closed : Set (H × H)) := Submodule.isClosed_topologicalClosure _
  by_cases hc : closed
  · obtain ⟨P, hP⟩ := exists_wall_op S hpi
    have h1 : u ∈ (stripGraph m n lam c closed).comap (Ψ ∘L P).toLinearMap := by
      refine mem_of_products hS hpi.le (hgr.preimage (Ψ ∘L P).continuous) (fun A B hA hB hA0 hB0 v hv => ?_) u
      refine key A (fun t => B t - t / Real.pi * B Real.pi) hA (hB.sub ((contDiff_id.div_const _).mul contDiff_const)) hA0 (by simp [hB0])
        (fun _ => by field_simp; ring) (P v) fun s hs t ht => ?_
      rw [hP v s hs t ht, dprim_congr hv hs.2 ht.2, dprim_congr hv hs.2 le_rfl, dprim_deriv_mul hA hB hA0 hB0 hs.1 ht.1,
        dprim_deriv_mul hA hB hA0 hB0 hs.1 hpi.le]
      ring
    have h2 : P u = u := Lp.ext (ae_eq_of_dprim hS hpi.le ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two)
      fun s hs t ht => by rw [hP u s hs t ht, hu hc s hs, mul_zero, sub_zero])
    have h3 : Ψ (P u) ∈ stripGraph m n lam c closed := h1
    rwa [h2] at h3
  · have h1 : u ∈ (stripGraph m n lam c closed).comap Ψ.toLinearMap := by
      refine mem_of_products hS hpi.le (hgr.preimage Ψ.continuous) (fun A B hA hB hA0 hB0 v hv => ?_) u
      refine key A B hA hB hA0 hB0 (fun h => absurd h hc) v fun s hs t ht => ?_
      rw [dprim_congr hv hs.2 ht.2, dprim_deriv_mul hA hB hA0 hB0 hs.1 ht.1]
    exact h1

end HalfStrip.Corner
