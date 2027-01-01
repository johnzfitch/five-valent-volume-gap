/-
The cutoff at large `s`. For a square integrable `h` that vanishes near `s = 0`, the pair of `χ F` and `χ (2 h + V F) + 2 χ' F_t`, with the
double primitive `F` of `h`, is in the closed graph: this is clear for products, and both sides are continuous in `h`.
-/
import HalfStrip.TailPot

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal ContDiff

variable {m n lam c : ℝ} {closed : Prop}

/-- The primitive from `0`. -/
noncomputable def prim (α : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, α x

theorem hasDerivAt_prim {α : ℝ → ℝ} (hα : Continuous α) (s : ℝ) : HasDerivAt (prim α) (α s) s :=
  intervalIntegral.integral_hasDerivAt_right (hα.intervalIntegrable _ _) (hα.stronglyMeasurableAtFilter _ _) hα.continuousAt

theorem deriv_prim {α : ℝ → ℝ} (hα : Continuous α) : deriv (prim α) = α := funext fun s => (hasDerivAt_prim hα s).deriv

theorem contDiff_prim {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (prim α) := by
  rw [contDiff_infty_iff_deriv, deriv_prim hα.continuous]
  exact ⟨fun s => (hasDerivAt_prim hα.continuous s).differentiableAt, hα⟩

theorem prim_eq {α : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) : prim α s = ∫ x in Ioc 0 s, α x := intervalIntegral.integral_of_le hs

theorem prim_zero_left {a b : ℝ} (ha : 0 ≤ a) {α : ℝ → ℝ} (hα : IsBump (Ioo a b) α) {s : ℝ} (hs : s ≤ a) : prim α s = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_).trans (by simp)
  refine hα.zero fun h => ?_
  have := hx.2.trans (sup_le ha hs)
  exact absurd h.1 (not_lt.2 this)

/-- The cut-off operators: `χ F`, `χ (2 h + V F)`, `χ' F` and `χ' F_t`. -/
theorem exists_cut_ops (m n lam c : ℝ) {a S : ℝ} (ha : 0 < a) (hS : 0 ≤ S) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h1 : ∀ s, |χ s| ≤ 1)
    {D : ℝ} (hD : 0 ≤ D) (h2 : ∀ s, |deriv χ s| ≤ D) (h3 : ∀ s, S ≤ s → χ s = 0) (h4 : ∀ s, S ≤ s → deriv χ s = 0) :
    ∃ A₁ A₂ A₃ A₄ : H →L[ℝ] H, ∀ u : H, (A₁ u =ᵐ[mu] fun p => χ p.1 * dprim u p) ∧
      (A₂ u =ᵐ[mu] fun p => χ p.1 * (2 * u p + if a ≤ p.1 then potential m n lam c p * dprim u p else 0)) ∧
      (A₃ u =ᵐ[mu] fun p => deriv χ p.1 * dprim u p) ∧ (A₄ u =ᵐ[mu] fun p => deriv χ p.1 * ∫ x in Ioc 0 p.1, u (x, p.2)) := by
  obtain ⟨J, hJ⟩ := exists_sprim hS
  obtain ⟨I, hI⟩ := exists_dprim hS
  have m1 : Measurable χ := hχ.continuous.measurable
  have m2 : Measurable (deriv χ) := (hχ.continuous_deriv (by simp)).measurable
  obtain ⟨M, hM, -⟩ := exists_mul (a := fun p => χ p.1) zero_le_one (m1.comp measurable_fst).aestronglyMeasurable (.of_forall fun p => h1 _)
  obtain ⟨M', hM', -⟩ := exists_mul (a := fun p => deriv χ p.1) hD (m2.comp measurable_fst).aestronglyMeasurable (.of_forall fun p => h2 _)
  obtain ⟨C, hC, hV⟩ := potential_bound m n lam c ha S
  have hms : MeasurableSet (Icc a S ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_Icc.prod .univ
  obtain ⟨W, hW, -⟩ := exists_mul (a := (Icc a S ×ˢ univ).indicator (potential m n lam c)) hC
    ((measurable_potential m n lam c).indicator hms).aestronglyMeasurable (.of_forall fun p => by
      by_cases h : p ∈ (Icc a S ×ˢ univ : Set (ℝ × ℝ))
      · rw [indicator_of_mem h]; exact hV p h.1.1 h.1.2
      · rw [indicator_of_notMem h, abs_zero]; exact hC)
  refine ⟨M.comp I, M.comp ((2 : ℝ) • ContinuousLinearMap.id ℝ H + W.comp I), M'.comp I, M'.comp J, fun u => ⟨?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [hM (I u), hI u] with p e1 e2
    rw [ContinuousLinearMap.comp_apply, e1, e2]
    split_ifs with h
    · rfl
    · rw [h3 _ (not_le.1 h).le]; ring
  · filter_upwards [hM ((2 : ℝ) • u + W (I u)), hI u, hW (I u), Lp.coeFn_add ((2 : ℝ) • u) (W (I u)), Lp.coeFn_smul (2 : ℝ) u]
      with p e1 e2 e3 e4 e5
    have : (M.comp ((2 : ℝ) • ContinuousLinearMap.id ℝ H + W.comp I)) u = M ((2 : ℝ) • u + W (I u)) := rfl
    rw [this, e1, e4, Pi.add_apply, e5, e3, e2, Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt S p.1 with h | h
    · rw [h3 _ h]; ring
    · by_cases h' : a ≤ p.1
      · rw [indicator_of_mem (show p ∈ (Icc a S ×ˢ univ : Set (ℝ × ℝ)) from ⟨⟨h', h.le⟩, trivial⟩)]; simp [h', h.le]
      · rw [indicator_of_notMem (fun h'' : p ∈ (Icc a S ×ˢ univ : Set (ℝ × ℝ)) => h' h''.1.1)]; simp [h']
  · filter_upwards [hM' (I u), hI u] with p e1 e2
    rw [ContinuousLinearMap.comp_apply, e1, e2]
    split_ifs with h
    · rfl
    · rw [h4 _ (not_le.1 h).le]; ring
  · filter_upwards [hM' (J u), hJ u] with p e1 e2
    rw [ContinuousLinearMap.comp_apply, e1, e2]
    split_ifs with h
    · rfl
    · rw [h4 _ (not_le.1 h).le]; ring

/-- The primitives of a product. -/
theorem prod_prims {α β : ℝ → ℝ} {w : H} (hw : w =ᵐ[mu] fun p => α p.1 * β p.2) :
    (∀ᵐ p ∂mu, dprim w p = prim α p.1 * prim β p.2) ∧ ∀ᵐ p ∂mu, ∫ x in Ioc 0 p.1, w (x, p.2) = prim α p.1 * β p.2 := by
  constructor
  · filter_upwards [ae_mem_strip] with p hp
    have hp1 : (0 : ℝ) < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2.1
    rw [dprim_congr (S := p.1) (T := p.2) (ae_mono (box_le_mu _ hp.2.2.le) hw) le_rfl le_rfl, prim_eq hp1.le, prim_eq hp2.le]
    exact setIntegral_prod_mul (μ := volume) (ν := volume) α β _ _
  · have h2 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod nu, w p = α p.1 * β p.2 := by rw [← mu_eq]; exact hw
    have h3 := Measure.measurePreserving_swap (μ := nu) (ν := volume.restrict (Ioi (0 : ℝ))) |>.quasiMeasurePreserving.ae h2
    have h4 := Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ))) (ν := nu) |>.ae (Measure.ae_ae_of_ae_prod h3)
    rw [← mu_eq] at h4
    filter_upwards [h4, ae_mem_strip] with p h5 hp
    have hp1 : (0 : ℝ) < p.1 := hp.1
    rw [prim_eq hp1.le, ← integral_mul_const]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) h5)

/-- On a product the cut-off pair is the pair of `a b` with `a = χ ∫ α`, `b = ∫ β`. -/
theorem cut_prod {a S : ℝ} (ha : 0 < a) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {α β : ℝ → ℝ} (hα : IsBump (Ioo a S) α)
    (hβ : IsBump (Ioo 0 Real.pi) β) {w : H} (hw : w =ᵐ[mu] fun p => α p.1 * β p.2) :
    ∀ᵐ p ∂mu, χ p.1 * (2 * w p + if a ≤ p.1 then potential m n lam c p * dprim w p else 0) +
      2 * (deriv χ p.1 * ∫ x in Ioc 0 p.1, w (x, p.2)) =
        stripL m n lam c (fun p => (χ p.1 * prim α p.1) * prim β p.2) p := by
  obtain ⟨h1, h2⟩ := prod_prims hw
  filter_upwards [h1, h2, hw] with p h1 h2 h3
  have d1 : Differentiable ℝ χ := hχ.differentiable (by simp)
  have d2 : Differentiable ℝ (prim α) := fun s => (hasDerivAt_prim hα.1.continuous s).differentiableAt
  rw [stripL_prod m n lam c (a := fun s => χ s * prim α s) (d1.mul d2)
    (fun s => (hasDerivAt_prim hβ.1.continuous s).differentiableAt), h1, h2, h3, deriv_prim hβ.1.continuous]
  have : deriv (fun s => χ s * prim α s) p.1 = deriv χ p.1 * prim α p.1 + χ p.1 * α p.1 := by
    have := deriv_fun_mul (d1 p.1) (d2 p.1)
    rwa [deriv_prim hα.1.continuous] at this
  rw [this]
  split_ifs with h
  · ring
  · rw [prim_zero_left ha.le hα (not_le.1 h).le]; ring

theorem isCore_prod {a S : ℝ} (ha : 0 < a) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h3 : ∀ s, S ≤ s → χ s = 0) {α β : ℝ → ℝ}
    (hα : IsBump (Ioo a S) α) (hβ : IsBump (Ioo 0 Real.pi) β) (hc : closed → ∫ t in Ioo 0 Real.pi, β t = 0) :
    IsCore closed fun p => (χ p.1 * prim α p.1) * prim β p.2 := by
  have h0 : ∀ s ≤ a, prim α s = 0 := fun s hs => prim_zero_left ha.le hα hs
  refine ⟨((hχ.comp contDiff_fst).mul ((contDiff_prim hα.1).comp contDiff_fst)).mul ((contDiff_prim hβ.1).comp contDiff_snd),
    ⟨S, fun p _ hp => by simp only; rw [h3 _ hp]; ring⟩, ⟨a, ha, fun p _ hp => ?_⟩, fun t _ => ?_, fun s _ => ?_, fun h s _ => ?_⟩
  · have h4 : ∀ q : ℝ, dist p (0, q) < a → p.1 ≤ a := fun q hq => by
      have : |p.1 - 0| ≤ dist p (0, q) := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have := (abs_lt.1 (this.trans_lt hq)).2
      linarith
    simp only; rw [h0 _ (hp.elim (h4 _) (h4 _))]; ring
  · simp only; rw [h0 _ ha.le]; ring
  · simp only [prim, intervalIntegral.integral_same, mul_zero]
  · simp only; rw [prim_eq Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, hc h, mul_zero]

theorem isClosed_stripGraph : IsClosed (stripGraph m n lam c closed : Set (H × H)) := Submodule.isClosed_topologicalClosure _

/-- The cut-off pair is in the closed graph. -/
theorem cut_mem {a S : ℝ} (ha : 0 < a) (hS : a ≤ S) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h1 : ∀ s, |χ s| ≤ 1)
    {D : ℝ} (hD : 0 ≤ D) (h2 : ∀ s, |deriv χ s| ≤ D) (h3 : ∀ s, S ≤ s → χ s = 0) (h4 : ∀ s, S ≤ s → deriv χ s = 0) {h : H}
    (h5 : ∀ᵐ p ∂mu, p.1 ∉ Ioo a S → h p = 0) (h6 : closed → ∀ s ∈ Icc 0 S, dprim h (s, Real.pi) = 0) {q : H × H}
    (hq1 : ∀ᵐ p ∂mu, q.1 p = χ p.1 * dprim h p)
    (hq2 : ∀ᵐ p ∂mu, q.2 p = χ p.1 * (2 * h p + if a ≤ p.1 then potential m n lam c p * dprim h p else 0) +
      2 * (deriv χ p.1 * ∫ x in Ioc 0 p.1, h (x, p.2))) : q ∈ stripGraph m n lam c closed := by
  obtain ⟨A₁, A₂, A₃, A₄, hA⟩ := exists_cut_ops m n lam c ha (ha.le.trans hS) hχ h1 hD h2 h3 h4
  let A : H →L[ℝ] H × H := A₁.prod (A₂ + (2 : ℝ) • A₄)
  have hA2 : ∀ u : H, ∀ᵐ p ∂mu, (A u).2 p = χ p.1 * (2 * u p + if a ≤ p.1 then potential m n lam c p * dprim u p else 0) +
      2 * (deriv χ p.1 * ∫ x in Ioc 0 p.1, u (x, p.2)) := fun u => by
    filter_upwards [(hA u).2.1, (hA u).2.2.2, Lp.coeFn_add (A₂ u) ((2 : ℝ) • A₄ u), Lp.coeFn_smul (2 : ℝ) (A₄ u)] with p e1 e2 e3 e4
    have : (A u).2 = A₂ u + (2 : ℝ) • A₄ u := rfl
    rw [this, e3, Pi.add_apply, e4, Pi.smul_apply, e1, e2, smul_eq_mul]
  have key : h ∈ (stripGraph m n lam c closed).comap (A : H →ₗ[ℝ] H × H) := by
    refine dense_closed ha.le hS (isClosed_stripGraph.preimage A.continuous) (fun α β hα hβ hc w hw => ?_) h5 h6
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, isCore_prod (closed := closed) ha hχ h3 hα hβ hc, ?_, ?_⟩)
    · filter_upwards [(hA w).1, (prod_prims hw).1] with p e1 e2
      have : (A w).1 = A₁ w := rfl
      change (A w).1 p = _
      rw [this, e1, e2]; ring
    · filter_upwards [hA2 w, cut_prod (m := m) (n := n) (lam := lam) (c := c) ha hχ hα hβ hw] with p e1 e2
      exact e1.trans e2
  have : q = A h := Prod.ext (Lp.ext (by filter_upwards [hq1, (hA h).1] with p e1 e2; exact e1.trans e2.symm))
    (Lp.ext (by filter_upwards [hq2, hA2 h] with p e1 e2; exact e1.trans e2.symm))
  rw [this]; exact key

end HalfStrip.Tail
