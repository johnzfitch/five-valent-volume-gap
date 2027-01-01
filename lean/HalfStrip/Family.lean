/-
"The Spectrum on the Half-Strip" (`strip.tex`): Theorems 1.1 and 8.1 for the half-step family, from the results for all patterns.
-/
import HalfStrip.Kernel
import HalfStrip.UniformMap
import HalfStrip.FamilyTest

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology

variable {lam : ℤ} {c : ℝ}

/-! ### Spaces of test functions -/

/-- If the test functions form a linear space, their graph does. -/
theorem mem_span_testGraph {m n lam c : ℝ} {P : (ℝ × ℝ → ℝ) → Prop} (h0 : P fun _ => 0) (ha : ∀ F G, P F → P G → P fun p => F p + G p)
    (hs : ∀ (r : ℝ) F, P F → P fun p => r * F p) (hd : ∀ F, P F → ContDiff ℝ 2 F) {q : H × H} :
    q ∈ Submodule.span ℝ (testGraph m n lam c P) ↔ q ∈ testGraph m n lam c P := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  have hm : ∀ F, ContDiff ℝ 2 F → ∀ p, stripL m n lam c F p = 2 * fderiv ℝ (fun p => fderiv ℝ F p (0, 1)) p (1, 0) + potential m n lam c p * F p :=
    fun F hF p => by rw [← mixed_eq hF p]; rfl
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨_, h0, Lp.coeFn_zero ℝ 2 _, (Lp.coeFn_zero ℝ 2 _).trans (.of_forall fun p => ?_)⟩
    rw [hm _ (hd _ h0)]
    simp
  | add x y _ _ hx hy =>
    obtain ⟨F, h1, h2, h3⟩ := hx
    obtain ⟨G, h4, h5, h6⟩ := hy
    refine ⟨_, ha F G h1 h4, (Lp.coeFn_add x.1 y.1).trans (h2.add h5), (Lp.coeFn_add x.2 y.2).trans ((h3.add h6).trans (.of_forall fun p => ?_))⟩
    have dF := hd F h1
    have dG := hd G h4
    have e1 : (fun p => fderiv ℝ (fun p => F p + G p) p (0, 1)) = fun p => fderiv ℝ F p (0, 1) + fderiv ℝ G p (0, 1) := funext fun p => by
      rw [fderiv_fun_add (dF.differentiable (by norm_num) p) (dG.differentiable (by norm_num) p)]; rfl
    rw [Pi.add_apply, hm _ (dF.add dG), hm F dF, hm G dG, e1, fderiv_fun_add ((contDiff_dt dF).differentiable (by norm_num) p)
      ((contDiff_dt dG).differentiable (by norm_num) p)]
    simp only [add_apply]
    ring
  | smul r x _ hx =>
    obtain ⟨F, h1, h2, h3⟩ := hx
    refine ⟨_, hs r F h1, (Lp.coeFn_smul r x.1).trans (h2.const_smul r), (Lp.coeFn_smul r x.2).trans ((h3.const_smul r).trans (.of_forall fun p => ?_))⟩
    have dF := hd F h1
    have e1 : (fun p => fderiv ℝ (fun p => r * F p) p (0, 1)) = fun p => r * fderiv ℝ F p (0, 1) := funext fun p => by
      rw [fderiv_const_mul (dF.differentiable (by norm_num) p)]; rfl
    change r * stripL m n lam c F p = _
    rw [hm _ (contDiff_const.mul dF), hm F dF, e1, fderiv_const_mul ((contDiff_dt dF).differentiable (by norm_num) p)]
    simp only [smul_apply, smul_eq_mul]
    ring

/-- Min-max over a linear space of test functions. -/
theorem sInf_testGraph {m n lam c : ℝ} {P : (ℝ × ℝ → ℝ) → Prop} (h0 : P fun _ => 0) (ha : ∀ F G, P F → P G → P fun p => F p + G p)
    (hs : ∀ (r : ℝ) F, P F → P fun p => r * F p) (hd : ∀ F, P F → ContDiff ℝ 2 F) (k : ℕ) :
    sInf {x | 0 ≤ x ∧ ∃ W : Submodule ℝ (H × H), (∀ q ∈ W, q ∈ testGraph m n lam c P) ∧ Module.finrank ℝ W = k + 1 ∧
      ∀ q ∈ W, ‖q.2‖ ≤ x * ‖q.1‖} = minMaxValue (Submodule.span ℝ (testGraph m n lam c P)) k := by
  unfold minMaxValue
  simp only [IsConcreteLE.le_iff, mem_span_testGraph h0 ha hs hd]

theorem wide_zero : IsWideCore fun _ => 0 := ⟨contDiff_const, ⟨0, fun _ _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem wide_add (F G : ℝ × ℝ → ℝ) (hF : IsWideCore F) (hG : IsWideCore G) : IsWideCore fun p => F p + G p := by
  obtain ⟨a1, ⟨s, a2⟩, a3, a4⟩ := hF
  obtain ⟨b1, ⟨t, b2⟩, b3, b4⟩ := hG
  exact ⟨a1.add b1, ⟨max s t, fun p hp h => by simp only [a2 p hp ((le_max_left _ _).trans h), b2 p hp ((le_max_right _ _).trans h), add_zero]⟩,
    fun t ht => by simp only [a3 t ht, b3 t ht, add_zero], fun s hs => by simp only [a4 s hs, b4 s hs, add_zero]⟩

theorem wide_smul (r : ℝ) (F : ℝ × ℝ → ℝ) (hF : IsWideCore F) : IsWideCore fun p => r * F p := by
  obtain ⟨a1, ⟨s, a2⟩, a3, a4⟩ := hF
  exact ⟨contDiff_const.mul a1, ⟨s, fun p hp h => by simp only [a2 p hp h, mul_zero]⟩, fun t ht => by simp only [a3 t ht, mul_zero],
    fun s hs => by simp only [a4 s hs, mul_zero]⟩

theorem wide_smooth (F : ℝ × ℝ → ℝ) (hF : IsWideCore F) : ContDiff ℝ 2 F := contDiff_infty.1 hF.1 2

/-! ### The two closures -/

theorem family_cast : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num

theorem not_even_one' : Even 1 = False := eq_false Nat.not_even_one

theorem family_par (hl : Odd lam) : (lam - (1 : ℕ)) % 2 = 0 := by obtain ⟨k, rfl⟩ := hl; push_cast; omega

/-- A `C²` function with bounded support and the two zero traces is in the closed graph. -/
theorem mem_family_of_contDiff (hc : 0 < c) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hs : ∃ s₀, ∀ p ∈ closedStrip, s₀ ≤ p.1 → F p = 0) (h1 : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) (h2 : ∀ s, 0 ≤ s → F (s, 0) = 0)
    {q : H × H} (hq1 : q.1 =ᵐ[volume.restrict strip] F) (hq2 : q.2 =ᵐ[volume.restrict strip] stripL 0 (1 / 2) lam c F) :
    q ∈ stripGraph 0 (1 / 2) lam c False := by
  obtain ⟨p, hp, h3, h4⟩ := inDomain_of_contDiff hF hs h1 h2 lam c
  have : q = p := Prod.ext (Lp.ext (hq1.trans h3.symm)) (Lp.ext (hq2.trans h4.symm))
  rw [this]
  exact half_density hc hp

/-- The two spaces of test functions have the same closure. -/
theorem familyGraph_eq (hc : 0 < c) : familyGraph lam c = stripGraph 0 (1 / 2) lam c False := by
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (stripGraph_isClosed _ _ _ _ _)
    rintro q ⟨F, hF, h1, h2⟩
    exact mem_family_of_contDiff hc (wide_smooth F hF) hF.2.1 hF.2.2.1 hF.2.2.2 h1 h2
  · refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro q ⟨F, ⟨a1, a2, -, a4, a5, -⟩, h1, h2⟩
    exact ⟨F, ⟨a1, a2, a4, a5⟩, h1, h2⟩

theorem familyGraph_eq' (hc : 0 < c) : familyGraph lam c = stripGraph (0 : ℕ) ((1 : ℕ) / 2) lam c (Even 1) := by
  rw [familyGraph_eq hc, family_cast, not_even_one', Nat.cast_zero]

/-! ### Theorem 1.1 -/

theorem family_closable (hc : 0 < c) {g : H} (hg : ((0 : H), g) ∈ familyGraph lam c) : g = 0 := by
  rw [familyGraph_eq hc] at hg
  exact stripGraph_closable _ _ _ _ _ hg

/-- The min-max values over the test functions are the positive singular values. -/
theorem minMax_family (hl : Odd lam) (hc : 0 < c) (k : ℕ) :
    minMaxValue (Submodule.span ℝ (testGraph 0 (1 / 2) lam c IsWideCore)) k = sigma (0 : ℕ) ((1 : ℕ) / 2) lam (Even 1) c k := by
  have hpar := family_par hl
  have hcomp := stripGraph_compactDomain (m := 0) hpar hc
  have h0 : ∀ g, ((0 : H), g) ∈ familyGraph lam c → g = 0 := fun g hg => family_closable hc hg
  have hinf : ¬ FiniteDimensional ℝ (Submodule.span ℝ (testGraph 0 (1 / 2) lam c IsWideCore)) := fun hfin => by
    have h1 : familyGraph lam c = Submodule.span ℝ (testGraph 0 (1 / 2) lam c IsWideCore) :=
      (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
    have h2 := stripGraph_infinite hcomp
    rw [← familyGraph_eq' hc, h1] at h2
    exact h2 inferInstance
  rw [← minMaxValue_closure h0 (exists_finrank_eq_of_not_finite hinf _)]
  change minMaxValue (familyGraph lam c) k = _
  rw [familyGraph_eq' hc]
  have h3 := (minMaxValue_eq (stripGraph_isClosed _ _ _ _ _) (fun g hg => stripGraph_closable _ _ _ _ _ hg) hcomp
    (sigma_isSingularList (m := 0) hpar hc)).2.1 k
  rwa [stripGraph_ker hpar hc, zero_add] at h3

/-! ### Theorem 8.1 -/

theorem family_below (hl : Odd lam) (hc : 0 < c) : ∃ κ > 0, ∀ p ∈ familyGraph lam c, κ * ‖p.1‖ ≤ ‖p.2‖ := by
  rw [familyGraph_eq' hc]
  exact stripGraph_below (family_par hl) hc

theorem exists_family_inverse (hl : Odd lam) (hc : 0 < c) : ∃ R : H →L[ℝ] H, IsGramInverse (familyGraph lam c) R ∧ IsCompactOperator R := by
  obtain ⟨κ, hκ, h1⟩ := family_below hl hc
  obtain ⟨R, hR, -, h2⟩ := exists_isGramInverse (G := familyGraph lam c) (Submodule.isClosed_topologicalClosure _) (C := κ⁻¹) fun p hp => by
    rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]; exact h1 p hp
  refine ⟨R, hR, h2 ?_⟩
  rw [familyGraph_eq' hc]
  exact stripGraph_compactDomain (family_par hl) hc

theorem gramInverse_nonneg {G : Submodule ℝ (H × H)} {R : H →L[ℝ] H} (hR : IsGramInverse G R) (h : H) : 0 ≤ inner ℝ (R h) h := by
  obtain ⟨g, hg, h1⟩ := hR h
  rw [← h1 _ hg]
  exact real_inner_self_nonneg

/-- The functions of the domain are dense in `L²`. -/
theorem family_dense (lam c : ℝ) {h : H} (hh : ∀ p ∈ familyGraph lam c, inner ℝ p.1 h = 0) : h = 0 := by
  have h1 : ∀ φ : ℝ × ℝ → ℝ, Op.IsInner φ → ∫ p in strip, φ p * h p = 0 := fun φ hφ => by
    have h2 : ((Op.inner_memLp hφ).toLp φ, (Op.stripL_inner 0 (1 / 2) lam c hφ).toLp _) ∈ familyGraph lam c := by
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, ?_, (Op.inner_memLp hφ).coeFn_toLp, (Op.stripL_inner _ _ _ _ hφ).coeFn_toLp⟩)
      obtain ⟨a1, a2, -, a4, a5, -⟩ := hφ.core False
      exact ⟨a1, a2, a4, a5⟩
    have h3 := hh _ h2
    rw [L2.inner_def] at h3
    rw [← h3]
    refine integral_congr_ae ?_
    filter_upwards [(Op.inner_memLp hφ).coeFn_toLp] with p hp
    rw [hp]; simp [mul_comm]
  have hloc : LocallyIntegrableOn (fun p => h p) strip volume := fun p hp => by
    have := (Lp.memLp h).locallyIntegrable (by norm_num) p
    obtain ⟨u, hu, hi⟩ := this
    refine ⟨u ∩ strip, inter_mem (mem_nhdsWithin_of_mem_nhds hu) self_mem_nhdsWithin, ?_⟩
    rw [IntegrableOn, Measure.restrict_restrict' Corner.measurableSet_strip] at hi
    exact hi
  have h2 : ∀ᵐ p ∂volume, p ∈ strip → h p = 0 := by
    refine Op.isOpen_strip.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ h3 h4 h5 => ?_
    have h6 := h1 φ ⟨h3, h4, h5⟩
    rw [← h6]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_).symm
    rw [(⟨h3, h4, h5⟩ : Op.IsInner φ).zero hp, zero_smul]
  have h3 : (h : ℝ × ℝ → ℝ) =ᵐ[volume.restrict strip] fun _ => 0 := (ae_restrict_iff' Corner.measurableSet_strip).2 h2
  exact Lp.ext (h3.trans (Lp.coeFn_zero ℝ 2 _).symm)

open Classical in
/-- `R_a` for a grid. -/
noncomputable def gridInverse (S : ℕ) (o : Fin 4 → ℕ) : H →L[ℝ] H := if h : ∃ R, IsGramInverse (finiteSub S o) R then h.choose else 0

open Classical in
/-- `R(c)`. -/
noncomputable def familyInverse (lam c : ℝ) : H →L[ℝ] H := if h : ∃ R, IsGramInverse (familyGraph lam c) R then h.choose else 0

theorem familyInverse_spec (hl : Odd lam) (hc : 0 < c) : IsGramInverse (familyGraph lam c) (familyInverse lam c) := by
  have h : ∃ R, IsGramInverse (familyGraph lam c) R := ⟨_, (exists_family_inverse hl hc).choose_spec.1⟩
  rw [familyInverse, dite_eq_left h]
  exact h.choose_spec

theorem gridInverse_spec {S : ℕ} {o : Fin 4 → ℕ} {κ : ℝ} (hκ : 0 < κ) (h1 : ∀ p ∈ finiteSub S o, κ * ‖p.1‖ ≤ ‖p.2‖) :
    IsGramInverse (finiteSub S o) (gridInverse S o) := by
  have h : ∃ R, IsGramInverse (finiteSub S o) R := by
    obtain ⟨R, hR, -⟩ := exists_isGramInverse (finiteSub S o).closed_of_finiteDimensional (C := κ⁻¹) fun p hp => by
      rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]; exact h1 p hp
    exact ⟨R, hR⟩
  rw [gridInverse, dite_eq_left h]
  exact h.choose_spec

/-- `R_a → R(c)` in operator norm along a sequence of grids. -/
theorem gridInverse_tendsto (hl : Odd lam) (hc : 0 < c) {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ} (h : Grids 0 1 lam c S o) :
    Tendsto (fun k => gridInverse (S k) (o k)) atTop (𝓝 (familyInverse lam c)) := by
  obtain ⟨κ, hκ, a₀, hb⟩ := finite_below 1 lam (c₀ := c / 2) (c₁ := 2 * c) (half_pos hc)
  have hwin : ∀ᶠ k in atTop, HalfStrip.ratio (S k) (o k 0) (o k 1) ∈ Icc (c / 2) (2 * c) :=
    h.ratio (Icc_mem_nhds (half_lt_self hc) (lt_two_mul_self hc))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hwin.and (h.large.eventually_ge_atTop a₀))
  have hs : StrictMono fun k => k + N := fun a b hab => Nat.add_lt_add_right hab N
  rw [← tendsto_add_atTop_iff_nat N]
  have h1 : ∀ k, ∀ p ∈ finiteSub (S (k + N)) (o (k + N)), κ * ‖p.1‖ ≤ ‖p.2‖ := fun k =>
    hb _ _ (h.family _) (hN _ (Nat.le_add_left N k)).2 (hN _ (Nat.le_add_left N k)).1
  have h2 := graphConverges (family_par hl) hc (h.comp hs)
  rw [← familyGraph_eq' hc] at h2
  exact (h2.tendsto_gramInverse (C := κ⁻¹) (fun k p hp => by
    rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]; exact h1 k p hp) (fun k => gridInverse_spec hκ (h1 k)) (familyInverse_spec hl hc)).2

end HalfStrip
