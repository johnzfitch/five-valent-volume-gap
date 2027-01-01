/-
Convergence of the inverse squares in operator norm for the patterns without a kernel. This is Corollary 22.2 of "The Square-Root Law"
(`uniform_gap/square_root_law/square_root_law.tex`). `HalfStrip.family_norm_convergence` is the case `m = 0`, `n = 1/2`.
-/
import HalfStrip.Main
import FreeEnd.NullityGrid
import HalfStrip.UniformMap

namespace FixedDifferences

open HalfStrip VolumeGap Set Filter Topology MeasureTheory

variable {m dn : ℕ} {lam : ℤ} {c : ℝ}

/-! ### The patterns without a kernel -/

/-- The patterns of Corollary 22.2: `m = 0`, or the common spin is integral and the first two outer spins are integral and the last two half-odd. All
spins are doubled. -/
def NoKernel (m dn : ℕ) (lam : ℤ) : Prop :=
  m = 0 ∨ ∃ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ ∧ Even S ∧ Even o₂ ∧ Even o₃ ∧ Odd o₄ ∧ Odd o₅

/-- The residues of the outer spins belong to the pattern. -/
theorem mixed_of_pattern {x y z w x' y' z' w' : ℕ} (h : HasPattern m dn lam x y z w) (h' : HasPattern m dn lam x' y' z' w')
    (hx : Even x) (hy : Even y) (hz : Odd z) (hw : Odd w) : Even (x' + y') ∧ Even (z' + w') ∧ (x' + z') % 2 = 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rw [Nat.even_iff] at hx hy
  rw [Nat.odd_iff] at hz hw
  rw [Nat.even_iff, Nat.even_iff]
  have a1 := abs_cases ((x : ℤ) - y)
  have a2 := abs_cases ((z : ℤ) - w)
  have a3 := abs_cases ((x' : ℤ) - y')
  have a4 := abs_cases ((z' : ℤ) - w')
  omega

/-- The finite operators of these patterns are injective. -/
theorem finiteSub_ker_zero (h : NoKernel m dn lam) {S : ℕ} {o : Fin 4 → ℕ} (hf : IsFamily m dn lam S (o 0) (o 1) (o 2) (o 3)) :
    Module.finrank ℝ (graphKer (finiteSub S o)) = 0 := by
  rcases h with rfl | ⟨S', x, y, z, w, hf', hS, hx, hy, hz, hw⟩
  · exact finiteSub_ker hf
  · obtain ⟨h1, h2, h3⟩ := mixed_of_pattern hf'.2.2 hf.2.2 hx hy hz hw
    have hS2 : Even S := by
      have h4 := hf.2.1
      rw [Nat.even_iff] at h1 h2 ⊢
      omega
    rw [(Op.finite_isImage S (o 0) (o 1) (o 2) (o 3)).finrank_ker (mul_pos two_pos (Op.pairSum_pos _ _))]
    exact FreeEnd.Nullity.gridKer_mixed (c := ⟨S, o 0, o 1, o 2, o 3⟩) hS2 h1 h2 h3

/-- The strip operator of these patterns is injective. -/
theorem stripGraph_ker_zero (h : NoKernel m dn lam) (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) :
    graphKer (stripGraph m (dn / 2) lam c (Even dn)) = ⊥ := by
  refine graphKer_eq_bot (stripGraph_compactDomain hpar hc) ?_
  obtain ⟨S, o, hg⟩ := exists_grids m dn lam hpar hc
  obtain ⟨k, hk⟩ := (hg.limits hpar hc).1.exists
  rw [← hk, finiteSub_ker_zero h (hg.family k)]

/-- The strip operator of these patterns is bounded below in norm. -/
theorem stripGraph_below_zero (h : NoKernel m dn lam) (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) :
    ∃ κ > 0, ∀ p ∈ stripGraph m (dn / 2) lam c (Even dn), κ * ‖p.1‖ ≤ ‖p.2‖ := by
  obtain ⟨κ, hκ, h1⟩ := exists_norm_snd_ge (stripGraph_isClosed _ _ _ _ _) (stripGraph_compactDomain (m := m) hpar hc)
  refine ⟨κ, hκ, fun p hp => h1 p hp fun k hk => ?_⟩
  rw [stripGraph_ker_zero h hpar hc, Submodule.mem_bot] at hk
  rw [hk, inner_zero_left]

/-- The finite operators of these patterns have a common lower bound. -/
theorem finite_below_zero (h : NoKernel m dn lam) {c₀ c₁ : ℝ} (h0 : 0 < c₀) : ∃ κ > 0, ∃ a₀ : ℝ, ∀ (S : ℕ) (o : Fin 4 → ℕ),
    IsFamily m dn lam S (o 0) (o 1) (o 2) (o 3) → a₀ ≤ pairSum (o 0) (o 1) → ratio S (o 0) (o 1) ∈ Icc c₀ c₁ →
      ∀ p ∈ finiteSub S o, κ * ‖p.1‖ ≤ ‖p.2‖ := by
  obtain ⟨κ, hκ, a₀, hgap⟩ := finite_gap m dn lam (c₁ := c₁) h0 0
  refine ⟨κ, hκ, a₀, fun S o hf ha hr p hp => ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hW : ∃ W : Submodule ℝ (H × H), W ≤ finiteSub S o ∧ Module.finrank ℝ W = 0 + 1 :=
    ⟨_, (Submodule.span_singleton_le_iff_mem p _).2 hp, by rw [zero_add]; exact finrank_span_singleton hp0⟩
  have hpos : 0 < minMaxValue (finiteSub S o) 0 := minMaxValue_pos (finiteSub S o).closed_of_finiteDimensional
    (fun g hg => finiteGraph_closable hg) (compactDomain_of_finiteDimensional _) hW (finiteSub_ker_zero h hf).le
  rcases finiteSub_gap hf (hgap _ _ _ _ _ hf ha hr).2 0 with h1 | h1
  · exact absurd h1 hpos.ne'
  · exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (minMaxValue_zero_le hp)

/-! ### The inverse squares -/

theorem exists_strip_inverse (h : NoKernel m dn lam) (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) :
    ∃ R : H →L[ℝ] H, IsGramInverse (stripGraph m (dn / 2) lam c (Even dn)) R ∧ IsCompactOperator R := by
  obtain ⟨κ, hκ, h1⟩ := stripGraph_below_zero h hpar hc
  obtain ⟨R, hR, -, h2⟩ := exists_isGramInverse (stripGraph_isClosed (m : ℝ) ((dn : ℝ) / 2) lam c (Even dn)) (C := κ⁻¹) fun p hp => by
    rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]; exact h1 p hp
  exact ⟨R, hR, h2 (stripGraph_compactDomain hpar hc)⟩

open Classical in
/-- `𝒦(c) = (ℒ* ℒ)⁻¹`. -/
noncomputable def stripInverse (m dn : ℕ) (lam : ℤ) (c : ℝ) : H →L[ℝ] H :=
  if h : ∃ R, IsGramInverse (stripGraph m (dn / 2) lam c (Even dn)) R then h.choose else 0

theorem stripInverse_spec (h : NoKernel m dn lam) (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) :
    IsGramInverse (stripGraph m (dn / 2) lam c (Even dn)) (stripInverse m dn lam c) := by
  have h1 : ∃ R, IsGramInverse (stripGraph m (dn / 2) lam c (Even dn)) R := ⟨_, (exists_strip_inverse h hpar hc).choose_spec.1⟩
  rw [stripInverse, dite_eq_left h1]
  exact h1.choose_spec

/-- The functions of the domain are dense in `L²`. -/
theorem strip_dense (m n lam c : ℝ) (P : Prop) {h : H} (hh : ∀ p ∈ stripGraph m n lam c P, inner ℝ p.1 h = 0) : h = 0 := by
  have h1 : ∀ φ : ℝ × ℝ → ℝ, Op.IsInner φ → ∫ p in strip, φ p * h p = 0 := fun φ hφ => by
    have h2 : ((Op.inner_memLp hφ).toLp φ, (Op.stripL_inner m n lam c hφ).toLp _) ∈ stripGraph m n lam c P :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ.core P, (Op.inner_memLp hφ).coeFn_toLp, (Op.stripL_inner _ _ _ _ hφ).coeFn_toLp⟩)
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

/-- `𝒦_a → 𝒦(c)` in operator norm along a sequence of grids. -/
theorem gridInverse_tendsto_zero (h : NoKernel m dn lam) (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ}
    (hg : Grids m dn lam c S o) : Tendsto (fun k => gridInverse (S k) (o k)) atTop (𝓝 (stripInverse m dn lam c)) := by
  obtain ⟨κ, hκ, a₀, hb⟩ := finite_below_zero h (c₀ := c / 2) (c₁ := 2 * c) (half_pos hc)
  have hwin : ∀ᶠ k in atTop, HalfStrip.ratio (S k) (o k 0) (o k 1) ∈ Icc (c / 2) (2 * c) :=
    hg.ratio (Icc_mem_nhds (half_lt_self hc) (lt_two_mul_self hc))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hwin.and (hg.large.eventually_ge_atTop a₀))
  have hs : StrictMono fun k => k + N := fun a b hab => Nat.add_lt_add_right hab N
  rw [← tendsto_add_atTop_iff_nat N]
  have h1 : ∀ k, ∀ p ∈ finiteSub (S (k + N)) (o (k + N)), κ * ‖p.1‖ ≤ ‖p.2‖ := fun k =>
    hb _ _ (hg.family _) (hN _ (Nat.le_add_left N k)).2 (hN _ (Nat.le_add_left N k)).1
  have h2 := graphConverges hpar hc (hg.comp hs)
  exact (h2.tendsto_gramInverse (C := κ⁻¹) (fun k p hp => by
    rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]; exact h1 k p hp) (fun k => gridInverse_spec hκ (h1 k)) (stripInverse_spec h hpar hc)).2

/-- **Corollary 22.2** of "The Square-Root Law" (convergence without a kernel): `𝒦(c) = (ℒ* ℒ)⁻¹` exists and is compact, positive, injective and norm
continuous in `c`. In operator norm `𝒦_a = P_a (A_a* A_a)⁻¹ P_a*` tends to `𝒦(c)` if `a → ∞` and `c_a → c`, and `𝒦_a - 𝒦(c_a)` tends to zero uniformly
for `c_a` in a compact subinterval of `(0, ∞)`. -/
theorem inverse_convergence (h : NoKernel m dn lam) (hpar : (lam - dn) % 2 = 0) :
    ∃ R : ℝ → H →L[ℝ] H, (∀ c, 0 < c → IsGramInverse (stripGraph m (dn / 2) lam c (Even dn)) (R c) ∧ IsCompactOperator (R c) ∧
        (∀ h, 0 ≤ inner ℝ (R c h) h) ∧ Function.Injective (R c)) ∧ ContinuousOn R (Ioi 0) ∧
      (∀ c, 0 < c → ∀ ε > 0, ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
        |ratio S o₂ o₃ - c| ≤ δ →
          ∃ Ra : H →L[ℝ] H, IsGramInverse (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅)) Ra ∧ ‖Ra - R c‖ ≤ ε) ∧
      ∀ c₀ c₁ : ℝ, 0 < c₀ → ∀ ε > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
        ratio S o₂ o₃ ∈ Icc c₀ c₁ →
          ∃ Ra : H →L[ℝ] H, IsGramInverse (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅)) Ra ∧ ‖Ra - R (ratio S o₂ o₃)‖ ≤ ε := by
  have hlim : ∀ c, 0 < c → ∀ S o, Grids m dn lam c S o → Tendsto (fun k => gridInverse (S k) (o k)) atTop (𝓝 (stripInverse m dn lam c)) :=
    fun c hc S o hg => gridInverse_tendsto_zero h hpar hc hg
  refine ⟨stripInverse m dn lam, fun c hc => ?_, map_continuousOn hpar hlim, fun c hc ε hε => ?_, fun c₀ c₁ h0 ε hε => ?_⟩
  · have hR := stripInverse_spec h hpar hc
    obtain ⟨κ, hκ, hb⟩ := stripGraph_below_zero h hpar hc
    have hb' : ∀ p ∈ stripGraph m (dn / 2) lam c (Even dn), ‖p.1‖ ≤ κ⁻¹ * ‖p.2‖ := fun p hp => by
      rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]; exact hb p hp
    obtain ⟨R, hR1, hR2⟩ := exists_strip_inverse h hpar hc
    refine ⟨hR, by rwa [hR.unique hb' hR1] at hR2, gramInverse_nonneg hR, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro x h0
    refine strip_dense m (dn / 2) lam c (Even dn) fun p hp => ?_
    obtain ⟨g, hg, h1⟩ := hR x
    rw [h0] at hg
    rw [← h1 p hp, stripGraph_closable _ _ _ _ _ hg, inner_zero_right]
  · obtain ⟨κ, hκ, a₁, h1⟩ := finite_below_zero h (c₀ := c / 2) (c₁ := 2 * c) (half_pos hc)
    obtain ⟨δ, hδ, a₂, h2⟩ := map_near hlim hc hε
    refine ⟨min δ (c / 2), lt_min hδ (half_pos hc), max a₁ a₂, fun S o₂ o₃ o₄ o₅ hf ha hr => ⟨gridInverse S ![o₂, o₃, o₄, o₅], ?_, ?_⟩⟩
    · have h3 := abs_le.1 (hr.trans (min_le_right _ _))
      have h4 : ratio S o₂ o₃ ∈ Icc (c / 2) (2 * c) := ⟨by linarith [h3.1], by linarith [h3.2]⟩
      exact gridInverse_spec (o := ![o₂, o₃, o₄, o₅]) hκ (h1 S _ hf ((le_max_left _ _).trans ha) h4)
    · rw [← dist_eq_norm]
      exact h2 S o₂ o₃ o₄ o₅ hf ((le_max_right _ _).trans ha) (hr.trans (min_le_left _ _))
  · obtain ⟨κ, hκ, a₁, h1⟩ := finite_below_zero h (c₁ := c₁) h0
    obtain ⟨a₂, h2⟩ := map_uniform (c₁ := c₁) hpar hlim h0 hε
    refine ⟨max a₁ a₂, fun S o₂ o₃ o₄ o₅ hf ha hr => ⟨gridInverse S ![o₂, o₃, o₄, o₅], ?_, ?_⟩⟩
    · exact gridInverse_spec (o := ![o₂, o₃, o₄, o₅]) hκ (h1 S _ hf ((le_max_left _ _).trans ha) hr)
    · rw [← dist_eq_norm]
      exact h2 S o₂ o₃ o₄ o₅ hf ((le_max_right _ _).trans ha) hr

end FixedDifferences
