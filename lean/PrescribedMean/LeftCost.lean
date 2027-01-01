/-
The left end, part 26: restriction and extension by zero of functions of `s`; the means and the cost in terms of the projection to the zero modes.
-/
import PrescribedMean.LeftCount

namespace PrescribedMean.LeftCost

open MeasureTheory Set HalfStrip Filter Topology LeftRange LeftCount LeftFred
open scoped ENNReal

variable {m n dn : ℕ} {K : Set ℝ}

theorem exists_rs (hK : K ⊆ Ioi 0) : ∃ R : Rad (Ioi 0) →L[ℝ] Rad K, ∀ f, R f =ᵐ[volume.restrict K] f := by
  have hle : (volume.restrict K : Measure ℝ) ≤ volume.restrict (Ioi 0) := Measure.restrict_mono hK le_rfl
  have hm : ∀ f : Rad (Ioi 0), MemLp f 2 (volume.restrict K) := fun f => (Lp.memLp f).mono_measure hle
  refine ⟨LinearMap.mkContinuous ⟨⟨fun f => (hm f).toLp _, fun f g => ?_⟩, fun c f => ?_⟩ 1 fun f => ?_, fun f => (hm f).coeFn_toLp⟩
  · refine Lp.ext ?_
    filter_upwards [(hm (f + g)).coeFn_toLp, Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _), (hm f).coeFn_toLp, (hm g).coeFn_toLp, ae_mono hle (Lp.coeFn_add f g)]
      with p a1 a2 a3 a4 a5
    rw [a1, a2, Pi.add_apply, a3, a4, a5, Pi.add_apply]
  · refine Lp.ext ?_
    simp only [RingHom.id_apply]
    filter_upwards [(hm (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hm f).toLp _), (hm f).coeFn_toLp, ae_mono hle (Lp.coeFn_smul c f)] with p a1 a2 a3 a5
    rw [a1, a2, Pi.smul_apply, a3, a5, Pi.smul_apply]
  · rw [one_mul]
    change ‖(hm f).toLp _‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hle)

theorem exists_ex (hm : MeasurableSet K) (hK : K ⊆ Ioi 0) : ∃ E : Rad K →L[ℝ] Rad (Ioi 0), (∀ h, E h =ᵐ[volume.restrict (Ioi 0)] K.indicator h) ∧
    (∀ h, ‖E h‖ = ‖h‖) ∧ ∀ (R : Rad (Ioi 0) →L[ℝ] Rad K), (∀ f, R f =ᵐ[volume.restrict K] f) → ∀ f h, inner ℝ (R f) h = inner ℝ f (E h) := by
  have e : (volume.restrict (Ioi (0 : ℝ))).restrict K = volume.restrict K := by rw [Measure.restrict_restrict hm, inter_eq_left.2 hK]
  have hl : ∀ h : Rad K, MemLp (K.indicator h) 2 (volume.restrict (Ioi 0)) := fun h => by
    rw [memLp_indicator_iff_restrict hm.nullMeasurableSet, e]; exact Lp.memLp h
  have hn : ∀ h : Rad K, ‖(hl h).toLp _‖ = ‖h‖ := fun h => by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet, e]
  refine ⟨LinearMap.mkContinuous ⟨⟨fun f => (hl f).toLp _, fun f g => ?_⟩, fun c f => ?_⟩ 1 fun f => ?_, fun f => (hl f).coeFn_toLp, hn, fun R hR f h => ?_⟩
  · refine Lp.ext ?_
    have h5 := (ae_restrict_iff' hm).1 (Lp.coeFn_add f g)
    filter_upwards [(hl (f + g)).coeFn_toLp, Lp.coeFn_add ((hl f).toLp _) ((hl g).toLp _), (hl f).coeFn_toLp, (hl g).coeFn_toLp, ae_restrict_of_ae h5] with p a1 a2 a3 a4 a5
    rw [a1, a2, Pi.add_apply, a3, a4]
    by_cases h : p ∈ K
    · simp only [indicator_of_mem h, a5 h, Pi.add_apply]
    · simp only [indicator_of_notMem h, add_zero]
  · refine Lp.ext ?_
    simp only [RingHom.id_apply]
    have h5 := (ae_restrict_iff' hm).1 (Lp.coeFn_smul c f)
    filter_upwards [(hl (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hl f).toLp _), (hl f).coeFn_toLp, ae_restrict_of_ae h5] with p a1 a2 a3 a5
    rw [a1, a2, Pi.smul_apply, a3]
    by_cases h : p ∈ K
    · simp only [indicator_of_mem h, a5 h, Pi.smul_apply]
    · simp only [indicator_of_notMem h, smul_zero]
  · rw [one_mul]; exact (hn f).le
  · change _ = inner ℝ f ((hl h).toLp _)
    rw [L2.inner_def, L2.inner_def]
    have h1 : ∫ a, inner ℝ (f a) ((hl h).toLp _ a) ∂volume.restrict (Ioi 0) = ∫ a in Ioi 0, K.indicator (fun a => inner ℝ (f a) (h a)) a := by
      refine integral_congr_ae ((hl h).coeFn_toLp.mono fun a ha => ?_)
      simp only [ha]
      by_cases hk : a ∈ K
      · rw [indicator_of_mem hk, indicator_of_mem hk]
      · rw [indicator_of_notMem hk, indicator_of_notMem hk, inner_zero_right]
    rw [h1, integral_indicator hm, e]
    exact integral_congr_ae ((hR f).mono fun a ha => by simp only [ha])

/-- The projection to the zero modes. -/
noncomputable def pz (m dn : ℕ) : H →L[ℝ] H := (rng m dn)ᗮ.starProjection

theorem pz_sq (h : Rad (Ioi 0)) : ‖pz m dn (LeftMean.jm h)‖ ^ 2 = ‖h‖ ^ 2 - ‖(rng m dn).starProjection (LeftMean.jm h)‖ ^ 2 := by
  have := (rng m dn).norm_sq_eq_add_norm_sq_starProjection (LeftMean.jm h)
  rw [LeftMean.norm_jm_eq] at this
  rw [pz]; linarith

theorem isMean_iff {R : Rad (Ioi 0) →L[ℝ] Rad K} (hK : K ⊆ Ioi 0) (hR : ∀ f, R f =ᵐ[volume.restrict K] f) {Z : H} {h : Rad K} :
    IsMean (I := Ioi 0) K Z h ↔ R (LeftMean.tm Z) = h := by
  have hle : (volume.restrict K : Measure ℝ) ≤ volume.restrict (Ioi 0) := Measure.restrict_mono hK le_rfl
  have h1 := (hR (LeftMean.tm Z)).trans (ae_mono hle (LeftMean.tm_ae Z))
  constructor
  · intro h2; exact Lp.ext (h1.trans (Filter.EventuallyEq.symm h2))
  · rintro rfl; exact h1

theorem enorm_H (Z : H) : ‖Z‖ₑ = ENNReal.ofReal ‖Z‖ := (ofReal_norm Z).symm

/-- **The upper bound of the cost.** -/
theorem cost_le (hm : MeasurableSet K) (hK : K ⊆ Ioi 0) {E : Rad K →L[ℝ] Rad (Ioi 0)} (hE : ∀ h, E h =ᵐ[volume.restrict (Ioi 0)] K.indicator h) {c : ℝ} (hc : 0 < c)
    (h : ∀ y, c * ‖y‖ ≤ ‖pz m dn (LeftMean.jm (E y))‖) : means (leftGraph m dn) K = univ ∧ cost (leftGraph m dn) K ≤ ENNReal.ofReal (1 / c) := by
  obtain ⟨R, hR⟩ := exists_rs hK
  obtain ⟨E', h1, -, h2⟩ := exists_ex hm hK
  have hEE : ∀ y, E' y = E y := fun y => Lp.ext ((h1 y).trans (hE y).symm)
  have hadj : ∀ y, ContinuousLinearMap.adjoint (R ∘L LeftMean.tm) y = LeftMean.jm (E y) := fun y => by
    refine ext_inner_right ℝ fun Z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, LeftMean.inner_jm, ← hEE, real_inner_comm, real_inner_comm (LeftMean.tm Z)]
    exact h2 R hR _ _
  have key : ∀ y : Rad K, ∃ Z : H, Z ∈ zeroModes (leftGraph m dn) ∧ IsMean (I := Ioi 0) K Z y ∧ c * ‖Z‖ ≤ ‖y‖ := fun y => by
    obtain ⟨Z, h3, h4, h5⟩ := LeftAbs.solve_sub (A := R ∘L LeftMean.tm) (rng m dn)ᗮ hc (fun y => by rw [hadj]; exact h y) y
    exact ⟨Z, LeftDense.mem_zeroModes.2 h3, (isMean_iff hK hR).2 h4, h5⟩
  refine ⟨eq_univ_of_forall fun y => ?_, iSup₂_le fun y hy => ?_⟩
  · obtain ⟨Z, h3, h4, -⟩ := key y; exact ⟨Z, h3, h4⟩
  · obtain ⟨Z, h3, h4, h5⟩ := key y
    refine (iInf₂_le (f := fun (Z : Cyl (Ioi 0)) (_ : Z ∈ {Z | Z ∈ zeroModes (leftGraph m dn) ∧ IsMean K Z y}) => ‖Z‖ₑ) Z ⟨h3, h4⟩).trans ?_
    refine (enorm_H Z).le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [le_div_iff₀ hc, mul_comm, ← (show ‖y‖ = 1 from hy)]; exact h5

/-- **The lower bound of the cost.** -/
theorem le_cost (hm : MeasurableSet K) (hK : K ⊆ Ioi 0) {E : Rad K →L[ℝ] Rad (Ioi 0)} (hE : ∀ h, E h =ᵐ[volume.restrict (Ioi 0)] K.indicator h) {y : Rad K} (hy : ‖y‖ = 1)
    {r : ℝ} (hr : 0 < r) (h : ‖pz m dn (LeftMean.jm (E y))‖ ≤ r) : ENNReal.ofReal (1 / r) ≤ cost (leftGraph m dn) K := by
  obtain ⟨R, hR⟩ := exists_rs hK
  obtain ⟨E', h1, -, h2⟩ := exists_ex hm hK
  have hEE : E' y = E y := Lp.ext ((h1 y).trans (hE y).symm)
  refine le_trans ?_ (le_iSup₂ (f := fun (h : Rad K) (_ : h ∈ {h : Rad K | ‖h‖ = 1}) => leastNorm (leftGraph m dn) K h) y hy)
  suffices key : ∀ Z : H, Z ∈ zeroModes (leftGraph m dn) ∧ IsMean (I := Ioi 0) K Z y → ENNReal.ofReal (1 / r) ≤ ‖Z‖ₑ from le_iInf₂ key
  rintro Z ⟨h3, h4⟩
  rw [enorm_H]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hr]
  have h5 := (isMean_iff hK hR).1 h4
  have h6 : inner ℝ (R (LeftMean.tm Z)) y = 1 := by rw [h5, real_inner_self_eq_norm_sq, hy, one_pow]
  rw [h2 R hR, hEE, real_inner_comm, ← LeftMean.inner_jm, real_inner_comm] at h6
  have h7 : (rng m dn)ᗮ.starProjection Z = Z := Submodule.starProjection_eq_self_iff.2 (LeftDense.mem_zeroModes.1 h3)
  have h8 : inner ℝ Z (pz m dn (LeftMean.jm (E y))) = 1 := by
    rw [pz, ← Submodule.inner_starProjection_left_eq_right, h7, h6]
  calc (1 : ℝ) = _ := h8.symm
    _ ≤ ‖Z‖ * ‖pz m dn (LeftMean.jm (E y))‖ := real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- A bound from below on a closed subspace that contains no obstruction. -/
theorem lower_bd (hmn : m ≤ n) (S : Submodule ℝ (Rad (Ioi 0))) (hS : IsClosed (S : Set (Rad (Ioi 0)))) (h : ∀ y ∈ S, y ∈ Nn m (2 * n) → y = 0) :
    ∃ c > 0, ∀ y ∈ S, c * ‖y‖ ≤ ‖pz m (2 * n) (LeftMean.jm y)‖ := by
  by_contra hcon
  push Not at hcon
  choose x hx1 hx2 using fun k : ℕ => hcon (1 / (k + 1)) (by positivity)
  have hn : ∀ k, 0 < ‖x k‖ := fun k => norm_pos_iff.2 fun h0 => by simpa [h0] using hx2 k
  set y := fun k => ‖x k‖⁻¹ • x k with hy
  have y1 : ∀ k, ‖y k‖ = 1 := fun k => by rw [hy]; simp only; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn k).ne']
  have y2 : Tendsto (fun k => pz m (2 * n) (LeftMean.jm (y k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hy]; simp only; rw [map_smul, map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hn k), mul_comm ‖x k‖]; exact (hx2 k).le
  obtain ⟨ψ, hψ, w, hw⟩ := LeftComp.tmq_cpt (m := m) (dn := 2 * n) ⟨n, by ring⟩ (by omega) (fun k => LeftMean.jm (y k)) ⟨1, fun k => by rw [LeftMean.norm_jm_eq, y1]⟩
  have h1 : ∀ k, y k = LeftMean.tm ((rng m (2 * n)).starProjection (LeftMean.jm (y k))) + LeftMean.tm (pz m (2 * n) (LeftMean.jm (y k))) := fun k => by
    rw [← map_add, pz, Submodule.starProjection_add_starProjection_orthogonal, LeftMean.tm_jm]
  have h2 : Tendsto (fun k => y (ψ k)) atTop (𝓝 w) := by
    have h3 := hw.add (((LeftMean.tm.continuous.tendsto 0).comp y2).comp hψ.tendsto_atTop)
    rw [map_zero, add_zero] at h3
    exact h3.congr fun k => (h1 (ψ k)).symm
  have z1 : ‖w‖ = 1 := tendsto_nhds_unique h2.norm (by simp only [y1]; exact tendsto_const_nhds)
  have z2 : w ∈ S := hS.mem_of_tendsto h2 (.of_forall fun k => S.smul_mem _ (hx1 _))
  have z3 : pz m (2 * n) (LeftMean.jm w) = 0 :=
    tendsto_nhds_unique (((pz m (2 * n) ∘L LeftMean.jm).continuous.tendsto w).comp h2) (y2.comp hψ.tendsto_atTop)
  have z4 : w ∈ Nn m (2 * n) := by
    rw [mem_Nn, ← Submodule.starProjection_eq_self_iff]
    have := Submodule.starProjection_add_starProjection_orthogonal (K := rng m (2 * n)) (LeftMean.jm w)
    rw [pz] at z3; rwa [z3, add_zero] at this
  rw [h w z2 z4, norm_zero] at z1; exact zero_ne_one z1

/-- **The means on the whole end.** -/
theorem means_eq (hmn : m ≤ n) : means (leftGraph m (2 * n)) (Ioi 0) = ((Nn m (2 * n))ᗮ : Submodule ℝ (Rad (Ioi 0))) := by
  have hid : ∀ f : Rad (Ioi 0), ContinuousLinearMap.id ℝ (Rad (Ioi 0)) f =ᵐ[volume.restrict (Ioi 0)] f := fun f => .rfl
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro y ⟨Z', h1, h2⟩
    obtain ⟨Z, rfl⟩ : ∃ Z : H, Z = Z' := ⟨Z', rfl⟩
    have h3 : LeftMean.tm Z = y := (isMean_iff (K := Ioi 0) Subset.rfl hid).1 h2
    refine (Submodule.mem_orthogonal _ _).2 fun h hh => ?_
    rw [← h3]
    refine (LeftMean.inner_jm h Z).symm.trans ?_
    exact (Submodule.mem_orthogonal _ _).1 (LeftDense.mem_zeroModes.1 h1) _ hh
  · have hcl := Submodule.isClosed_orthogonal (Nn m (2 * n))
    have : CompleteSpace (Nn m (2 * n))ᗮ := hcl.completeSpace_coe
    obtain ⟨c, hc, h1⟩ := lower_bd hmn _ hcl fun y h1 h2 => inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h1 y h2)
    set N := (Nn m (2 * n))ᗮ
    have hadj : ∀ y : N, ContinuousLinearMap.adjoint (N.orthogonalProjectionOnto ∘L LeftMean.tm) y = LeftMean.jm y := fun y => by
      refine ext_inner_right ℝ fun Z => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, LeftMean.inner_jm]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y (LeftMean.tm Z)
    obtain ⟨Z, h3, h4, -⟩ := LeftAbs.solve_sub (A := N.orthogonalProjectionOnto ∘L LeftMean.tm) (rng m (2 * n))ᗮ hc (fun y => by rw [hadj]; exact h1 y y.2) ⟨y, hy⟩
    refine ⟨Z, LeftDense.mem_zeroModes.2 h3, (isMean_iff (K := Ioi 0) Subset.rfl hid).2 ?_⟩
    have h5 : LeftMean.tm Z ∈ N := (Submodule.mem_orthogonal _ _).2 fun h hh => by
      rw [← LeftMean.inner_jm]; exact (Submodule.mem_orthogonal _ _).1 h3 _ hh
    have h6 : N.orthogonalProjectionOnto (LeftMean.tm Z) = ⟨y, hy⟩ := h4
    have h7 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨LeftMean.tm Z, h5⟩ : N)
    exact congrArg Subtype.val (h7.symm.trans h6)

end PrescribedMean.LeftCost
