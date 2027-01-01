/-
Theorem 8.1, part 13: the qualitative statement on `(Y, ∞)` from compactness and from the injectivity of the part outside the zero modes.
-/
import WaveTransform.RemainKernel

namespace WaveTransform.RAbs

open Set Filter Topology MeasureTheory PrescribedMean RKer Defect

variable {I K : Set ℝ}

/-- The adjoint of the lift is the mean. -/
theorem mean_adj (hK : MeasurableSet K) (hKI : K ⊆ I) (Z : Cyl I) : IsMean K Z (ContinuousLinearMap.adjoint (lift hK hKI) Z) := by
  have hsub : volume.restrict (cyl K) ≤ volume.restrict (cyl I) := Measure.restrict_mono (prod_mono hKI Subset.rfl) le_rfl
  have hZK : MemLp Z 2 (volume.restrict (cyl K)) := (Lp.memLp Z).mono_measure hsub
  have hloc : ∀ s, MeasurableSet s → volume.restrict K s < ⊤ → Integrable (fun p : ℝ × ℝ => Z p) (((volume.restrict K).restrict s).prod (volume.restrict (Ioo 0 Real.pi))) := fun s hs hs' => by
    have h1 : MemLp Z 2 (((volume.restrict K).restrict s).prod (volume.restrict (Ioo 0 Real.pi))) := by
      refine hZK.mono_measure ?_
      rw [cyl_prod]; exact Measure.prod_mono Measure.restrict_le_self le_rfl
    have : IsFiniteMeasure ((volume.restrict K).restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact h1.integrable one_le_two
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs hs' => ?_) (fun s hs hs' => ?_) fun s hs hs' => ?_
  · have : IsFiniteMeasure ((volume.restrict K).restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((Lp.memLp _).mono_measure Measure.restrict_le_self : MemLp _ 2 ((volume.restrict K).restrict s)).integrable one_le_two
  · exact (hloc s hs hs').integral_prod_left.div_const _
  · have e1 : ∫ x in s, ContinuousLinearMap.adjoint (lift hK hKI) Z x ∂volume.restrict K = inner ℝ (ContinuousLinearMap.adjoint (lift hK hKI) Z) (indicatorConstLp 2 hs hs'.ne (1 : ℝ)) := by
      rw [real_inner_comm, L2.inner_indicatorConstLp_one]
    rw [e1, ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
    have e2 : ∫ p, inner ℝ (Z p) (lift hK hKI (indicatorConstLp 2 hs hs'.ne (1 : ℝ)) p) ∂volume.restrict (cyl I) = ∫ p in cyl K, s.indicator (fun _ => (1 : ℝ) / √Real.pi) p.1 * Z p := by
      have a1 : ∀ᵐ p ∂volume.restrict (cyl I), p.1 ∈ K → (indicatorConstLp 2 hs hs'.ne (1 : ℝ) : Rad K) p.1 = s.indicator (fun _ => (1 : ℝ)) p.1 := by
        have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict (cyl I)) (volume.restrict I) := by rw [cyl_prod]; exact Measure.quasiMeasurePreserving_fst
        exact q1.ae ((ae_sub hK hKI (P := fun x => (indicatorConstLp 2 hs hs'.ne (1 : ℝ) : Rad K) x = s.indicator (fun _ => (1 : ℝ)) x)).1 indicatorConstLp_coeFn)
      have mc : MeasurableSet (cyl K) := hK.prod measurableSet_Ioo
      have e3 : ∫ p in cyl K, s.indicator (fun _ => (1 : ℝ) / √Real.pi) p.1 * Z p = ∫ p in cyl I, (cyl K).indicator (fun p => s.indicator (fun _ => (1 : ℝ) / √Real.pi) p.1 * Z p) p := by
        rw [integral_indicator mc, Measure.restrict_restrict mc, show cyl K ∩ cyl I = cyl K from inter_eq_left.2 (prod_mono hKI Subset.rfl)]
      rw [e3]
      refine integral_congr_ae ?_
      have hm : ∀ᵐ p ∂volume.restrict (cyl I), p.2 ∈ Ioo 0 Real.pi := by
        rw [cyl_prod]; exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [lift_ae hK hKI (indicatorConstLp 2 hs hs'.ne (1 : ℝ)), a1, hm] with p b1 b2 b3
      rw [b1]
      change (K.indicator _ p.1) * Z p = _
      by_cases hp : p.1 ∈ K
      · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ cyl K from ⟨hp, b3⟩), b2 hp]
        by_cases hs1 : p.1 ∈ s
        · simp only [indicator_of_mem hs1]
        · simp only [indicator_of_notMem hs1, zero_div, zero_mul]
      · rw [indicator_of_notMem hp, indicator_of_notMem fun h => hp h.1, zero_mul]
    rw [e2, cyl_prod]
    have e4 : ∀ x, s.indicator (fun _ => (1 : ℝ) / √Real.pi) x = s.indicator (fun _ => (1 : ℝ)) x * (1 / √Real.pi) := fun x => by simp only [indicator]; split_ifs <;> simp
    have h5 : (fun p : ℝ × ℝ => s.indicator (fun _ => (1 : ℝ) / √Real.pi) p.1 * Z p) = (s ×ˢ univ).indicator fun p => (1 / √Real.pi) * Z p := by
      funext p
      by_cases hs1 : p.1 ∈ s
      · rw [indicator_of_mem hs1, indicator_of_mem (show p ∈ s ×ˢ univ from ⟨hs1, mem_univ _⟩)]
      · rw [indicator_of_notMem hs1, indicator_of_notMem fun h => hs1 h.1, zero_mul]
    rw [h5, integral_indicator (hs.prod MeasurableSet.univ), ← Measure.prod_restrict, Measure.restrict_univ, integral_const_mul, integral_prod _ (hloc s hs hs'), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)

theorem mean_iff (hK : MeasurableSet K) (hKI : K ⊆ I) {Z : Cyl I} {h : Rad K} : IsMean K Z h ↔ ContinuousLinearMap.adjoint (lift hK hKI) Z = h :=
  ⟨fun hm => Lp.ext ((mean_adj hK hKI Z).trans hm.symm), fun hm => hm ▸ mean_adj hK hKI Z⟩

/-- Compactness and injectivity give everything on `K`. -/
theorem fred (hK : MeasurableSet K) (hKI : K ⊆ I) {G : Submodule ℝ (Cyl I × Cyl I)} [(zeroModes G).HasOrthogonalProjection]
    (hq : IsCompactOperator (ContinuousLinearMap.adjoint (lift hK hKI) ∘L off (zeroModes G) (lift hK hKI))) (hinj : ∀ h : Rad K, lift hK hKI h ∈ (zeroModes G)ᗮ → h = 0) :
    means G K = univ ∧ ∃ B : Rad K →L[ℝ] Rad K, B.IsPositive ∧ IsCompactOperator B ∧ ‖B‖ < 1 ∧ ∀ h : Rad K, inner ℝ h (B h) = Metric.infDist (lift hK hKI h) (zeroModes G : Set (Cyl I)) ^ 2 := by
  set Z := zeroModes G
  set J := lift hK hKI
  set T := ContinuousLinearMap.adjoint J ∘L off Z J with hT
  have hJ : ∀ h, ContinuousLinearMap.adjoint J (J h) = h := fun h => by
    refine ext_inner_right ℝ fun k => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 := norm_lift hK hKI
    let Ji : Rad K →ₗᵢ[ℝ] Cyl I := ⟨J.toLinearMap, h1⟩
    exact Ji.inner_map_map h k
  have hTa : ∀ h, h - T h = ContinuousLinearMap.adjoint J (Z.starProjection (J h)) := fun h => by
    rw [hT, ContinuousLinearMap.comp_apply, off_apply, map_sub, hJ]; abel
  have hinj' : ¬Module.End.HasEigenvalue (T : Module.End ℝ (Rad K)) 1 := fun he => by
    obtain ⟨h, hh⟩ := he.exists_hasEigenvector
    have h1 : T h = h := by simpa using hh.apply_eq_smul
    have h2 := hTa h
    rw [h1, sub_self] at h2
    have h3 : Z.starProjection (J h) = 0 := by
      have h4 : inner ℝ (Z.starProjection (J h)) (J h) = 0 := by rw [← ContinuousLinearMap.adjoint_inner_left, ← h2, inner_zero_left]
      have h5 : inner ℝ (Z.starProjection (J h)) (J h - Z.starProjection (J h)) = 0 := Submodule.inner_right_of_mem_orthogonal (Z.starProjection_apply_mem _) (Z.sub_starProjection_mem_orthogonal _)
      rw [inner_sub_right, h4, zero_sub, neg_eq_zero] at h5
      exact inner_self_eq_zero.1 h5
    refine hh.2 (hinj h ?_)
    have := Z.sub_starProjection_mem_orthogonal (J h)
    rwa [h3, sub_zero] at this
  have hres := (hq.hasEigenvalue_or_mem_resolventSet (one_ne_zero (α := ℝ))).resolve_left hinj'
  have hu : IsUnit (ContinuousLinearMap.id ℝ (Rad K) - T) := by
    have := spectrum.mem_resolventSet_iff.1 hres
    rw [map_one] at this
    exact this
  obtain ⟨u, hu⟩ := hu
  have hright : ∀ h, (ContinuousLinearMap.id ℝ (Rad K) - T) ((↑u⁻¹ : Rad K →L[ℝ] Rad K) h) = h := fun h => by
    rw [← hu]; exact congrArg (fun S : Rad K →L[ℝ] Rad K => S h) u.mul_inv
  have hz : ∀ h, ContinuousLinearMap.adjoint J (Z.starProjection (J ((↑u⁻¹ : Rad K →L[ℝ] Rad K) h))) = h := fun h => by rw [← hTa]; exact hright h
  refine ⟨eq_univ_of_forall fun h => ⟨_, Z.starProjection_apply_mem _, (mean_iff hK hKI).2 (hz h)⟩, ?_⟩
  refine exists_defect Z J (norm_lift hK hKI) (C := ‖Z.starProjection ∘L J ∘L (↑u⁻¹ : Rad K →L[ℝ] Rad K)‖) (fun h => ⟨_, Z.starProjection_apply_mem (J ((↑u⁻¹ : Rad K →L[ℝ] Rad K) h)), ?_, ?_⟩) hq
  · rw [← ContinuousLinearMap.adjoint_inner_left, hz, real_inner_self_eq_norm_sq]
  · exact (Z.starProjection ∘L J ∘L (↑u⁻¹ : Rad K →L[ℝ] Rad K)).le_opNorm h

/-- The translation `L²(0, ∞) → L²(Y, ∞)`. -/
theorem exists_shift (Y : ℝ) : ∃ τ : X →L[ℝ] Rad (Ioi Y), (∀ h, ‖τ h‖ = ‖h‖) ∧ ∀ h : X, τ h =ᵐ[volume.restrict (Ioi Y)] fun y => h (y - Y) := by
  have mp : MeasurePreserving (fun y : ℝ => y - Y) (volume.restrict (Ioi Y)) mu := by
    have := (measurePreserving_sub_right volume Y).restrict_preimage (measurableSet_Ioi (a := (0 : ℝ)))
    have e : (fun y : ℝ => y - Y) ⁻¹' Ioi 0 = Ioi Y := by ext y; simp
    rwa [e] at this
  refine ⟨(Lp.compMeasurePreservingₗᵢ ℝ (fun y : ℝ => y - Y) mp).toContinuousLinearMap, fun h => LinearIsometry.norm_map _ h, fun h => Lp.coeFn_compMeasurePreserving h mp⟩

/-- The statement in the coordinate `x = y - Y`. -/
theorem shifted {Y : ℝ} (hY : Ioi Y ⊆ I) {G : Submodule ℝ (Cyl I × Cyl I)} (hq : ∀ [(zeroModes G).HasOrthogonalProjection],
      IsCompactOperator (ContinuousLinearMap.adjoint (lift measurableSet_Ioi hY) ∘L off (zeroModes G) (lift measurableSet_Ioi hY)))
    (hinj : ∀ h : Rad (Ioi Y), lift measurableSet_Ioi hY h ∈ (zeroModes G)ᗮ → h = 0) :
    means G (Ioi Y) = univ ∧ ∃ B : X →L[ℝ] X, B.IsPositive ∧ IsCompactOperator B ∧ ‖B‖ < 1 ∧
      ∀ (h : X) (L : Cyl I), L =ᵐ[volume.restrict (cyl I)] (Ioi Y).indicator (fun y => h (y - Y) / √Real.pi) ∘ Prod.fst → inner ℝ h (B h) = Metric.infDist L (zeroModes G : Set (Cyl I)) ^ 2 := by
  have := zeroModes_proj G
  obtain ⟨h1, B, b1, b2, b3, b4⟩ := fred measurableSet_Ioi hY hq hinj
  obtain ⟨τ, t1, t2⟩ := exists_shift Y
  have nτ : ‖τ‖ ≤ 1 := τ.opNorm_le_bound zero_le_one fun h => by rw [t1, one_mul]
  have nτ' : ‖ContinuousLinearMap.adjoint τ‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  refine ⟨h1, ContinuousLinearMap.adjoint τ ∘L B ∘L τ, b1.adjoint_conj τ, (b2.comp_clm τ).clm_comp (ContinuousLinearMap.adjoint τ), ?_, fun h L hL => ?_⟩
  · have q1 := ContinuousLinearMap.opNorm_comp_le (ContinuousLinearMap.adjoint τ) (B ∘L τ)
    have q2 := ContinuousLinearMap.opNorm_comp_le B τ
    have q3 := mul_le_mul_of_nonneg_left nτ (norm_nonneg B)
    have q4 := mul_le_mul_of_nonneg_right nτ' (norm_nonneg (B ∘L τ))
    linarith
  · have e : L = lift measurableSet_Ioi hY (τ h) := by
      refine Lp.ext (hL.trans ?_)
      have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict (cyl I)) (volume.restrict I) := by rw [cyl_prod]; exact Measure.quasiMeasurePreserving_fst
      filter_upwards [lift_ae measurableSet_Ioi hY (τ h), q1.ae ((ae_sub measurableSet_Ioi hY).1 (t2 h))] with p a1 a2
      rw [a1]
      change (Ioi Y).indicator _ p.1 = (Ioi Y).indicator _ p.1
      by_cases hp : p.1 ∈ Ioi Y
      · rw [indicator_of_mem hp, indicator_of_mem hp, a2 hp]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp]
    rw [e, ← b4, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl

end WaveTransform.RAbs
