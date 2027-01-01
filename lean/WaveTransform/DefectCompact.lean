/-
The defect of the mean map, part 6: the right end, compactness. The distance of a lift to the zero modes is small up to finitely many bounded functionals.
-/
import WaveTransform.DefectMode
import WaveTransform.DefectLift

namespace WaveTransform.Defect

open MeasureTheory Set Filter Topology PrescribedMean PrescribedMean.Right
open scoped ContDiff

variable {k : ℕ}

/-- Finitely many integrals control all of them. -/
theorem grid {W : ℝ → ℝ} (hW : Continuous W) {a₀ b₁ : ℝ} (hab : a₀ < b₁) {ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ) (q : Fin N → ℝ), (∀ i, q i ≤ b₁) ∧
    ∀ (φ : ℝ → ℝ) (S : ℝ), Continuous φ → MemLp φ 2 volume → (∀ s ≤ a₀, W s = 0) → (∀ s, b₁ ≤ s → W s = 0) → 0 ≤ S → (∀ i, |∫ r in q i..b₁, W r * φ r| ≤ S) →
      ∀ s, |∫ r in s..b₁, W r * φ r| ≤ ε * √(∫ s, φ s ^ 2) + S := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := a₀) (b := b₁)).exists_bound_of_continuousOn hW.continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL a₀ ⟨le_rfl, hab.le⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt ((L / ε) ^ 2 * (b₁ - a₀))
  have hba : 0 < b₁ - a₀ := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  set δ := (b₁ - a₀) / n with hδ
  have hδ0 : 0 < δ := by positivity
  have hLδ : L * √δ ≤ ε := by
    have h1 : L ^ 2 * δ ≤ ε ^ 2 := by
      rw [hδ, mul_div_assoc', div_le_iff₀ hn0]
      have h2 : L ^ 2 * (b₁ - a₀) = ε ^ 2 * ((L / ε) ^ 2 * (b₁ - a₀)) := by field_simp
      rw [h2]; gcongr
    refine le_of_sq_le_sq ?_ hε.le
    rw [mul_pow, Real.sq_sqrt hδ0.le]; exact h1
  refine ⟨n, fun i => a₀ + i * δ, fun i => ?_, fun φ S hφ hφ2 h0 h1 hS0 hS s => ?_⟩
  · have h2 : (i : ℝ) ≤ n := by exact_mod_cast i.2.le
    have h3 : (n : ℝ) * δ = b₁ - a₀ := by rw [hδ]; field_simp
    have : (i : ℝ) * δ ≤ n * δ := by gcongr
    simp only; linarith
  · have hc : Continuous fun r => W r * φ r := hW.mul hφ
    have hA : 0 ≤ ε * √(∫ s, φ s ^ 2) := by positivity
    have hz : ∀ x y : ℝ, (∀ r ∈ uIcc x y, W r = 0) → ∫ r in x..y, W r * φ r = 0 := fun x y h => by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => ?_, intervalIntegral.integral_zero]
      simp only; rw [h r hr, zero_mul]
    have hsplit : ∀ x : ℝ, ∫ r in s..b₁, W r * φ r = (∫ r in x..b₁, W r * φ r) - ∫ r in x..s, W r * φ r := fun x => by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable x s) (hc.intervalIntegrable s b₁)]; ring
    by_cases hs1 : b₁ ≤ s
    · rw [hz _ _ fun r hr => h1 r ?_, abs_zero]
      · positivity
      · rw [uIcc_of_ge hs1] at hr; exact hr.1
    have hnn : 0 < n := by exact_mod_cast hn0
    by_cases hs0 : s ≤ a₀
    · rw [hsplit a₀, hz a₀ s fun r hr => h0 r ?_, sub_zero]
      · have := hS ⟨0, hnn⟩
        simp only [Nat.cast_zero, zero_mul, add_zero] at this
        linarith
      · rw [uIcc_of_ge hs0] at hr; exact hr.2
    push Not at hs1 hs0
    set i := ⌊(s - a₀) / δ⌋₊ with hi
    have hsa : 0 ≤ (s - a₀) / δ := div_nonneg (by linarith) hδ0.le
    have i1 : (i : ℝ) * δ ≤ s - a₀ := by rw [← le_div_iff₀ hδ0]; exact Nat.floor_le hsa
    have i2 : s - a₀ < (i + 1) * δ := by rw [← div_lt_iff₀ hδ0]; exact Nat.lt_floor_add_one _
    have i3 : i < n := by
      rw [hi, Nat.floor_lt hsa, div_lt_iff₀ hδ0, hδ, mul_div_cancel₀ _ hn0.ne']; linarith
    have i4 := hS ⟨i, i3⟩
    simp only at i4
    have i5 : |∫ r in (a₀ + i * δ)..s, W r * φ r| ≤ ε * √(∫ s, φ s ^ 2) := by
      have hle : a₀ + i * δ ≤ s := by linarith
      have hi0 : 0 ≤ (i : ℝ) * δ := by positivity
      calc _ ≤ ∫ r in (a₀ + i * δ)..s, |W r * φ r| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ r in (a₀ + i * δ)..s, L * |φ r| := by
            refine intervalIntegral.integral_mono_on hle (hc.abs.intervalIntegrable _ _) ((hφ.abs.const_mul L).intervalIntegrable _ _) fun r hr => ?_
            rw [abs_mul]; gcongr; exact hL r ⟨by linarith [hr.1], by linarith [hr.2]⟩
        _ = L * ∫ r in (a₀ + i * δ)..s, |φ r| := intervalIntegral.integral_const_mul _ _
        _ ≤ L * (√δ * √(∫ s, φ s ^ 2)) := by
            gcongr
            rcases hle.eq_or_lt with h | h
            · rw [h, intervalIntegral.integral_same]; positivity
            · rw [← Real.sqrt_mul hδ0.le]
              refine Real.le_sqrt_of_sq_le ((sq_int_le hφ hφ2 h).trans ?_)
              have : 0 ≤ ∫ s, φ s ^ 2 := integral_nonneg fun s => sq_nonneg _
              gcongr; linarith
        _ = (L * √δ) * √(∫ s, φ s ^ 2) := by ring
        _ ≤ _ := by gcongr
    rw [hsplit (a₀ + i * δ)]
    exact (abs_sub _ _).trans (by linarith)

theorem memLp_univ {f : ℝ → ℝ} : MemLp f 2 (volume.restrict univ) ↔ MemLp f 2 volume := by rw [Measure.restrict_univ]

theorem ae_univ {P : ℝ → Prop} : (∀ᵐ s ∂volume.restrict (univ : Set ℝ), P s) ↔ ∀ᵐ s, P s := by rw [Measure.restrict_univ]

theorem eLp_univ (f : ℝ → ℝ) : eLpNorm f 2 (volume.restrict univ) = eLpNorm f 2 volume := by rw [Measure.restrict_univ]

/-- The continuous functions with compact support are dense. -/
theorem dense_cc (h : Rad univ) {η : ℝ} (hη : 0 < η) : ∃ (φ : ℝ → ℝ) (_ : Continuous φ) (_ : MemLp φ 2 volume) (h2 : MemLp φ 2 (volume.restrict univ)), dist h (h2.toLp φ) ≤ η := by
  have hh : MemLp h 2 volume := memLp_univ.1 (Lp.memLp h)
  obtain ⟨φ, -, h1, h2, h3⟩ := hh.exists_hasCompactSupport_eLpNorm_sub_le (by simp) (show ENNReal.ofReal η ≠ 0 by simpa using hη)
  have h3' : MemLp φ 2 (volume.restrict univ) := by rwa [Measure.restrict_univ]
  refine ⟨φ, h2, h3, h3', ?_⟩
  have e : h - h3'.toLp φ = ((Lp.memLp h).sub h3').toLp _ := by
    rw [MemLp.toLp_sub (Lp.memLp h) h3', Lp.toLp_coeFn]
  rw [dist_eq_norm, e, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hη.le ((eLp_univ _).trans_le h1)

/-- The compactness for the lift with a continuous weight. -/
theorem wlift_compact {σ : ℤ} (hσ : σ ^ 2 = 1) {a₀ b₁ : ℝ} (hab : a₀ < b₁) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (h0 : ∀ s ≤ a₀, ψ s = 0) (h1 : ∀ s, b₁ ≤ s → ψ s = 0)
    {A : Rad univ →L[ℝ] Cyl univ} (hA : ∀ h : Rad univ, A h =ᵐ[volume.restrict (cyl univ)] fun p => ψ p.1 * h p.1 / √Real.pi)
    [(zeroModes (rightGraph (2 * (σ * k)))).HasOrthogonalProjection] : IsCompactOperator (off (zeroModes (rightGraph (2 * (σ * k)))) A) := by
  have hσ' := abs_sign hσ
  obtain ⟨C, hC, hnear⟩ := exists_near (k := k) hσ' hab
  set r := ∫ s, (Iic b₁).indicator (fun s => (xx s)⁻¹) s ^ 2 with hr
  have hr0 : 0 ≤ r := integral_nonneg fun s => sq_nonneg _
  set D := √(2 * C ^ 2 * Real.pi * r) + 1 with hD
  have hD0 : 0 < D := by positivity
  let W : ℝ → ℝ := fun s => ww (σ : ℝ) k s * ψ s
  have hW : Continuous W := (continuous_ww hσ').mul hψ
  refine compact_of_approx _ fun ε hε => ?_
  obtain ⟨N, q, hq, hgrid⟩ := grid hW hab (show 0 < ε / D by positivity)
  -- the functionals
  have hWm : ∀ i, MemLp ((Ioc (q i) b₁).indicator W) 2 (volume.restrict univ) := fun i => by
    rw [Measure.restrict_univ, memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
    exact (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).2 (((hW.pow 2).integrableOn_Icc (a := q i) (b := b₁)).mono_set Ioc_subset_Icc_self)
  let Λ : Rad univ →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.pi fun i => D • innerSL ℝ ((hWm i).toLp _)
  refine ⟨N, Λ, fun h => ?_⟩
  have hcl : IsClosed {h : Rad univ | ‖off (zeroModes (rightGraph (2 * (σ * k)))) A h‖ ≤ ε * ‖h‖ + ‖Λ h‖} :=
    isClosed_le (ContinuousLinearMap.continuous _).norm ((continuous_const.mul continuous_norm).add Λ.continuous.norm)
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun η hη => ?_)
  obtain ⟨φ, hφ, hφ2, hφ3, hd⟩ := dense_cc h (show 0 < η / 2 by linarith)
  refine ⟨hφ3.toLp φ, ?_, by linarith⟩
  -- the inequality for a continuous function
  show ‖_‖ ≤ ε * ‖_‖ + ‖_‖
  have hn : ‖hφ3.toLp φ‖ = √(∫ s, φ s ^ 2) := by rw [norm_toLp_eq, Measure.restrict_univ]
  set S := ‖Λ (hφ3.toLp φ)‖ / D with hS
  have hS0 : 0 ≤ S := by positivity
  have hi : ∀ i, |∫ r in q i..b₁, W r * φ r| ≤ S := fun i => by
    have e1 : Λ (hφ3.toLp φ) i = D * ∫ r in q i..b₁, W r * φ r := by
      show D • inner ℝ ((hWm i).toLp _) (hφ3.toLp φ) = _
      rw [smul_eq_mul, L2.inner_def, intervalIntegral.integral_of_le (hq i), ← integral_indicator measurableSet_Ioc, setIntegral_univ]
      congr 1
      have a1 := ae_univ.1 (hWm i).coeFn_toLp; have a2 := ae_univ.1 hφ3.coeFn_toLp
      refine integral_congr_ae ?_
      filter_upwards [a1, a2] with s b1 b2
      rw [b1, b2]
      by_cases hs : s ∈ Ioc (q i) b₁ <;> simp [hs, mul_comm]
    have e2 := norm_le_pi_norm (Λ (hφ3.toLp φ)) i
    rw [e1, norm_mul, Real.norm_of_nonneg hD0.le, Real.norm_eq_abs] at e2
    rw [hS, le_div_iff₀ hD0]; linarith
  have hS' := hgrid φ S hφ hφ2 (fun s hs => by simp only [W]; rw [h0 s hs, mul_zero]) (fun s hs => by simp only [W]; rw [h1 s hs, mul_zero]) hS0 hi
  set S' := ε / D * √(∫ s, φ s ^ 2) + S with hS'd
  have hS'0 : 0 ≤ S' := by positivity
  obtain ⟨g, hg, hm, hb⟩ := hnear (fun s => ψ s * φ s) S' (hψ.mul hφ) (fun s hs => by rw [h0 s hs, zero_mul]) (fun s hs => by rw [h1 s hs, zero_mul])
    fun s => by simpa only [W, mul_assoc] using hS' s
  have hAφ : A (hφ3.toLp φ) =ᵐ[volume.restrict (cyl univ)] fun p => ψ p.1 * φ p.1 / √Real.pi := by
    have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict (cyl univ)) (volume.restrict (univ : Set ℝ)) := by
      rw [cyl_prod]; exact Measure.quasiMeasurePreserving_fst
    filter_upwards [hA (hφ3.toLp φ), q1.ae hφ3.coeFn_toLp] with p a1 a2
    rw [a1, a2]
  have hsq : ‖A (hφ3.toLp φ) - hm.toLp _‖ ≤ D * S' := by
    have e1 : ‖A (hφ3.toLp φ) - hm.toLp _‖ ^ 2 = ∫ p, (ψ p.1 * φ p.1 / √Real.pi - ZZ (σ : ℝ) k g 0 p) ^ 2 ∂μc := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (A (hφ3.toLp φ)) (hm.toLp _), hAφ, hm.coeFn_toLp] with p a1 a2 a3
      rw [a1, Pi.sub_apply, a2, a3]; simp [pow_two]
    have e2 := int_sq_le (φ := fun _ => 0) MemLp.zero' hb
    rw [← e1, ← hr] at e2
    have e3 : ‖A (hφ3.toLp φ) - hm.toLp _‖ ^ 2 ≤ (√(2 * C ^ 2 * Real.pi * r) * S') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine e2.trans (le_of_eq ?_)
      simp; ring
    refine (le_of_sq_le_sq e3 (by positivity)).trans ?_
    rw [hD]; linarith
  refine (norm_off_le _ A _ (ZZ_mem hσ hg hm)).trans (hsq.trans (le_of_eq ?_))
  rw [hS'd, hS, hn]; field_simp

/-- The compactness at the right end, for every bounded set. -/
theorem right_compact {σ : ℤ} (hσ : σ ^ 2 = 1) {a b : ℝ} (hab : a < b) {K : Set ℝ} (hK : MeasurableSet K) (hKab : K ⊆ Icc a b)
    [(zeroModes (rightGraph (2 * (σ * k)))).HasOrthogonalProjection] :
    IsCompactOperator (ContinuousLinearMap.adjoint (lift hK (subset_univ K)) ∘L off (zeroModes (rightGraph (2 * (σ * k)))) (lift hK (subset_univ K))) := by
  let ψ : ℝ → ℝ := fun s => max 0 (1 - max (a - s) (s - b) ⊔ 0)
  have hψ : Continuous ψ := by fun_prop
  have hψ1 : ∀ s, |ψ s| ≤ 1 := fun s => by
    simp only [ψ]; rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (by linarith [le_max_right (max (a - s) (s - b)) 0])
  have hψK : ∀ s ∈ Icc a b, ψ s = 1 := fun s hs => by
    simp only [ψ]; rw [max_eq_right (a := max (a - s) (s - b)) (max_le (by linarith [hs.1]) (by linarith [hs.2]))]; simp
  have h0 : ∀ s ≤ a - 1, ψ s = 0 := fun s hs => max_eq_left (by have := (le_max_left (a - s) (s - b)).trans (le_max_left _ 0); linarith)
  have h1 : ∀ s, b + 1 ≤ s → ψ s = 0 := fun s hs => max_eq_left (by have := (le_max_right (a - s) (s - b)).trans (le_max_left _ 0); linarith)
  obtain ⟨A, hA, -⟩ := exists_wlift (I := univ) hψ.aestronglyMeasurable hψ1
  obtain ⟨X, hX, -⟩ := exists_ext hK (subset_univ K)
  have h2 := wlift_compact (k := k) hσ (show a - 1 < b + 1 by linarith) hψ h0 h1 hA
  have h3 : lift hK (subset_univ K) = A ∘L X := by
    refine ContinuousLinearMap.ext fun h => Lp.ext ?_
    have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict (cyl univ)) (volume.restrict (univ : Set ℝ)) := by
      rw [cyl_prod]; exact Measure.quasiMeasurePreserving_fst
    filter_upwards [lift_ae hK (subset_univ K) h, hA (X h), q1.ae (hX h)] with p a1 a2 a3
    refine a1.trans (Eq.trans ?_ a2.symm)
    rw [a3, Function.comp]
    by_cases hs : p.1 ∈ K
    · rw [indicator_of_mem hs, indicator_of_mem hs, hψK _ (hKab hs), one_mul]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]; simp
  have h4 : off (zeroModes (rightGraph (2 * (σ * k)))) (lift hK (subset_univ K)) = off (zeroModes (rightGraph (2 * (σ * k)))) A ∘L X := by
    refine ContinuousLinearMap.ext fun h => ?_
    rw [ContinuousLinearMap.comp_apply, off_apply, off_apply, h3, ContinuousLinearMap.comp_apply]
  rw [h4]
  exact (h2.comp_clm X).clm_comp (ContinuousLinearMap.adjoint (lift hK (subset_univ K)))

end WaveTransform.Defect
