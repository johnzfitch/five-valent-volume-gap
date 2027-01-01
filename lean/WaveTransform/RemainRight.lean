/-
Theorem 8.1, right end, part 11: the qualitative statement on `(Y, ∞)` for every real `Y`.
-/
import WaveTransform.RemainMaj
import WaveTransform.DefectCompact

namespace WaveTransform.RRight

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right RComp RKer RLim RProf RMaj Defect ContinuousLinearMap
open scoped ContDiff

theorem norm_maj {f : Cyl univ} {m : ℝ × ℝ → ℝ} (hm : MemLp m 2 μc) {A : ℝ} (h : ∀ᵐ p ∂μc, |f p| ≤ A * m p) (hA : 0 ≤ A) : ‖f‖ ≤ A * ‖hm.toLp m‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h, hm.coeFn_toLp] with p h1 h2
  rw [h2, Real.norm_eq_abs, Real.norm_eq_abs]
  exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA)

theorem abs_sig {σ : ℤ} (hσ : σ ^ 2 = 1) : |(σ : ℝ)| = 1 := by
  have h : (σ : ℝ) ^ 2 = 1 := by exact_mod_cast hσ
  rw [← sq_abs] at h
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h

/-- The distance of the lift of a profile from the zero modes. -/
theorem dist_small {σ : ℤ} (hσ : σ ^ 2 = 1) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ {h : X} {η : ℝ → ℝ} {c e : ℝ}, Prof h η c e → ∀ Y ≥ 1, ∀ L : Cyl univ, L =ᵐ[μc] (fun p => JJ η Y p.1) →
    Metric.infDist L (zeroModes (rightGraph (2 * (σ * k))) : Set (Cyl univ)) ≤ C * Real.exp (-(Y / 2)) * ‖h‖ := by
  obtain ⟨G, z, C, hC, h1, -, -, h4⟩ := cmp (abs_sig hσ) k
  obtain ⟨g₀, -, m0, e0⟩ := h1 0
  have hm : MemLp (fun p : ℝ × ℝ => mm p.1 + |z 0 p|) 2 μc := mm_cyl.add (by rw [e0]; exact m0.norm)
  refine ⟨C * ‖hm.toLp _‖, by positivity, fun {h η c e} P Y hY L hL => ?_⟩
  obtain ⟨g, g1, g2, -, g4⟩ := h4 P Y hY
  refine (Metric.infDist_le_dist_of_mem (ZZ_mem hσ g1 g2)).trans ?_
  rw [dist_eq_norm]
  refine (norm_maj hm (A := C * Real.exp (-(Y / 2)) * ‖h‖) ?_ (by positivity)).trans (le_of_eq (by ring))
  filter_upwards [Lp.coeFn_sub L (g2.toLp _), hL, g2.coeFn_toLp] with p a1 a2 a3
  rw [a1, Pi.sub_apply, a2, a3]; exact g4 p

theorem shift_onto (Y : ℝ) (y : Rad (Ioi Y)) : ∃ x : X, y =ᵐ[volume.restrict (Ioi Y)] fun s => x (s - Y) := by
  have mp : MeasurePreserving (fun y : ℝ => y + Y) mu (volume.restrict (Ioi Y)) := by
    have := (measurePreserving_add_right volume Y).restrict_preimage (measurableSet_Ioi (a := Y))
    have e : (fun y : ℝ => y + Y) ⁻¹' Ioi Y = Ioi 0 := by ext y; simp
    rwa [e] at this
  have mp' : MeasurePreserving (fun y : ℝ => y - Y) (volume.restrict (Ioi Y)) mu := by
    have := (measurePreserving_sub_right volume Y).restrict_preimage (measurableSet_Ioi (a := (0 : ℝ)))
    have e : (fun y : ℝ => y - Y) ⁻¹' Ioi 0 = Ioi Y := by ext y; simp
    rwa [e] at this
  refine ⟨Lp.compMeasurePreserving (fun y : ℝ => y + Y) mp y, ?_⟩
  filter_upwards [mp'.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving y mp)] with s hs
  rw [hs]; simp

variable {σ : ℤ} {k : ℕ}

theorem off_small (hσ : σ ^ 2 = 1) (k : ℕ) [(zeroModes (rightGraph (2 * (σ * k)))).HasOrthogonalProjection] : ∃ C, 0 ≤ C ∧ ∀ b ≥ 1,
    ‖off (zeroModes (rightGraph (2 * (σ * k)))) (lift (measurableSet_Ioi (a := b)) (subset_univ _))‖ ≤ C * Real.exp (-(b / 2)) := by
  obtain ⟨C, hC, hc⟩ := dist_small hσ k
  refine ⟨C, hC, fun b hb => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_⟩
  obtain ⟨τ, t1, t2⟩ := RAbs.exists_shift b
  obtain ⟨x, hx⟩ := shift_onto b y
  have hy : y = τ x := Lp.ext (hx.trans (t2 x).symm)
  rw [hy, t1]
  clear hy hx y
  induction x using dense.induction with
  | mem x hx =>
    obtain ⟨η, c, e, P⟩ := hx
    rw [norm_off]
    refine hc P b hb _ ?_
    have q1 : QuasiMeasurePreserving Prod.fst μc (volume.restrict (univ : Set ℝ)) := by rw [μc, Defect.cyl_prod]; exact Measure.quasiMeasurePreserving_fst
    have q2 : ∀ᵐ s ∂volume.restrict (univ : Set ℝ), s ∈ Ioi b → τ x s = η (s - b) := by
      rw [Measure.restrict_univ, ← ae_restrict_iff' measurableSet_Ioi]
      have mp' : MeasurePreserving (fun y : ℝ => y - b) (volume.restrict (Ioi b)) mu := by
        have := (measurePreserving_sub_right volume b).restrict_preimage (measurableSet_Ioi (a := (0 : ℝ)))
        have e : (fun y : ℝ => y - b) ⁻¹' Ioi 0 = Ioi b := by ext y; simp
        rwa [e] at this
      filter_upwards [t2 x, mp'.quasiMeasurePreserving.ae P.ae] with s a1 a2
      rw [a1, a2]
    filter_upwards [lift_ae (measurableSet_Ioi (a := b)) (subset_univ _) (τ x), q1.ae q2] with p a1 a2
    rw [a1]
    change (Ioi b).indicator _ p.1 = _
    by_cases hp : p.1 ∈ Ioi b
    · rw [indicator_of_mem hp, a2 hp, JJ]
    · rw [indicator_of_notMem hp, JJ_low P b _ (not_lt.1 hp)]
  | isClosed => exact isClosed_le (by fun_prop) (by fun_prop)

/-- The restriction as an adjoint. -/
theorem adj_ext {K I : Set ℝ} (hK : MeasurableSet K) (hKI : K ⊆ I) {A : Rad K →L[ℝ] Rad I} (hA : ∀ h : Rad K, A h =ᵐ[volume.restrict I] K.indicator h) (h : Rad I) :
    A (adjoint A h) =ᵐ[volume.restrict I] K.indicator h := by
  have hm : MemLp h 2 (volume.restrict K) := (Lp.memLp h).mono_measure (Measure.restrict_mono hKI le_rfl)
  have e : adjoint A h = hm.toLp h := by
    refine ext_inner_right ℝ fun x => ?_
    rw [adjoint_inner_left, L2.inner_def, L2.inner_def]
    have e1 : ∫ s in I, inner ℝ (h s) (A x s) = ∫ s in I, K.indicator (fun s => inner ℝ (h s) (x s)) s := by
      refine integral_congr_ae ?_
      filter_upwards [hA x] with s hs
      rw [hs]; by_cases hs' : s ∈ K
      · rw [indicator_of_mem hs', indicator_of_mem hs']
      · rw [indicator_of_notMem hs', indicator_of_notMem hs', inner_zero_right]
    rw [e1, ← int_sub hK hKI]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with s hs
    rw [hs]
  rw [e]
  refine (hA _).trans ?_
  filter_upwards [(ae_sub hK hKI).1 hm.coeFn_toLp] with s hs
  by_cases hs' : s ∈ K
  · rw [indicator_of_mem hs', indicator_of_mem hs', hs hs']
  · rw [indicator_of_notMem hs', indicator_of_notMem hs']

theorem lift_ext {K I : Set ℝ} (hK : MeasurableSet K) (hI : MeasurableSet I) (hKI : K ⊆ I) {A : Rad K →L[ℝ] Rad I} (hA : ∀ h : Rad K, A h =ᵐ[volume.restrict I] K.indicator h) :
    lift hI (subset_univ I) ∘L A = lift hK (subset_univ K) := by
  ext1 h
  refine Lp.ext ?_
  have q1 : QuasiMeasurePreserving Prod.fst μc (volume.restrict (univ : Set ℝ)) := by rw [μc, Defect.cyl_prod]; exact Measure.quasiMeasurePreserving_fst
  filter_upwards [lift_ae hI (subset_univ I) (A h), lift_ae hK (subset_univ K) h, q1.ae ((ae_sub hI (subset_univ I)).1 (hA h))] with p a1 a2 a3
  rw [ContinuousLinearMap.comp_apply, a1, a2]
  change I.indicator _ p.1 = K.indicator _ p.1
  by_cases hp : p.1 ∈ I
  · rw [indicator_of_mem hp, a3 hp]
    by_cases hp' : p.1 ∈ K
    · rw [indicator_of_mem hp', indicator_of_mem hp']
    · rw [indicator_of_notMem hp', indicator_of_notMem hp', zero_div]
  · rw [indicator_of_notMem hp, indicator_of_notMem fun h => hp (hKI h)]

theorem compact (hσ : σ ^ 2 = 1) (Y : ℝ) [(zeroModes (rightGraph (2 * (σ * k)))).HasOrthogonalProjection] :
    IsCompactOperator (adjoint (lift (measurableSet_Ioi (a := Y)) (subset_univ _)) ∘L off (zeroModes (rightGraph (2 * (σ * k)))) (lift (measurableSet_Ioi (a := Y)) (subset_univ _))) := by
  set Z := zeroModes (rightGraph (2 * (σ * k)))
  set J := lift (measurableSet_Ioi (a := Y)) (subset_univ (Ioi Y)) with hJ
  set T := adjoint J ∘L off Z J with hT
  obtain ⟨C, hC, hc⟩ := off_small hσ k
  let b : ℕ → ℝ := fun n => max Y 1 + n + 1
  have hb1 : ∀ n, 1 ≤ b n ∧ Y < b n := fun n => by
    have := le_max_left Y 1; have := le_max_right Y 1; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨by simp only [b]; linarith, by simp only [b]; linarith⟩
  have s1 : ∀ n, Ioc Y (b n) ⊆ Ioi Y := fun n s hs => hs.1
  have s2 : ∀ n, Ioi (b n) ⊆ Ioi Y := fun n => Ioi_subset_Ioi (hb1 n).2.le
  choose A₁ a₁ n₁ using fun n => exists_ext (measurableSet_Ioc (a := Y) (b := b n)) (s1 n)
  choose A₂ a₂ n₂ using fun n => exists_ext (measurableSet_Ioi (a := b n)) (s2 n)
  have split : ∀ n h, h = A₁ n (adjoint (A₁ n) h) + A₂ n (adjoint (A₂ n) h) := fun n h => by
    refine Lp.ext ?_
    filter_upwards [adj_ext measurableSet_Ioc (s1 n) (a₁ n) h, adj_ext measurableSet_Ioi (s2 n) (a₂ n) h, Lp.coeFn_add (A₁ n (adjoint (A₁ n) h)) (A₂ n (adjoint (A₂ n) h)), ae_restrict_mem measurableSet_Ioi] with s e1 e2 e3 e4
    rw [e3, Pi.add_apply, e1, e2]
    by_cases hs : s ≤ b n
    · rw [indicator_of_mem (show s ∈ Ioc Y (b n) from ⟨e4, hs⟩), indicator_of_notMem (show s ∉ Ioi (b n) from not_lt.2 hs), add_zero]
    · rw [indicator_of_notMem (show s ∉ Ioc Y (b n) from fun h => hs h.2), indicator_of_mem (show s ∈ Ioi (b n) from not_le.1 hs), zero_add]
  have nJ : ∀ h, ‖J h‖ = ‖h‖ := norm_lift _ _
  have offc : ∀ n h, off Z J (A₂ n h) = off Z (lift (measurableSet_Ioi (a := b n)) (subset_univ _)) h := fun n h => by
    have := congrArg (fun L => L h) (lift_ext (measurableSet_Ioi (a := b n)) (measurableSet_Ioi (a := Y)) (s2 n) (a₂ n))
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [off_apply, off_apply, ← this]
  have offc1 : ∀ n h, off Z J (A₁ n h) = off Z (lift (measurableSet_Ioc (a := Y) (b := b n)) (subset_univ _)) h := fun n h => by
    have := congrArg (fun L => L h) (lift_ext (measurableSet_Ioc (a := Y) (b := b n)) (measurableSet_Ioi (a := Y)) (s1 n) (a₁ n))
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [off_apply, off_apply, ← this]
  have adjn : ∀ {K : Set ℝ} (A : Rad K →L[ℝ] Rad (Ioi Y)), ‖A‖ ≤ 1 → ∀ h, ‖adjoint A h‖ ≤ ‖h‖ := fun A hA h => by
    have h1 := (adjoint A).le_opNorm h
    have h2 : ‖adjoint A‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ _
    rw [h2] at h1
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hA)
  -- the form of `T`
  have form : ∀ h h', inner ℝ (T h) h' = inner ℝ (off Z J h) (off Z J h') := fun h h' => by
    rw [hT, ContinuousLinearMap.comp_apply, ← adjoint_off, adjoint_inner_left]
  have small : ∀ n h, ‖off Z J (A₂ n (adjoint (A₂ n) h))‖ ≤ C * Real.exp (-(b n / 2)) * ‖h‖ := fun n h => by
    rw [offc]
    exact ((off Z _).le_opNorm _).trans (mul_le_mul (hc (b n) (hb1 n).1) (adjn _ (n₂ n) h) (norm_nonneg _) (by positivity))
  have offn : ∀ h, ‖off Z J h‖ ≤ ‖h‖ := fun h => by
    have := norm_off_le Z J h (z := 0) Z.zero_mem; rwa [sub_zero, nJ] at this
  let F : ℕ → Rad (Ioi Y) →L[ℝ] Rad (Ioi Y) := fun n => A₁ n ∘L (adjoint (A₁ n) ∘L T ∘L A₁ n) ∘L adjoint (A₁ n)
  have lim : Tendsto (fun n => C * Real.exp (-(b n / 2)) * 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => b n / 2) atTop atTop := (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)).atTop_div_const two_pos
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C).mul_const 2
  refine isCompactOperator_of_tendsto (F := F) (l := atTop) (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim)) (Eventually.of_forall fun n => ?_)
  · have hE : 0 ≤ C * Real.exp (-(b n / 2)) := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    -- the norm of the difference through the form
    set D := (F n - T) h with hD
    have key : ∀ h', |inner ℝ D h'| ≤ C * Real.exp (-(b n / 2)) * 2 * ‖h‖ * ‖h'‖ := fun h' => by
      set u := A₁ n (adjoint (A₁ n) h); set u' := A₁ n (adjoint (A₁ n) h')
      set v := A₂ n (adjoint (A₂ n) h); set v' := A₂ n (adjoint (A₂ n) h')
      have e1 : inner ℝ (F n h) h' = inner ℝ (off Z J u) (off Z J u') := by
        rw [← form]
        change inner ℝ (A₁ n (adjoint (A₁ n) (T u))) h' = _
        rw [← adjoint_inner_right, adjoint_inner_left]
      have e2 : inner ℝ (T h) h' = inner ℝ (off Z J u + off Z J v) (off Z J u' + off Z J v') := by
        rw [form, ← map_add, ← map_add, ← split, ← split]
      have e3 : inner ℝ D h' = -(inner ℝ (off Z J u) (off Z J v') + inner ℝ (off Z J v) (off Z J h')) := by
        rw [hD, sub_apply, inner_sub_left, e1, e2, split n h', map_add]
        change _ = -(inner ℝ (off Z J u) (off Z J v') + inner ℝ (off Z J v) (off Z J u' + off Z J v'))
        rw [inner_add_left, inner_add_right, inner_add_right]; ring
      have nu : ‖off Z J u‖ ≤ ‖h‖ := (offn u).trans (((A₁ n).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (n₁ n)).trans (adjn _ (n₁ n) h)))
      rw [e3, abs_neg]
      refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)).trans ?_)
      calc _ ≤ ‖h‖ * (C * Real.exp (-(b n / 2)) * ‖h'‖) + C * Real.exp (-(b n / 2)) * ‖h‖ * ‖h'‖ :=
            add_le_add (mul_le_mul nu (small n h') (norm_nonneg _) (norm_nonneg _)) (mul_le_mul (small n h) (offn h') (norm_nonneg _) (by positivity))
        _ = _ := by ring
    have h1 := key D
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at h1
    rcases (norm_nonneg D).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by rw [← sq]; exact h1) h0
  · have e : adjoint (A₁ n) ∘L T ∘L A₁ n = adjoint (lift (measurableSet_Ioc (a := Y) (b := b n)) (subset_univ _)) ∘L off Z (lift (measurableSet_Ioc (a := Y) (b := b n)) (subset_univ _)) := by
      refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun x' => ?_
      change inner ℝ (adjoint (A₁ n) (T (A₁ n x))) x' = inner ℝ (adjoint _ (off Z _ x)) x'
      rw [adjoint_inner_left, form, offc1, offc1, ← adjoint_off, adjoint_inner_left]
    have h1 : IsCompactOperator (adjoint (A₁ n) ∘L T ∘L A₁ n) := by
      rw [e]; exact right_compact hσ (hb1 n).2 measurableSet_Ioc fun s hs => ⟨hs.1.le, hs.2⟩
    exact (h1.comp_clm (adjoint (A₁ n))).clm_comp (A₁ n)

theorem inj (hσ : σ ^ 2 = 1) (Y : ℝ) (h : Rad (Ioi Y)) (hh : lift measurableSet_Ioi (subset_univ _) h ∈ (zeroModes (rightGraph (2 * (σ * k))))ᗮ) : h = 0 := by
  have hs := abs_sig hσ
  obtain ⟨_, _, _, _, _, _, _, H⟩ := hat hs k (sub_one_lt Y)
  have h0 : ∀ᵐ s ∂volume, s ∈ Ioi Y → h s = 0 := by
    refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp h).locallyIntegrable one_le_two)) fun ψ hψ hc hsupp => ?_
    have z1 : ∀ s ≤ Y, ψ s = 0 := fun s hs' => image_eq_zero_of_notMem_tsupport fun h => absurd (hsupp h) (not_lt.2 hs')
    obtain ⟨B, hB⟩ := hc.isCompact.isBounded.subset_closedBall 0
    have z2 : ∀ s, max Y (|B| + 1) ≤ s → ψ s = 0 := fun s hs' => image_eq_zero_of_notMem_tsupport fun h => by
      have h1 := hB h
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      linarith [le_abs_self s, le_abs_self B, (le_max_right _ _).trans hs']
    obtain ⟨g, g1, g2, -, -, g3⟩ := H hψ.continuous le_rfl (le_max_left Y (|B| + 1)) z1 z2
    have hp : 0 < √Real.pi := by positivity
    have hm : MemLp (fun s => √Real.pi * ψ s) 2 (volume.restrict (Ioi Y)) := ((hψ.continuous.memLp_of_hasCompactSupport hc).const_mul _).restrict _
    have mean : IsMean (Ioi Y) (g2.toLp _) (hm.toLp _) := by
      have a1 : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi), g2.toLp _ (s, t) = ZZ σ k g 0 (s, t) := by
        have h1 := g2.coeFn_toLp
        have h2 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo 0 Real.pi))), g2.toLp _ p = ZZ σ k g 0 p := by rw [← μc_eq]; exact h1
        exact Measure.ae_ae_of_ae_prod h2
      filter_upwards [hm.coeFn_toLp, ae_restrict_of_ae a1, ae_restrict_mem measurableSet_Ioi] with s b1 b2 b3
      rw [b1, integral_congr_ae b2, g3 s (le_of_lt b3), eq_div_iff hp.ne']
      linear_combination ψ s * Real.mul_self_sqrt Real.pi_pos.le
    have i := inner_lift (measurableSet_Ioi (a := Y)) (subset_univ _) mean h
    rw [(Submodule.mem_orthogonal _ _).1 hh _ (ZZ_mem hσ g1 g2), L2.inner_def] at i
    have e : ∫ s in Ioi Y, inner ℝ (hm.toLp _ s) (h s) = √Real.pi * ∫ s in Ioi Y, ψ s * h s := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with s hs'
      rw [hs', RCLike.inner_apply, conj_trivial]; ring
    rw [e] at i
    have i2 := (mul_eq_zero.1 i.symm).resolve_left hp.ne'
    rw [← i2, setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs' => by rw [z1 s (not_lt.1 hs'), zero_mul]]
    rfl
  refine Lp.ext ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).2 h0, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioi Y))] with s a1 a2
  rw [a1, a2]; rfl

theorem qual (hσ : σ ^ 2 = 1) (k : ℕ) : REnd.Qual (.right (2 * (σ * k))) := fun Y _ =>
  RAbs.shifted (I := univ) (G := rightGraph (2 * (σ * k))) (subset_univ _) (by intro i; exact compact hσ Y) (inj hσ Y)

end WaveTransform.RRight
