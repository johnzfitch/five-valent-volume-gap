/-
The main statement on two commuting analytic families: a label survives a crossing (`label`).
-/
import Separation.GroLabel

namespace Separation.Label

open Filter Topology Module Separation.Pencil ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A nonzero subspace invariant under `M` contains an eigenvector. -/
lemma exists_eig [FiniteDimensional ℝ V] {T M : V →L[ℝ] V} (h : Joint T M) {W : Submodule ℝ V} (hW : ∀ x ∈ W, M x ∈ W) {x : V} (hx : x ∈ W) (hx0 : x ≠ 0) :
    ∃ u ∈ W, u ≠ 0 ∧ ∃ μ : ℝ, M u = μ • u := by
  have h1 := End.genEigenspace_restrict_eq_top (f := (M : V →ₗ[ℝ] V)) (p := W) (k := 1) hW h.iSup
  by_contra! hn
  have h2 : ∀ μ, End.eigenspace ((M : V →ₗ[ℝ] V).restrict hW) μ = ⊥ := fun μ => by
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    by_contra h3
    exact hn u u.2 (fun h4 => h3 (Subtype.ext h4)) μ (congrArg Subtype.val (End.mem_eigenspace_iff.1 hu))
  simp only [h2, iSup_bot] at h1
  have h3 : (⟨x, hx⟩ : W) ∈ (⊥ : Submodule ℝ W) := by rw [h1]; trivial
  exact hx0 (congrArg Subtype.val ((Submodule.mem_bot ℝ).1 h3))

/-- A property of the eigenvectors in an invariant subspace that is linear holds on the subspace. -/
lemma of_eig [FiniteDimensional ℝ V] {T M : V →L[ℝ] V} (h : Joint T M) {W W' : Submodule ℝ V} (hW : ∀ x ∈ W, M x ∈ W) (hu : ∀ u ∈ W, ∀ μ : ℝ, M u = μ • u → T u ∈ W') {x : V} (hx : x ∈ W) : T x ∈ W' := by
  have h1 := End.genEigenspace_restrict_eq_top (f := (M : V →ₗ[ℝ] V)) (p := W) (k := 1) hW h.iSup
  have h2 : ∀ μ, End.eigenspace ((M : V →ₗ[ℝ] V).restrict hW) μ ≤ (W'.comap (T : V →ₗ[ℝ] V)).comap W.subtype := fun μ u hu' =>
    hu u u.2 μ (congrArg Subtype.val (End.mem_eigenspace_iff.1 hu'))
  have h3 := iSup_le h2
  rw [h1] at h3
  exact h3 (show (⟨x, hx⟩ : W) ∈ ⊤ from trivial)

/-- `(w, k) ↦ w + J k`. -/
noncomputable def st (K R : Submodule ℝ V) (J : K →L[ℝ] V) : (R × K) →L[ℝ] V := R.subtypeL ∘L .fst ℝ R K + J ∘L .snd ℝ R K

lemma st_apply (K R : Submodule ℝ V) (J : K →L[ℝ] V) (z : R × K) : st K R J z = (z.1 : V) + J z.2 := rfl

/-- **A label survives a crossing.** -/
theorem label [FiniteDimensional ℝ V] {T M : ℝ → V →L[ℝ] V} (hT : AnalyticAt ℝ T 0) (hM : AnalyticAt ℝ M 0) {e : ℝ → ℝ} (he : AnalyticAt ℝ e 0)
    (hj : ∀ᶠ t in 𝓝 0, Joint (T t) (M t)) (μ₀ : ℝ) (hf : ∀ δ > 0, ∃ᶠ t in 𝓝[≠] 0, Has (T t) (M t) (e t) μ₀ δ) :
    ∀ δ > 0, ∀ᶠ t in 𝓝[≠] 0, Has (T t) (M t) (e t) μ₀ δ := by
  set K := eig (M 0) μ₀ with hK
  set R := rg (M 0) μ₀ with hR
  obtain ⟨bij, dis⟩ := bl_bij hj.self_of_nhds μ₀
  rw [← hK, ← hR] at bij dis
  let Λ : (R × K) ≃L[ℝ] V := ContinuousLinearEquiv.ofBijective (bl K R (M 0) μ₀ K.subtypeL) (LinearMap.ker_eq_bot.2 bij.1) (LinearMap.range_eq_top.2 bij.2)
  let P : (K →L[ℝ] R × K) →L[ℝ] (K →L[ℝ] V) := compL ℝ K (R × K) V (R.subtypeL ∘L fst ℝ R K)
  let S : (K →L[ℝ] R × K) →L[ℝ] (K →L[ℝ] K) := compL ℝ K (R × K) K (snd ℝ R K)
  obtain ⟨Y, Pa, Sa, Y0, eqn⟩ := implicit (A := fun _ => ContinuousLinearMap.id ℝ V) (B := M) (K := K) (U := K →L[ℝ] R × K) analyticAt_const hM μ₀ K.subtypeL P S
    ((ContinuousLinearEquiv.refl ℝ K).arrowCongr Λ) (fun Z v => by
      show bl K R (M 0) μ₀ K.subtypeL (Z v) = _
      rw [bl_apply]; rfl) fun v => sub_eq_zero.1 v.2
  set J : ℝ → K →L[ℝ] V := fun t => K.subtypeL + P (Y t) with hJ
  have Ja : AnalyticAt ℝ J 0 := analyticAt_const.add Pa
  have J0 : J 0 = K.subtypeL := by simp only [hJ]; rw [Y0, map_zero, add_zero]
  have S0 : Tendsto (fun t => ‖S (Y t)‖) (𝓝 0) (𝓝 0) := by
    have := Sa.continuousAt.norm.tendsto
    rwa [Y0, map_zero, norm_zero] at this
  -- the two families of maps that stay bijective
  have near1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, μ₀), ∃ E : (R × K) ≃L[ℝ] V, (E : (R × K) →L[ℝ] V) = bl K R (M p.1) p.2 (J p.1) := by
    have m1 : ContinuousAt (fun p : ℝ × ℝ => M p.1) (0, μ₀) := ContinuousAt.comp (g := M) (x := ((0 : ℝ), μ₀)) hM.continuousAt continuousAt_fst
    have j1 : ContinuousAt (fun p : ℝ × ℝ => J p.1) (0, μ₀) := ContinuousAt.comp (g := J) (x := ((0 : ℝ), μ₀)) Ja.continuousAt continuousAt_fst
    have cont : ContinuousAt (fun p : ℝ × ℝ => bl K R (M p.1) p.2 (J p.1)) (0, μ₀) :=
      (((m1.sub (continuousAt_snd.smul continuousAt_const)).clm_comp continuousAt_const).clm_comp continuousAt_const).sub (j1.clm_comp continuousAt_const)
    exact cont.eventually (by
      dsimp only
      rw [J0]
      exact Λ.nhds)
  have stb : Function.Injective (st K R (J 0)) := by
    rw [J0]
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h1 : (z.1 : V) = -(z.2 : V) := eq_neg_of_add_eq_zero_left hz
    have h2 : (z.2 : V) = 0 := Submodule.disjoint_def.1 dis _ z.2.2 (by rw [← neg_neg (z.2 : V), ← h1]; exact R.neg_mem z.1.2)
    exact Prod.ext (Subtype.ext (by rw [h1, h2]; simp)) (Subtype.ext h2)
  let E₀ : (R × K) ≃L[ℝ] V := ContinuousLinearEquiv.ofBijective (st K R (J 0)) (LinearMap.ker_eq_bot.2 stb)
    (LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (st K R (J 0) : (R × K) →ₗ[ℝ] V)) Λ.toLinearEquiv.finrank_eq).1 stb))
  have near2 : ∀ᶠ t in 𝓝 0, ∃ E : (R × K) ≃L[ℝ] V, (E : (R × K) →L[ℝ] V) = st K R (J t) := by
    have cont : ContinuousAt (fun t => st K R (J t)) 0 := continuousAt_const.add (Ja.continuousAt.clm_comp continuousAt_const)
    exact cont.eventually E₀.nhds
  -- the operator that is singular exactly for the label
  let A : ℝ → (R × K) →L[ℝ] (R × K) := fun t => (E₀.symm : V →L[ℝ] (R × K)) ∘L (R.subtypeL ∘L fst ℝ R K + ((T t - e t • ContinuousLinearMap.id ℝ V) ∘L J t) ∘L snd ℝ R K)
  have Aa : AnalyticAt ℝ A 0 := by
    have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun t => T t - e t • ContinuousLinearMap.id ℝ V) 0 := hT.contDiffAt.sub (he.contDiffAt.smul contDiffAt_const)
    exact (contDiffAt_const.clm_comp (contDiffAt_const.add ((h1.clm_comp Ja.contDiffAt).clm_comp contDiffAt_const)) : ContDiffAt ℝ (⊤ : WithTop ℕ∞) A 0).analyticAt
  have A0 : ∀ t z, A t z = 0 ↔ (z.1 : V) + (T t (J t z.2) - e t • J t z.2) = 0 := fun t z => by
    show E₀.symm ((z.1 : V) + (T t (J t z.2) - e t • J t z.2)) = 0 ↔ _
    exact map_eq_zero_iff E₀.symm E₀.symm.injective
  rw [nhds_prod_eq, eventually_prod_iff] at near1
  obtain ⟨pa, h1, pb, h2, h3⟩ := near1
  obtain ⟨δ₀, hδ₀, h4⟩ := Metric.eventually_nhds_iff.1 h2
  -- an eigenvector of `M` with a value near `μ₀` is in the range of `J`
  have inJ : ∀ᶠ t in 𝓝 0, ∀ u, ∀ μ, |μ - μ₀| < δ₀ → M t u = μ • u → ∃ k, u = J t k := by
    filter_upwards [h1, near2, eqn] with t a1 ⟨E, hE⟩ a3 u μ hμ hu
    obtain ⟨F, hF⟩ := h3 a1 (h4 (by rwa [Real.dist_eq]))
    set z := E.symm u with hz
    have b1 : u = (z.1 : V) + J t z.2 := by
      rw [← st_apply, ← hE]; exact (E.apply_symm_apply u).symm
    have b2 : F (z.1, -((μ₀ - μ) • z.2 + S (Y t) z.2)) = 0 := by
      show (F : (R × K) →L[ℝ] V) _ = 0
      rw [hF, bl_apply]
      have b3 := a3 z.2
      have b4 : M t (J t z.2) = J t (μ₀ • z.2 + S (Y t) z.2) := b3
      have b5 : M t z.1 + M t (J t z.2) = μ • (z.1 : V) + μ • J t z.2 := by rw [← map_add, ← b1, hu, ← smul_add, ← b1]
      rw [b4] at b5
      dsimp only
      rw [map_neg, map_add, map_smul, sub_smul]
      rw [map_add, map_smul] at b5
      linear_combination (norm := module) b5
    have b6 := (map_eq_zero_iff F F.injective).1 b2
    have b7 : z.1 = 0 := congrArg Prod.fst b6
    exact ⟨z.2, by rw [b1, b7]; simp⟩
  have sing : ∃ᶠ t in 𝓝[≠] 0, ∃ z, z ≠ 0 ∧ A t z = 0 := by
    refine ((hf δ₀ hδ₀).and_eventually (inJ.filter_mono nhdsWithin_le_nhds)).mono ?_
    rintro t ⟨⟨u, hu0, hu, μ, hμ, hMu⟩, h5⟩
    obtain ⟨k, hk⟩ := h5 u μ hμ hMu
    refine ⟨(0, k), fun h => hu0 ?_, (A0 _ _).2 ?_⟩
    · have : k = 0 := congrArg Prod.snd h
      rw [hk, this, map_zero]
    · rw [← hk, hu, sub_self]; simp
  intro δ hδ
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
  filter_upwards [singular Aa sing, inJ, near2, eqn, hj, S0.eventually (Iio_mem_nhds hδ), S0.eventually (Iio_mem_nhds hδ₀)] with t ⟨z, hz0, hz⟩ a1 ⟨E, hE⟩ a3 a4 a5 a6
  have Ei : Function.Injective (st K R (J t)) := by rw [← hE]; exact E.injective
  have Ji : ∀ k, J t k = 0 → k = 0 := fun k hk => by
    have : st K R (J t) (0, k) = st K R (J t) 0 := by rw [map_zero, st_apply]; simp [hk]
    exact congrArg Prod.snd (Ei this)
  have eq1 : ∀ k, M t (J t k) = J t (μ₀ • k + S (Y t) k) := a3
  -- the values on the range
  have val : ∀ k, J t k ≠ 0 → ∀ μ : ℝ, M t (J t k) = μ • J t k → |μ - μ₀| ≤ ‖S (Y t)‖ := fun k hk μ hμ => by
    rw [eq1, ← map_smul] at hμ
    have b1 := Ji _ (by rw [map_sub, sub_eq_zero]; exact hμ : J t (μ₀ • k + S (Y t) k - μ • k) = 0)
    have b2 : S (Y t) k = (μ - μ₀) • k := by rw [sub_smul]; linear_combination (norm := module) b1
    have b3 : 0 < ‖k‖ := norm_pos_iff.2 fun h => hk (by rw [h, map_zero])
    have b4 := (S (Y t)).le_opNorm k
    rw [b2, norm_smul, Real.norm_eq_abs] at b4
    exact le_of_mul_le_mul_right b4 b3
  set W := LinearMap.range (J t : K →ₗ[ℝ] V) with hW
  have WM : ∀ x ∈ W, M t x ∈ W := by
    rintro x ⟨k, rfl⟩
    exact ⟨_, (eq1 k).symm⟩
  have WT : ∀ x ∈ W, T t x ∈ W := fun x hx => of_eig a4 WM (fun u hu μ hμ => by
    by_cases hu0 : u = 0
    · rw [hu0, map_zero]; exact W.zero_mem
    · obtain ⟨k, rfl⟩ := hu
      obtain ⟨k', hk'⟩ := a1 (T t (J t k)) μ ((val k hu0 μ hμ).trans_lt a6) (by
        rw [← a4.comm]
        have : M t (J t k) = μ • J t k := hμ
        rw [this, map_smul])
      exact ⟨k', hk'.symm⟩) hx
  have c1 := (A0 t z).1 hz
  have c2 : (T t (J t z.2) - e t • J t z.2) ∈ W := W.sub_mem (WT _ ⟨z.2, rfl⟩) (W.smul_mem _ ⟨z.2, rfl⟩)
  obtain ⟨k, hk⟩ := c2
  have hk : J t k = T t (J t z.2) - e t • J t z.2 := hk
  have c3 : (z.1, k) = (0 : R × K) := Ei (by rw [map_zero, st_apply]; dsimp only; rw [hk]; exact c1)
  have c4 : T t (J t z.2) = e t • J t z.2 := by
    rw [show k = 0 from congrArg Prod.snd c3, map_zero] at hk
    exact (sub_eq_zero.1 hk.symm)
  have c5 : J t z.2 ≠ 0 := fun h => hz0 (Prod.ext (congrArg Prod.fst c3 : z.1 = 0) (Ji _ h))
  obtain ⟨u, ⟨hu1, hu2⟩, hu0, μ, hμ⟩ := exists_eig a4 (W := W ⊓ LinearMap.ker ((T t - e t • ContinuousLinearMap.id ℝ V : V →L[ℝ] V) : V →ₗ[ℝ] V)) (by
    rintro x ⟨d1, d2⟩
    have d2 : T t x - e t • x = 0 := d2
    refine ⟨WM x d1, ?_⟩
    show T t (M t x) - e t • M t x = 0
    rw [a4.comm, ← map_smul, ← map_sub, d2, map_zero]) (x := J t z.2) ⟨⟨z.2, rfl⟩, sub_eq_zero.2 c4⟩ c5
  obtain ⟨k', rfl⟩ := hu1
  exact ⟨_, hu0, sub_eq_zero.1 hu2, μ, (val k' hu0 μ hμ).trans_lt a5, hμ⟩

end Separation.Label
