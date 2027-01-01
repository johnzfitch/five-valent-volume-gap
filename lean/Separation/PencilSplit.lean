/-
Analytic perturbation theory without spectral integrals: for an analytic family of pairs `(A t, B t)` of symmetric operators the equation `B x = θ A x` near an isolated value `θ₀` of finite multiplicity
is equivalent to the same equation for an analytic family of operators `Θ t` on the kernel at `t = 0`. The proof is the implicit function theorem for the invariant subspace.
-/
import Mathlib

namespace Separation.Pencil

open Filter Topology Set ContinuousLinearMap
open scoped ContDiff

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The kernel of the pencil. -/
def ker (A B : G →L[ℝ] G) (θ : ℝ) : Submodule ℝ G := LinearMap.ker ((B - θ • A : G →L[ℝ] G) : G →ₗ[ℝ] G)

omit [CompleteSpace G] in
lemma mem_ker {A B : G →L[ℝ] G} {θ : ℝ} {x : G} : x ∈ ker A B θ ↔ B x = θ • A x := by
  unfold ker; rw [LinearMap.mem_ker]; exact sub_eq_zero

/-- The eigenspace of one operator. -/
def eig (T : G →L[ℝ] G) (θ : ℝ) : Submodule ℝ G := LinearMap.ker ((T - θ • ContinuousLinearMap.id ℝ G : G →L[ℝ] G) : G →ₗ[ℝ] G)

/-- An isolated value of finite multiplicity. -/
structure Isolated (A B : G →L[ℝ] G) (θ : ℝ) : Prop where
  symmA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)
  symmB : ∀ x y, inner ℝ (B x) y = inner ℝ x (B y)
  fin : FiniteDimensional ℝ (ker A B θ)
  pos : ∀ x ∈ ker A B θ, x ≠ 0 → 0 < inner ℝ (A x) x
  range : ∀ y ∈ (ker A B θ)ᗮ, ∃ x, (B - θ • A) x = y

section Bij

variable (K : Submodule ℝ G)

/-- The map `(w, v) ↦ (B - θ A) w - A J v`. -/
noncomputable def lam (A B : G →L[ℝ] G) (θ : ℝ) (J : K →L[ℝ] G) : (Kᗮ × K) →L[ℝ] G := ((B - θ • A) ∘L Kᗮ.subtypeL) ∘L fst ℝ Kᗮ K - (A ∘L J) ∘L snd ℝ Kᗮ K

omit [CompleteSpace G] in
lemma lam_apply (A B : G →L[ℝ] G) (θ : ℝ) (J : K →L[ℝ] G) (z : Kᗮ × K) : lam K A B θ J z = (B - θ • A) z.1 - A (J z.2) := rfl

end Bij

omit [CompleteSpace G] in
theorem lam_bij {A B : G →L[ℝ] G} {θ : ℝ} (h : Isolated A B θ) : Function.Bijective (lam (ker A B θ) A B θ (ker A B θ).subtypeL) := by
  set K := ker A B θ with hK
  have := h.fin
  have sy : ∀ x y, inner ℝ ((B - θ • A) x) y = inner ℝ x ((B - θ • A) y) := fun x y => by
    simp only [sub_apply, smul_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h.symmA x y, h.symmB x y]; rfl
  have kz : ∀ v ∈ K, (B - θ • A) v = 0 := fun v hv => hv
  constructor
  · refine (injective_iff_map_eq_zero (lam K A B θ K.subtypeL)).2 fun z hz => ?_
    rw [lam_apply, sub_eq_zero] at hz
    have h1 : inner ℝ (A z.2) (z.2 : G) = 0 := by
      have : inner ℝ ((B - θ • A) z.1) (z.2 : G) = 0 := by rw [sy, kz _ z.2.2, inner_zero_right]
      rwa [hz] at this
    have h2 : (z.2 : G) = 0 := by by_contra hne; exact (h.pos _ z.2.2 hne).ne' h1
    have h3 : (B - θ • A) z.1 = 0 := by rw [hz]; show A (z.2 : G) = 0; rw [h2, map_zero]
    have h4 : (z.1 : G) = 0 := by
      have a1 : (z.1 : G) ∈ K := h3
      have := (Submodule.mem_orthogonal _ _).1 z.1.2 _ a1
      exact inner_self_eq_zero.1 this
    exact Prod.ext (Subtype.ext h4) (Subtype.ext h2)
  · intro y
    let T : K →ₗ[ℝ] K := (K.orthogonalProjectionOnto ∘L A ∘L K.subtypeL : K →L[ℝ] K)
    have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
      by_contra hne
      have h1 : A (v : G) ∈ Kᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.1 hv
      have h2 := (Submodule.mem_orthogonal' _ _).1 h1 v v.2
      exact (h.pos _ v.2 fun h0 => hne (Subtype.ext h0)).ne' h2
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.1 hT) (-K.orthogonalProjectionOnto y)
    have h1 : y + A (v : G) ∈ Kᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_add]
      have : K.orthogonalProjectionOnto (A (v : G)) = -K.orthogonalProjectionOnto y := hv
      rw [this, add_neg_cancel]
    obtain ⟨x, hx⟩ := h.range _ h1
    refine ⟨(⟨x - K.starProjection x, K.sub_starProjection_mem_orthogonal x⟩, v), ?_⟩
    rw [lam_apply]
    show (B - θ • A) (x - K.starProjection x) - A (v : G) = y
    rw [map_sub, hx, kz _ (K.starProjection_apply_mem x), sub_zero, add_sub_cancel_right]

/-- The implicit function theorem for the invariant subspace, with an abstract space of unknowns. -/
theorem implicit {K U : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] {A B : ℝ → G →L[ℝ] G}
    (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0) (θ₀ : ℝ) (ι : K →L[ℝ] G) (P : U →L[ℝ] (K →L[ℝ] G)) (S : U →L[ℝ] (K →L[ℝ] K)) (Λ : U ≃L[ℝ] (K →L[ℝ] G))
    (hΛ : ∀ Z v, Λ Z v = B 0 (P Z v) - θ₀ • A 0 (P Z v) - A 0 (ι (S Z v))) (base : ∀ v, B 0 (ι v) = θ₀ • A 0 (ι v)) :
    ∃ Y : ℝ → U, AnalyticAt ℝ (fun t => P (Y t)) 0 ∧ AnalyticAt ℝ (fun t => S (Y t)) 0 ∧ Y 0 = 0 ∧ ∀ᶠ t in 𝓝 0, ∀ v, B t ((ι + P (Y t)) v) = A t ((ι + P (Y t)) ((θ₀ • ContinuousLinearMap.id ℝ K + S (Y t)) v)) := by
  let Φ : ℝ × U → (K →L[ℝ] G) := fun p => B p.1 ∘L (ι + P p.2) - A p.1 ∘L ((ι + P p.2) ∘L (θ₀ • ContinuousLinearMap.id ℝ K + S p.2))
  have hΦ : ContDiffAt ℝ ω Φ (0, 0) := by
    have a1 : ContDiffAt ℝ ω (fun p : ℝ × U => A p.1) (0, 0) := ContDiffAt.comp (g := A) (0, 0) hA.contDiffAt contDiffAt_fst
    have b1 : ContDiffAt ℝ ω (fun p : ℝ × U => B p.1) (0, 0) := ContDiffAt.comp (g := B) (0, 0) hB.contDiffAt contDiffAt_fst
    have p0 : ContDiff ℝ ω (fun p : ℝ × U => P p.2) := P.contDiff.comp contDiff_snd
    have s0 : ContDiff ℝ ω (fun p : ℝ × U => S p.2) := S.contDiff.comp contDiff_snd
    have p1 : ContDiffAt ℝ ω (fun p : ℝ × U => ι + P p.2) (0, 0) := contDiffAt_const.add p0.contDiffAt
    have s1 : ContDiffAt ℝ ω (fun p : ℝ × U => θ₀ • ContinuousLinearMap.id ℝ K + S p.2) (0, 0) := contDiffAt_const.add s0.contDiffAt
    exact (b1.clm_comp p1).sub (a1.clm_comp (p1.clm_comp s1))
  have hd : fderiv ℝ Φ (0, 0) ∘L .inr ℝ ℝ U = (Λ : U →L[ℝ] (K →L[ℝ] G)) := by
    have e1 : HasFDerivAt (fun Y => Φ (0, Y)) (fderiv ℝ Φ (0, 0) ∘L .inr ℝ ℝ U) 0 :=
      HasFDerivAt.comp (g := Φ) (0 : U) ((hΦ.differentiableAt (by simp)).hasFDerivAt) (hasFDerivAt_prodMk_right (0 : ℝ) (0 : U))
    have p1 : HasFDerivAt (fun Y => ι + P Y) P 0 := P.hasFDerivAt.const_add _
    have s1 : HasFDerivAt (fun Y => θ₀ • ContinuousLinearMap.id ℝ K + S Y) S 0 := S.hasFDerivAt.const_add _
    have e2 := ((hasFDerivAt_const (B 0) (0 : U)).clm_comp p1).sub ((hasFDerivAt_const (A 0) (0 : U)).clm_comp (p1.clm_comp s1))
    rw [e1.unique e2]
    ext Z v
    rw [ContinuousLinearEquiv.coe_coe, hΛ]
    simp
    abel
  have hinv : (fderiv ℝ Φ (0, 0) ∘L .inr ℝ ℝ U).IsInvertible := ⟨Λ, hd.symm⟩
  have an := (hΦ.contDiffAt_implicitFunction (by simp) hinv).analyticAt
  refine ⟨hΦ.implicitFunction (by simp) hinv, (P.analyticAt _).comp an, (S.analyticAt _).comp an, hΦ.implicitFunction_apply_self (by simp) hinv, ?_⟩
  filter_upwards [hΦ.eventually_apply_implicitFunction (by simp) hinv] with t ht v
  have b : Φ (0, 0) = 0 := by
    ext v
    simp [Φ, base v]
  rw [b] at ht
  exact sub_eq_zero.1 (DFunLike.congr_fun ht v)

/-- **The splitting.** -/
theorem split {A B : ℝ → G →L[ℝ] G} (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0) {θ₀ : ℝ} (h : Isolated (A 0) (B 0) θ₀) :
    ∃ (J : ℝ → ker (A 0) (B 0) θ₀ →L[ℝ] G) (Θ : ℝ → ker (A 0) (B 0) θ₀ →L[ℝ] ker (A 0) (B 0) θ₀), AnalyticAt ℝ J 0 ∧ AnalyticAt ℝ Θ 0 ∧ J 0 = (ker (A 0) (B 0) θ₀).subtypeL ∧
      Θ 0 = θ₀ • ContinuousLinearMap.id ℝ _ ∧ (∀ᶠ t in 𝓝 0, ∀ u, B t (J t u) = A t (J t (Θ t u))) ∧
        ∃ ε > 0, ∀ᶠ t in 𝓝 0, ∀ θ, |θ - θ₀| < ε → Module.finrank ℝ (ker (A t) (B t) θ) = Module.finrank ℝ (eig (Θ t) θ) := by
  set K := ker (A 0) (B 0) θ₀ with hK
  have := h.fin
  let Λ : (Kᗮ × K) ≃L[ℝ] G := ContinuousLinearEquiv.ofBijective (lam K (A 0) (B 0) θ₀ K.subtypeL) (LinearMap.ker_eq_bot.2 (lam_bij h).1) (LinearMap.range_eq_top.2 (lam_bij h).2)
  let P : (K →L[ℝ] Kᗮ × K) →L[ℝ] (K →L[ℝ] G) := compL ℝ K (Kᗮ × K) G (Kᗮ.subtypeL ∘L fst ℝ Kᗮ K)
  let S : (K →L[ℝ] Kᗮ × K) →L[ℝ] (K →L[ℝ] K) := compL ℝ K (Kᗮ × K) K (snd ℝ Kᗮ K)
  obtain ⟨Y, Pa, Sa, Y0, eqn⟩ := implicit (K := K) (U := K →L[ℝ] Kᗮ × K) hA hB θ₀ K.subtypeL P S ((ContinuousLinearEquiv.refl ℝ K).arrowCongr Λ) (fun Z v => by
    show lam K (A 0) (B 0) θ₀ K.subtypeL (Z v) = _
    rw [lam_apply]; rfl) fun v => mem_ker.1 v.2
  have Ja : AnalyticAt ℝ (fun t => K.subtypeL + P (Y t)) 0 := analyticAt_const.add Pa
  have Θa : AnalyticAt ℝ (fun t => θ₀ • ContinuousLinearMap.id ℝ K + S (Y t)) 0 := analyticAt_const.add Sa
  have J0 : K.subtypeL + P (Y 0) = K.subtypeL := by rw [Y0, map_zero, add_zero]
  refine ⟨fun t => K.subtypeL + P (Y t), fun t => θ₀ • ContinuousLinearMap.id ℝ K + S (Y t), Ja, Θa, J0, by dsimp only; rw [Y0, map_zero, add_zero], eqn, ?_⟩
  -- nothing else lies near `θ₀`
  have cont : ContinuousAt (fun p : ℝ × ℝ => lam K (A p.1) (B p.1) p.2 (K.subtypeL + P (Y p.1))) (0, θ₀) := by
    have a1 : ContinuousAt (fun p : ℝ × ℝ => A p.1) (0, θ₀) := ContinuousAt.comp (g := A) (x := ((0 : ℝ), θ₀)) hA.continuousAt continuousAt_fst
    have b1 : ContinuousAt (fun p : ℝ × ℝ => B p.1) (0, θ₀) := ContinuousAt.comp (g := B) (x := ((0 : ℝ), θ₀)) hB.continuousAt continuousAt_fst
    have j1 : ContinuousAt (fun p : ℝ × ℝ => K.subtypeL + P (Y p.1)) (0, θ₀) := ContinuousAt.comp (g := fun t => K.subtypeL + P (Y t)) (x := ((0 : ℝ), θ₀)) Ja.continuousAt continuousAt_fst
    exact (((b1.sub (continuousAt_snd.smul a1)).clm_comp continuousAt_const).clm_comp continuousAt_const).sub ((a1.clm_comp j1).clm_comp continuousAt_const)
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, θ₀), ∃ e : (Kᗮ × K) ≃L[ℝ] G, (e : (Kᗮ × K) →L[ℝ] G) = lam K (A p.1) (B p.1) p.2 (K.subtypeL + P (Y p.1)) :=
    cont.eventually (by
      dsimp only
      rw [J0]
      exact Λ.nhds)
  rw [nhds_prod_eq, eventually_prod_iff] at near
  obtain ⟨pa, h1, pb, h2, h3⟩ := near
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h1, eqn] with t ht he θ hθ
  obtain ⟨e, heq⟩ := h3 ht (h4 (by rwa [Real.dist_eq]))
  have inj : ∀ (w : Kᗮ) (v : K), (B t - θ • A t) w = A t ((K.subtypeL + P (Y t)) v) → w = 0 ∧ v = 0 := fun w v hwv => by
    have : e (w, v) = 0 := by
      show (e : (Kᗮ × K) →L[ℝ] G) (w, v) = 0
      rw [heq, lam_apply]; exact sub_eq_zero.2 hwv
    have := (map_eq_zero_iff e e.injective).1 this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  set J := K.subtypeL + P (Y t) with hJ
  set Θ := θ₀ • ContinuousLinearMap.id ℝ K + S (Y t) with hΘ
  have pJ : ∀ u : K, K.orthogonalProjectionOnto (J u) = u := fun u => by
    show K.orthogonalProjectionOnto ((u : G) + ((Y t u).1 : G)) = u
    rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, Submodule.orthogonalProjectionOnto_eq_zero_iff.2 (Y t u).1.2, add_zero]
  have rel : ∀ u : K, (B t - θ • A t) (J u) = A t (J ((Θ - θ • ContinuousLinearMap.id ℝ K) u)) := fun u => by
    simp only [sub_apply, smul_apply, id_apply, map_sub, map_smul, he u]
  let f : eig Θ θ →ₗ[ℝ] ker (A t) (B t) θ :=
    LinearMap.codRestrict _ ((J : K →ₗ[ℝ] G).comp (Submodule.subtype _)) fun u => by
      show (B t - θ • A t) (J u) = 0
      rw [rel, show (Θ - θ • ContinuousLinearMap.id ℝ K) (u : K) = 0 from u.2, map_zero, map_zero]
  refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun u hu => ?_, fun x => ?_⟩).finrank_eq.symm
  · have h5 : J (u : K) = 0 := congrArg Subtype.val hu
    have := pJ u
    rw [h5, map_zero] at this
    exact Subtype.ext this.symm
  · set u := K.orthogonalProjectionOnto (x : G) with hu
    have hw : (x : G) - J u ∈ Kᗮ := by rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub, pJ, sub_self]
    have hx : (B t - θ • A t) (x : G) = 0 := x.2
    obtain ⟨i1, i2⟩ := inj ⟨_, hw⟩ (-((Θ - θ • ContinuousLinearMap.id ℝ K) u)) (by
      show (B t - θ • A t) ((x : G) - J u) = _
      rw [map_sub, hx, rel, map_neg, map_neg, zero_sub])
    refine ⟨⟨u, neg_eq_zero.1 i2⟩, Subtype.ext ?_⟩
    exact (sub_eq_zero.1 (congrArg Subtype.val i1)).symm

end Separation.Pencil
