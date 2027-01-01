/-
The eigenspaces of a moved graph in the coordinates of the fixed invariant subspace.
-/
import Separation.GroCross
import Separation.FamLoc
import Separation.PencilSum

namespace Separation.Gro

open ContinuousLinearMap Module Pencil HalfStrip Filter Topology Set Separation.Fam

/-- The pairs `(F, ℒ F)` with `ℒ* ℒ F = σ² F`. -/
def Eg (Γ : Submodule ℝ (H × H)) (σ : ℝ) : Submodule ℝ (H × H) where
  carrier := {q | q ∈ Γ ∧ ∀ p ∈ Γ, inner ℝ p.2 q.2 = σ ^ 2 * inner ℝ p.1 q.1}
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨Γ.add_mem h1 h3, fun p hp => by
    rw [Prod.snd_add, Prod.fst_add, inner_add_right, inner_add_right, h2 p hp, h4 p hp]; ring⟩
  zero_mem' := ⟨Γ.zero_mem, fun p _ => by simp⟩
  smul_mem' := fun c q ⟨h1, h2⟩ => ⟨Γ.smul_mem c h1, fun p hp => by
    rw [Prod.smul_snd, Prod.smul_fst, inner_smul_right, inner_smul_right, h2 p hp]; ring⟩

lemma mem_Eg {Γ : Submodule ℝ (H × H)} {σ : ℝ} {q : H × H} : q ∈ Eg Γ σ ↔ q ∈ Γ ∧ ∀ p ∈ Γ, inner ℝ p.2 q.2 = σ ^ 2 * inner ℝ p.1 q.1 := Iff.rfl

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The eigenspace as the kernel of the pencil. -/
theorem eg_iff {Γ₀ Γ : Submodule ℝ (H × H)} {X Y : G →L[ℝ] H} {U : H ≃L[ℝ] H} {a b w : H →L[ℝ] H} (h : Moved Γ₀ Γ X Y U a b w) (σ : ℝ) (q : H × H) :
    q ∈ Eg Γ σ ↔ ∃ g ∈ ker (aa X Y a b w) (bb X a) (th σ), X g = U q.1 ∧ yy X Y b w g = U q.2 := by
  have mk : ∀ g, g ∈ ker (aa X Y a b w) (bb X a) (th σ) ↔ ∀ k, σ ^ 2 * inner ℝ (a (X g)) (X k) = inner ℝ (a (yy X Y b w g)) (yy X Y b w k) := fun g => by
    rw [Pencil.mem_ker, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    have hp : 0 < 1 + σ ^ 2 := by positivity
    have e : ∀ k, inner ℝ (bb X a g - th σ • aa X Y a b w g) k =
        1 / (1 + σ ^ 2) * (σ ^ 2 * inner ℝ (a (X g)) (X k) - inner ℝ (a (yy X Y b w g)) (yy X Y b w k)) := fun k => by
      rw [inner_sub_left, inner_smul_left, bb_inner, aa_inner, th]; simp only [conj_trivial]; field_simp; ring
    constructor
    · intro h1 k
      have h3 := e k
      rw [inner_self_eq_zero.1 h1, inner_zero_left] at h3
      have := (mul_eq_zero.1 h3.symm).resolve_left (by positivity)
      linarith
    · intro h1; rw [e, h1, sub_self, mul_zero]
  have key : ∀ g, X g = U q.1 → yy X Y b w g = U q.2 → ((∀ p ∈ Γ, inner ℝ p.2 q.2 = σ ^ 2 * inner ℝ p.1 q.1) ↔ g ∈ ker (aa X Y a b w) (bb X a) (th σ)) := fun g h1 h2 => by
    rw [mk]
    constructor
    · intro h3 k
      have h4 := h3 (U.symm (X k), U.symm (yy X Y b w k)) ((h.mem_iff _ _).2 ⟨k, by simp, by simp⟩)
      dsimp only at h4
      rw [real_inner_comm, real_inner_comm q.1, h.iso, h.iso q.1, ← h1, ← h2] at h4
      simpa using h4.symm
    · intro h3 p hp
      obtain ⟨k, k1, k2⟩ := (h.mem_iff p.1 p.2).1 hp
      rw [real_inner_comm, real_inner_comm q.1, h.iso, h.iso q.1, ← h1, ← h2, ← k1, ← k2]
      exact (h3 k).symm
  rw [mem_Eg]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨g, g1, g2⟩ := (h.mem_iff q.1 q.2).1 h1
    exact ⟨g, (key g g1 g2).1 h2, g1, g2⟩
  · rintro ⟨g, h1, g1, g2⟩
    exact ⟨(h.mem_iff q.1 q.2).2 ⟨g, g1, g2⟩, (key g g1 g2).2 h1⟩

/-- An operator that is symmetric for a positive form has a basis of eigenvectors. -/
theorem iSup_sym {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (p : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ps : ∀ x y, p x y = p y x) (pp : ∀ x, x ≠ 0 → 0 < p x x) (T : V →ₗ[ℝ] V)
    (hT : ∀ x y, p (T x) y = p x (T y)) : ⨆ κ : ℝ, End.eigenspace T κ = ⊤ := by
  let c := coreOf p ps pp
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  have hs : T.IsSymmetric := fun x y => hT x y
  classical
  have h1 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 hs.direct_sum_isInternal
  refine eq_top_iff.2 (h1.2 ▸ iSup_le fun μ => ?_)
  exact le_iSup (fun κ : ℝ => End.eigenspace T κ) (μ : ℝ)

/-- **The coordinates of the invariant subspace.** -/
theorem coords {A B : ℝ → G →L[ℝ] G} (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0) (sA : ∀ᶠ t in 𝓝 0, ∀ x y, inner ℝ (A t x) y = inner ℝ x (A t y))
    (sB : ∀ᶠ t in 𝓝 0, ∀ x y, inner ℝ (B t x) y = inner ℝ x (B t y)) {θ₀ : ℝ} (h : Isolated (A 0) (B 0) θ₀) (A0 : A 0 = ContinuousLinearMap.id ℝ G)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hfin : ∀ᶠ t in 𝓝 0, ∀ θ, |θ - θ₀| < ε₁ → FiniteDimensional ℝ (ker (A t) (B t) θ)) :
    ∃ (J : ℝ → ker (A 0) (B 0) θ₀ →L[ℝ] G) (Θ : ℝ → ker (A 0) (B 0) θ₀ →L[ℝ] ker (A 0) (B 0) θ₀), AnalyticAt ℝ J 0 ∧ AnalyticAt ℝ Θ 0 ∧ J 0 = (ker (A 0) (B 0) θ₀).subtypeL ∧
      ∃ ε > 0, ε ≤ ε₁ ∧ ∀ᶠ t in 𝓝 0, Function.Injective (J t) ∧ (⨆ κ : ℝ, End.eigenspace (Θ t : ker (A 0) (B 0) θ₀ →ₗ[ℝ] ker (A 0) (B 0) θ₀) κ = ⊤) ∧ (∀ u, u ≠ 0 → ∀ θ, Θ t u = θ • u → |θ - θ₀| < ε) ∧
        ∀ θ, |θ - θ₀| < ε → ∀ g, g ∈ ker (A t) (B t) θ ↔ ∃ u, Θ t u = θ • u ∧ J t u = g := by
  have := h.fin
  set K := ker (A 0) (B 0) θ₀ with hK
  obtain ⟨J, Θ, Ja, Θa, J0, Θ0, eqn, ε₂, hε₂, hd⟩ := split hA hB h
  set ε := min ε₁ ε₂ with hεd
  have hε : 0 < ε := lt_min hε₁ hε₂
  refine ⟨J, Θ, Ja, Θa, J0, ε, hε, min_le_left _ _, ?_⟩
  -- the form of `A` on the invariant subspace
  have pos : ∀ᶠ t in 𝓝 0, ∀ x : K, x ≠ 0 → 0 < inner ℝ (A t (J t x)) (J t x) := by
    have c : ContinuousAt (fun t => (adjoint (J t)) ∘L (A t) ∘L (J t)) 0 := by
      have c1 : ContinuousAt (fun t => adjoint (J t)) 0 := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := K) (F := G)).continuous.continuousAt.comp Ja.continuousAt
      exact c1.clm_comp (hA.continuousAt.clm_comp Ja.continuousAt)
    have := pos_near c fun x hx => by
      show 0 < inner ℝ (adjoint (J 0) (A 0 (J 0 x))) x
      rw [adjoint_inner_left, show A 0 (J 0 x) = J 0 x from DFunLike.congr_fun A0 _, J0]
      exact real_inner_self_pos.2 fun h => hx (Subtype.ext h)
    filter_upwards [this] with t ht x hx
    have := ht x hx
    rwa [show ((adjoint (J t)) ∘L (A t) ∘L (J t)) x = adjoint (J t) (A t (J t x)) from rfl, adjoint_inner_left] at this
  have nθ : ∀ᶠ t in 𝓝 0, ‖Θ t - Θ 0‖ < ε := by
    have := Metric.continuousAt_iff'.1 Θa.continuousAt ε hε
    simpa only [dist_eq_norm] using this
  filter_upwards [pos, nθ, eqn, hd, sA, sB, hfin] with t h1 h2 h3 h4 h5 h6 h7'
  have inj : Function.Injective (J t) := (injective_iff_map_eq_zero _).2 fun x hx => by
    by_contra h0
    have := h1 x h0
    rw [hx, inner_zero_right] at this
    exact lt_irrefl _ this
  refine ⟨inj, ?_, fun u hu θ hθ => ?_, fun θ hθ g => ?_⟩
  · refine iSup_sym (((innerₛₗ ℝ (E := G)).comp ((A t ∘L J t : K →L[ℝ] G) : K →ₗ[ℝ] G)).compl₂ (J t : K →ₗ[ℝ] G)) (fun x y => ?_) h1 _ fun x y => ?_
    · show inner ℝ (A t (J t x)) (J t y) = inner ℝ (A t (J t y)) (J t x)
      rw [h5, real_inner_comm]
    · show inner ℝ (A t (J t (Θ t x))) (J t y) = inner ℝ (A t (J t x)) (J t (Θ t y))
      rw [← h3, h6, h3, h5]
  · have h7 : (Θ t - Θ 0) u = (θ - θ₀) • u := by rw [Θ0, sub_apply, hθ, sub_smul]; rfl
    have h8 := (Θ t - Θ 0).le_opNorm u
    rw [h7, norm_smul, Real.norm_eq_abs] at h8
    exact (le_of_mul_le_mul_right h8 (norm_pos_iff.2 hu)).trans_lt h2
  · have im : ∀ u ∈ eig (Θ t) θ, J t u ∈ ker (A t) (B t) θ := fun u hu => by
      have hu : Θ t u = θ • u := sub_eq_zero.1 hu
      rw [Pencil.mem_ker, h3, hu, map_smul, map_smul]
    have hle : (eig (Θ t) θ).map (J t : K →ₗ[ℝ] G) ≤ ker (A t) (B t) θ := by
      rintro _ ⟨u, hu, rfl⟩; exact im u hu
    have hf : finrank ℝ ((eig (Θ t) θ).map (J t : K →ₗ[ℝ] G)) = finrank ℝ (eig (Θ t) θ) := (Submodule.equivMapOfInjective (J t : K →ₗ[ℝ] G) inj _).finrank_eq.symm
    have heq : (eig (Θ t) θ).map (J t : K →ₗ[ℝ] G) = ker (A t) (B t) θ := by
      have := h7' θ (hθ.trans_le (min_le_left _ _))
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hf, h4 θ (hθ.trans_le (min_le_right _ _))])
    rw [← heq]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, sub_eq_zero.1 hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, sub_eq_zero.2 hu, rfl⟩

end Separation.Gro
