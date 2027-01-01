/-
The analytic family, abstract part 2: the singular space of the moved graph is the kernel of a pencil on the fixed graph.
-/
import Separation.FamFred
import Separation.Converse

namespace Separation.Fam

open ContinuousLinearMap Module Pencil HalfStrip Separation.Copy

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The second component after the displacement. -/
noncomputable def yy (X Y : G →L[ℝ] H) (b w : H →L[ℝ] H) : G →L[ℝ] H := b ∘L Y + w ∘L X

/-- The form of the source. -/
noncomputable def bb (X : G →L[ℝ] H) (a : H →L[ℝ] H) : G →L[ℝ] G := adjoint X ∘L a ∘L X

/-- The form of the graph. -/
noncomputable def aa (X Y : G →L[ℝ] H) (a b w : H →L[ℝ] H) : G →L[ℝ] G := bb X a + bb (yy X Y b w) a

omit [CompleteSpace G] in
lemma yy_apply (X Y : G →L[ℝ] H) (b w : H →L[ℝ] H) (g : G) : yy X Y b w g = b (Y g) + w (X g) := rfl

lemma bb_inner (X : G →L[ℝ] H) (a : H →L[ℝ] H) (g h : G) : inner ℝ (bb X a g) h = inner ℝ (a (X g)) (X h) := by
  simp only [bb, ContinuousLinearMap.comp_apply, adjoint_inner_left]

lemma aa_inner (X Y : G →L[ℝ] H) (a b w : H →L[ℝ] H) (g h : G) :
    inner ℝ (aa X Y a b w g) h = inner ℝ (a (X g)) (X h) + inner ℝ (a (yy X Y b w g)) (yy X Y b w h) := by
  rw [aa, add_apply, inner_add_left, bb_inner, bb_inner]

/-- The data of a displacement: `X, Y` are the components of the fixed graph `Γ₀`, and `U` moves `Γ` to `Γ₀`. -/
structure Moved (Γ₀ Γ : Submodule ℝ (H × H)) (X Y : G →L[ℝ] H) (U : H ≃L[ℝ] H) (a b w : H →L[ℝ] H) : Prop where
  inn : ∀ g h, inner ℝ g h = inner ℝ (X g) (X h) + inner ℝ (Y g) (Y h)
  mem : ∀ p, p ∈ Γ₀ ↔ ∃ g, (X g, Y g) = p
  ab : ∀ x, a (b x) = x
  ba : ∀ x, b (a x) = x
  iso : ∀ x x', inner ℝ x x' = inner ℝ (a (U x)) (U x')
  gra : ∀ x y, (x, y) ∈ Γ ↔ (U x, a (U y - w (U x))) ∈ Γ₀

variable {Γ₀ Γ : Submodule ℝ (H × H)} {X Y : G →L[ℝ] H} {U : H ≃L[ℝ] H} {a b w : H →L[ℝ] H}

lemma Moved.mem_iff (h : Moved Γ₀ Γ X Y U a b w) (x y : H) : (x, y) ∈ Γ ↔ ∃ g, X g = U x ∧ yy X Y b w g = U y := by
  rw [h.gra, h.mem]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hg
    dsimp only at h1 h2
    exact ⟨g, h1, by rw [yy_apply, h2, h1, h.ba]; abel⟩
  · rintro ⟨g, h1, h2⟩
    refine ⟨g, Prod.ext h1 ?_⟩
    dsimp only
    rw [← h2, ← h1, yy_apply, add_sub_cancel_right, h.ab]

/-- **The transfer**: the dimensions agree, `θ = 1 / (1 + σ²)`. -/
theorem Moved.finrank_eq (h : Moved Γ₀ Γ X Y U a b w) {σ : ℝ} (hσ : 0 < σ) :
    finrank ℝ (singularSpace Γ σ) = finrank ℝ (ker (aa X Y a b w) (bb X a) (1 / (1 + σ ^ 2))) := by
  have hp : 0 < 1 + σ ^ 2 := by positivity
  have mk : ∀ g, g ∈ ker (aa X Y a b w) (bb X a) (1 / (1 + σ ^ 2)) ↔ ∀ k, σ ^ 2 * inner ℝ (a (X g)) (X k) = inner ℝ (a (yy X Y b w g)) (yy X Y b w k) := fun g => by
    rw [mem_ker, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    have e : ∀ k, inner ℝ (bb X a g - (1 / (1 + σ ^ 2)) • aa X Y a b w g) k =
        1 / (1 + σ ^ 2) * (σ ^ 2 * inner ℝ (a (X g)) (X k) - inner ℝ (a (yy X Y b w g)) (yy X Y b w k)) := fun k => by
      rw [inner_sub_left, inner_smul_left, bb_inner, aa_inner]; simp only [conj_trivial]; field_simp; ring
    constructor
    · intro h1 k
      have h2 : bb X a g - (1 / (1 + σ ^ 2)) • aa X Y a b w g = 0 := inner_self_eq_zero.1 h1
      have h3 := e k
      rw [h2, inner_zero_left] at h3
      have := (mul_eq_zero.1 h3.symm).resolve_left (by positivity)
      linarith
    · intro h1; rw [e, h1, sub_self, mul_zero]
  let T : G →ₗ[ℝ] H × H := LinearMap.prod (U.symm.toLinearMap ∘ₗ X.toLinearMap) (σ⁻¹ • (U.symm.toLinearMap ∘ₗ (yy X Y b w).toLinearMap))
  have T1 : ∀ g, T g = (U.symm (X g), σ⁻¹ • U.symm (yy X Y b w g)) := fun g => rfl
  have key : ∀ g, T g ∈ singularSpace Γ σ ↔ g ∈ ker (aa X Y a b w) (bb X a) (1 / (1 + σ ^ 2)) := fun g => by
    rw [T1, Converse.mem_singularSpace, mk]
    have h1 : (U.symm (X g), σ • σ⁻¹ • U.symm (yy X Y b w g)) ∈ Γ := by
      rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, h.mem_iff]
      exact ⟨g, by simp, by simp⟩
    have e : ∀ (q : H × H) (k : G), X k = U q.1 → yy X Y b w k = U q.2 →
        (inner ℝ q.2 (σ⁻¹ • U.symm (yy X Y b w g)) = σ * inner ℝ q.1 (U.symm (X g)) ↔ σ ^ 2 * inner ℝ (a (X g)) (X k) = inner ℝ (a (yy X Y b w g)) (yy X Y b w k)) := fun q k h1 h2 => by
      rw [inner_smul_right, real_inner_comm, real_inner_comm (U.symm (X g)) q.1, h.iso, h.iso (U.symm (X g)), h1, h2]
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      constructor
      · intro h3; field_simp at h3; linarith
      · intro h3; field_simp; linarith
    constructor
    · rintro ⟨-, h2⟩ k
      have h3 : (U.symm (X k), U.symm (yy X Y b w k)) ∈ Γ := (h.mem_iff _ _).2 ⟨k, by simp, by simp⟩
      exact (e _ k (by simp) (by simp)).1 (h2 _ h3)
    · intro h2
      refine ⟨h1, fun q hq => ?_⟩
      obtain ⟨k, k1, k2⟩ := (h.mem_iff q.1 q.2).1 hq
      exact (e q k k1 k2).2 (h2 k)
  have inj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun g hg => ?_
    rw [T1] at hg
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hg
    dsimp only at h1 h2
    have h3 : X g = 0 := by simpa using h1
    have h4 : yy X Y b w g = 0 := by simpa [hσ.ne'] using h2
    have h5 : Y g = 0 := by
      rw [yy_apply, h3, map_zero, add_zero] at h4
      rw [← h.ab (Y g), h4, map_zero]
    exact inner_self_eq_zero.1 ((h.inn g g).trans (by rw [h3, h5]; simp))
  symm
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective ((T.domRestrict _).codRestrict (singularSpace Γ σ) fun g => (key g).2 g.2) ⟨fun g g' hg => ?_, fun q => ?_⟩)
  · exact Subtype.ext (inj (congrArg Subtype.val hg))
  · obtain ⟨h1, -⟩ := Converse.mem_singularSpace.1 q.2
    obtain ⟨g, g1, g2⟩ := (h.mem_iff _ _).1 h1
    have h2 : T g = q.1 := by
      rw [T1, g1, g2]; simp [smul_smul, hσ.ne']
    exact ⟨⟨g, (key g).1 (by rw [h2]; exact q.2)⟩, Subtype.ext h2⟩

end Separation.Fam
