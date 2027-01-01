/-
"What the Three Pairings Measure" (`digammas.tex`), for the joint law: a symmetric operator that maps a subspace to itself has orthonormal eigenvectors whose values in increasing
order are the min-max values `lowest` (`low_basis`), and `lowest` does not change under an isometry (`lowest_iso`).
-/
import PairingMeasurements.SpecPhys
import PairingMeasurements.SpecCount

namespace PairingMeasurements.JointP

open Finset Module PairingMeasurements.Spec

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The eigenvectors in increasing order.** -/
theorem low_basis {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) {W : Submodule ℂ E} (hW : ∀ v ∈ W, A v ∈ W) :
    ∃ φ : Fin (finrank ℂ W) → E, Orthonormal ℂ φ ∧ ∀ j, φ j ∈ W ∧ A (φ j) = (lowest A W j : ℂ) • φ j := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℂ W = n := ⟨_, rfl⟩
  have hT : (A.restrict hW).IsSymmetric := hA.restrict_invariant hW
  have hd : Dia (A.restrict hW) (hT.eigenvectorBasis hn) (hT.eigenvalues hn) := ⟨hT, fun j => hT.apply_eigenvectorBasis hn j⟩
  have hi : Iso (A.restrict hW) A W W.subtype := ⟨fun _ => rfl, fun v => v.2, fun x hx => ⟨⟨x, hx⟩, rfl⟩, fun _ => rfl⟩
  have hanti := hT.eigenvalues_antitone hn
  have key : ∀ j : Fin n, lowest A W j = hT.eigenvalues hn j.rev := fun j => by
    refine le_antisymm (hi.lowest_le hd ⟨Spec.spec (hT.eigenvectorBasis hn) (Finset.Ici j.rev), ?_, fun v hv => hd.spec_le (fun i hi => hanti (mem_Ici.1 hi)) hv⟩) (hi.le_lowest hd (by omega) fun x hx => ?_)
    · rw [finrank_spec, Fin.card_Ici, Fin.val_rev]; omega
    · refine (card_le_card (t := Finset.Ioi j.rev) fun i hi => mem_Ioi.2 (not_le.1 fun h => ?_)).trans ?_
      · exact absurd ((hanti h).trans (mem_filter.1 hi).2) (not_le.2 hx)
      · rw [Fin.card_Ioi, Fin.val_rev]; omega
  subst hn
  refine ⟨fun j => (hT.eigenvectorBasis rfl j.rev : E), ?_, fun j => ⟨(hT.eigenvectorBasis rfl j.rev).2, ?_⟩⟩
  · exact ((hT.eigenvectorBasis rfl).orthonormal.comp _ Fin.rev_injective).comp_linearIsometry W.subtypeₗᵢ
  · rw [key]; exact congrArg Subtype.val (hT.apply_eigenvectorBasis rfl j.rev)

omit [FiniteDimensional ℂ E] in
/-- **The levels under an isometry.** -/
theorem lowest_iso {A : E →ₗ[ℂ] E} {B : F →ₗ[ℂ] F} {W : Submodule ℂ E} {W' : Submodule ℂ F} {U : E →ₗ[ℂ] F} (hn : ∀ v, ‖U v‖ = ‖v‖) (hm : W.map U = W') (hc : ∀ v ∈ W, B (U v) = U (A v)) (s : ℕ) :
    lowest B W' s = lowest A W s := by
  have hinj : Function.Injective U := (⟨U, hn⟩ : E →ₗᵢ[ℂ] F).injective
  have hin : ∀ v w, (inner ℂ (U v) (U w) : ℂ) = inner ℂ v w := fun v w => (⟨U, hn⟩ : E →ₗᵢ[ℂ] F).inner_map_map v w
  unfold lowest
  congr 1
  ext x
  constructor
  · rintro ⟨V, hV, hd, hf⟩
    have h1 : (V.comap U).map U = V := Submodule.map_comap_eq_of_le (hV.trans (hm ▸ LinearMap.map_le_range))
    refine ⟨V.comap U, ?_, ?_, fun v hv => ?_⟩
    · intro v hv
      obtain ⟨w, hw, e⟩ := Submodule.mem_map.1 (hm ▸ hV hv : U v ∈ W.map U)
      exact hinj e ▸ hw
    · rw [← hd, ← h1, Submodule.comap_map_eq_of_injective hinj]
      exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U hinj _))
    · have hvW : v ∈ W := by
        obtain ⟨w, hw, e⟩ := Submodule.mem_map.1 (hm ▸ hV hv : U v ∈ W.map U)
        exact hinj e ▸ hw
      have h2 := hf _ hv
      rwa [hc v hvW, hin, hn] at h2
  · rintro ⟨V, hV, hd, hf⟩
    refine ⟨V.map U, hm ▸ Submodule.map_mono hV, ?_, ?_⟩
    · rw [← hd]; exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U hinj _)).symm
    · rintro _ ⟨v, hv, rfl⟩
      rw [hc v (hV hv), hin, hn]; exact hf v hv

end PairingMeasurements.JointP
