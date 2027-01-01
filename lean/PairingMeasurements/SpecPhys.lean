/-
The frozen counts and levels of a sector in terms of the matrix in coordinates.
-/
import PairingMeasurements.SpecCoord

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

variable {n : ℕ} {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An isometry onto a subspace that respects two forms. -/
structure Iso (T : V →ₗ[ℂ] V) (A : E →ₗ[ℂ] E) (W : Submodule ℂ E) (Ξ : V →ₗ[ℂ] E) : Prop where
  norm : ∀ v, ‖Ξ v‖ = ‖v‖
  mem : ∀ v, Ξ v ∈ W
  surj : ∀ x ∈ W, ∃ v, Ξ v = x
  form : ∀ v, (inner ℂ (Ξ v) (A (Ξ v))).re = (inner ℂ v (T v)).re

variable {T : V →ₗ[ℂ] V} {A : E →ₗ[ℂ] E} {W : Submodule ℂ E} {Ξ : V →ₗ[ℂ] E}

omit [FiniteDimensional ℂ V] in
lemma Iso.inj (h : Iso T A W Ξ) : Function.Injective Ξ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  rw [← norm_eq_zero, ← h.norm, hv, norm_zero]

omit [FiniteDimensional ℂ V] in
/-- The subspaces correspond to each other. -/
lemma Iso.sub (h : Iso T A W Ξ) (k : ℕ) (x : ℝ) : (∃ U ≤ W, finrank ℂ U = k ∧ ∀ v ∈ U, (inner ℂ v (A v)).re ≤ x * ‖v‖ ^ 2) ↔ ∃ U : Submodule ℂ V, finrank ℂ U = k ∧ ∀ v ∈ U, (inner ℂ v (T v)).re ≤ x * ‖v‖ ^ 2 := by
  constructor
  · rintro ⟨U, hU, hk, hf⟩
    refine ⟨U.comap Ξ, ?_, fun v hv => by rw [← h.form, ← h.norm]; exact hf _ hv⟩
    have e : (U.comap Ξ).map Ξ = U := Submodule.map_comap_eq_of_le fun x hx => by
      obtain ⟨v, hv⟩ := h.surj x (hU hx); exact ⟨v, hv⟩
    have e2 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ξ h.inj (U.comap Ξ))
    rw [e] at e2; rw [e2, hk]
  · rintro ⟨U, hk, hf⟩
    refine ⟨U.map Ξ, ?_, ?_, ?_⟩
    · rintro _ ⟨v, -, rfl⟩; exact h.mem v
    · rw [← hk]; exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ξ h.inj _)).symm
    · rintro _ ⟨v, hv, rfl⟩
      rw [h.form, h.norm]; exact hf v hv

variable {w : OrthonormalBasis (Fin n) ℂ V} {e : Fin n → ℝ}

/-- **The count is the number of eigenvalues.** -/
theorem Iso.count (h : Iso T A W Ξ) (hd : Dia T w e) (x : ℝ) : countBelow A W x = (univ.filter fun j => e j ≤ x).card := by
  unfold countBelow
  simp only [h.sub]
  refine IsGreatest.csSup_eq ⟨⟨spec w _, finrank_spec _, fun v hv => hd.spec_le (fun j hj => (mem_filter.1 hj).2) hv⟩, ?_⟩
  rintro k ⟨U, rfl, hU⟩
  exact hd.dim_le hU

/-- A lower bound of all energies. -/
lemma Iso.bdd (h : Iso T A W Ξ) (hd : Dia T w e) (s : ℕ) : BddBelow {x | ∃ U ≤ W, finrank ℂ U = s + 1 ∧ ∀ v ∈ U, (inner ℂ v (A v)).re ≤ x * ‖v‖ ^ 2} := by
  have hn : ∃ b, ∀ j, b ≤ e j := by
    by_cases h0 : Nonempty (Fin n)
    · obtain ⟨j, hj⟩ := Finite.exists_min e; exact ⟨e j, hj⟩
    · exact ⟨0, fun j => absurd ⟨j⟩ h0⟩
  obtain ⟨b, hb⟩ := hn
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨U, hU, hf⟩ := (h.sub _ x).1 hx
  by_contra hc
  have h1 := hd.dim_le hf
  rw [filter_eq_empty_iff.2 fun j _ => by push Not; exact lt_of_lt_of_le (not_le.1 hc) (hb j), card_empty] at h1
  omega

/-- The level from above. -/
theorem Iso.lowest_le (h : Iso T A W Ξ) (hd : Dia T w e) {s : ℕ} {x : ℝ} (hx : ∃ U : Submodule ℂ V, finrank ℂ U = s + 1 ∧ ∀ v ∈ U, (inner ℂ v (T v)).re ≤ x * ‖v‖ ^ 2) : lowest A W s ≤ x :=
  csInf_le (h.bdd hd s) ((h.sub _ x).2 hx)

/-- The level from below. -/
theorem Iso.le_lowest (h : Iso T A W Ξ) (hd : Dia T w e) {s : ℕ} (hs : s + 1 ≤ n) {y : ℝ} (hy : ∀ x < y, (univ.filter fun j => e j ≤ x).card ≤ s) : y ≤ lowest A W s := by
  refine le_csInf ?_ fun x hx => ?_
  · obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := s + 1) (by rw [card_univ, Fintype.card_fin]; exact hs)
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨j, hj⟩ := Finite.exists_max e
    exact ⟨e j, (h.sub _ _).2 ⟨spec w J, by rw [finrank_spec, hJ], fun v hv => hd.spec_le (fun i _ => hj i) hv⟩⟩
  · obtain ⟨U, hU, hf⟩ := (h.sub _ x).1 hx
    by_contra hc
    have h1 := hd.dim_le hf
    have h2 := hy x (not_le.1 hc)
    omega

variable {S : ℕ} {d : Fin 4 → ℕ} {b : ℕ} {H : ℤ}


end PairingMeasurements.Spec
