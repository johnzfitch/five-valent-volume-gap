/-
The dimension of a singular space is the multiplicity in the list of the positive singular values.
-/
import Separation.Converse
import HalfStrip.Levels

namespace Separation.ListDim

open HalfStrip Separation.Copy Module Filter Set

variable {G : Submodule ℝ (H × H)} {s : ℕ → ℝ} {σ : ℝ}

/-- The singular space is spanned by the vectors of the list. -/
theorem finrank_eq (h : IsSingularList G s) (hσ : 0 < σ) : {i | s i = σ}.Finite ∧ finrank ℝ (singularSpace G σ) = {i | s i = σ}.ncard := by
  classical
  obtain ⟨-, pos, top, f, g, of, og, h1, h2, h3⟩ := h
  have fin : {i | s i = σ}.Finite := by
    obtain ⟨n, hn⟩ := eventually_atTop.1 (top.eventually_gt_atTop σ)
    exact (finite_Iio n).subset fun i hi => by
      by_contra hc
      exact (hn i (not_lt.1 hc)).ne' hi
  refine ⟨fin, ?_⟩
  have : Fintype {i | s i = σ} := fin.fintype
  let b : {i | s i = σ} → H × H := fun i => (f i, g i)
  have hb : ∀ i, b i ∈ singularSpace G σ := fun i => Converse.mem_singularSpace.2 ⟨by have := h1 i; rwa [show s i = σ from i.2] at this, fun p hp => by have := h2 i p hp; rwa [show s i = σ from i.2] at this⟩
  have li : LinearIndependent ℝ b := by
    have h4 : LinearIndependent ℝ ((LinearMap.fst ℝ H H) ∘ b) := of.linearIndependent.comp _ Subtype.val_injective
    exact h4.of_comp _
  have sp : Submodule.span ℝ (range b) = singularSpace G σ := by
    refine le_antisymm (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i)) fun q hq => ?_
    set S := Submodule.span ℝ (range b) with hS
    let w : H × H := ∑ i : {i | s i = σ}, inner ℝ (f i) q.1 • b i
    have hw : w ∈ S := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hw' : w ∈ singularSpace G σ := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)
    have hd := Submodule.sub_mem _ hq hw'
    -- orthogonal to the other vectors
    have orth : ∀ q ∈ singularSpace G σ, ∀ j, s j ≠ σ → inner ℝ q.1 (f j) = 0 := fun q hq j hj => by
      obtain ⟨a1, a2⟩ := Converse.mem_singularSpace.1 hq
      have b1 := h2 j _ a1
      have b2 := a2 _ (h1 j)
      dsimp only at b1 b2
      rw [inner_smul_left] at b1 b2
      simp only [conj_trivial] at b1 b2
      rw [real_inner_comm q.2, real_inner_comm q.1] at b2
      have b3 : (s j - σ) * (s j + σ) * inner ℝ q.1 (f j) = 0 := by linear_combination σ * b2 - s j * b1
      exact (mul_eq_zero.1 b3).resolve_left (mul_ne_zero (sub_ne_zero.2 hj) (by have := pos j; positivity))
    have w1 : w.1 = ∑ i : {i | s i = σ}, inner ℝ (f i) q.1 • f i := by
      show (LinearMap.fst ℝ H H) w = _
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
    have z : ∀ j, inner ℝ (q - w).1 (f j) = 0 := fun j => by
      by_cases hj : s j = σ
      · rw [Prod.fst_sub, inner_sub_left, w1, sum_inner, Finset.sum_eq_single ⟨j, hj⟩]
        · rw [inner_smul_left, real_inner_self_eq_norm_sq, of.1 j, real_inner_comm]; simp
        · intro i _ hne
          rw [inner_smul_left, of.2 fun h => hne (Subtype.ext h), mul_zero]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      · exact orth _ hd j hj
    obtain ⟨a1, a2⟩ := Converse.mem_singularSpace.1 hd
    have c1 : σ • (q - w).2 = 0 := h3 _ a1 z
    have c2 := (smul_eq_zero.1 c1).resolve_left hσ.ne'
    have c3 := a2 _ a1
    dsimp only at c3
    rw [c1, inner_zero_left] at c3
    have c4 : (q - w).1 = 0 := inner_self_eq_zero.1 ((mul_eq_zero.1 c3.symm).resolve_left hσ.ne')
    rw [sub_eq_zero.1 (Prod.ext c4 c2 : q - w = 0)]; exact hw
  rw [← sp, finrank_span_eq_card li, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end Separation.ListDim
