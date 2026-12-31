/-
Helpers for `ThreeSpin.PencilForm`: the reflection `M → -M`, `H → -H̄` of the pencil (`rank_reflect`), and
Theorem A.1 for equal parities.
-/
import ThreeSpin.PencilFormPerm
import ThreeSpin.PencilFormEqual

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux
open scoped ComplexConjugate

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ}

lemma inner_adj {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (v w : EuclideanSpace ℂ n) :
    inner ℂ v (op Xᴴ w) = inner ℂ (op X v) w := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

lemma rank_adj_le {X : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h2 : ∀ v ∈ V a M, op Xᴴ v ∈ V a M) :
    finrank ℂ ↥((V a M).map (op Xᴴ)) ≤ finrank ℂ ↥((V a M).map (op X)) := by
  have h3 := finrank_map_ker (op X) (V a M)
  have h4 : (V a M).map (op Xᴴ) ⊓ (V a M ⊓ LinearMap.ker (op X)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨⟨w, hw, rfl⟩, -, h⟩
    have h0 : op X (op Xᴴ w) = 0 := h
    have := inner_adj X (op Xᴴ w) w
    rw [h0, inner_zero_left] at this
    exact inner_self_eq_zero.1 this
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq ((V a M).map (op Xᴴ)) (V a M ⊓ LinearMap.ker (op X))
  rw [h4, finrank_bot, add_zero] at h5
  have h6 : (V a M).map (op Xᴴ) ⊔ (V a M ⊓ LinearMap.ker (op X)) ≤ V a M := by
    refine sup_le ?_ inf_le_left
    rintro _ ⟨w, hw, rfl⟩; exact h2 w hw
  have h7 := Submodule.finrank_mono h6
  omega

lemma rank_adj {X : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h1 : ∀ v ∈ V a M, op X v ∈ V a M)
    (h2 : ∀ v ∈ V a M, op Xᴴ v ∈ V a M) :
    finrank ℂ ↥((V a M).map (op Xᴴ)) = finrank ℂ ↥((V a M).map (op X)) := by
  refine le_antisymm (rank_adj_le h2) ?_
  have := rank_adj_le (a := a) (M := M) (X := Xᴴ) (by rwa [conjTranspose_conjTranspose])
  rwa [conjTranspose_conjTranspose] at this

lemma gT_rev (k : Fin 3) : (gT a k).submatrix (revAll a) (revAll a) = rs k • gT a k := by
  have : (gT a k).submatrix (revAll a) (revAll a) = ∑ I, (spinOn a I k).submatrix (revAll a) (revAll a) := by
    ext p q; simp only [gT, submatrix_apply, Matrix.sum_apply]
  rw [this]
  simp only [spinOn_rev, ← smul_sum]; rfl

lemma sq_rev : (sq a).submatrix (revAll a) (revAll a) = sq a := by
  have : (sq a).submatrix (revAll a) (revAll a) =
      (gT a 0).submatrix (revAll a) (revAll a) * (gT a 0).submatrix (revAll a) (revAll a) +
      (gT a 1).submatrix (revAll a) (revAll a) * (gT a 1).submatrix (revAll a) (revAll a) +
      (gT a 2).submatrix (revAll a) (revAll a) * (gT a 2).submatrix (revAll a) (revAll a) := by
    simp only [submatrix_mul_equiv]; rw [sq, dot_eq]; rfl
  rw [this]
  simp only [gT_rev, sq, dot_eq]
  simp [rs]

lemma U_rev : (uT a 2).submatrix (revAll a) (revAll a) = -uT a 2 := by
  have : (uT a 2).submatrix (revAll a) (revAll a) = (crossZ a 0 1).submatrix (revAll a) (revAll a) +
      (crossZ a 0 2).submatrix (revAll a) (revAll a) + (crossZ a 1 2).submatrix (revAll a) (revAll a) := rfl
  rw [this, crossZ_rev, crossZ_rev, crossZ_rev]
  change _ = -uz a
  rw [uz]; abel

lemma K_rev : (tripleProduct a 0 1 2).submatrix (revAll a) (revAll a) = tripleProduct a 0 1 2 := by
  have : (tripleProduct a 0 1 2).submatrix (revAll a) (revAll a) = ∑ k : Fin 3,
      (spinOn a 0 k).submatrix (revAll a) (revAll a) *
        ((spinOn a 1 (k + 1)).submatrix (revAll a) (revAll a) * (spinOn a 2 (k + 2)).submatrix (revAll a) (revAll a) -
        (spinOn a 1 (k + 2)).submatrix (revAll a) (revAll a) * (spinOn a 2 (k + 1)).submatrix (revAll a) (revAll a)) := by
    simp only [submatrix_mul_equiv]
    ext p q
    simp only [tripleProduct, submatrix_apply, Matrix.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_apply, mul_apply, ← (revAll a).sum_comp]
    rfl
  rw [this, tripleProduct]
  simp only [spinOn_rev]
  refine sum_congr rfl fun k _ => ?_
  fin_cases k <;> simp [rs, mul_sub, mul_add] <;> abel

lemma lM_rev (H : ℂ) : (lM a H).submatrix (revAll a) (revAll a) = (lM a (-conj H))ᴴ := by
  have hU : (uT a 2)ᴴ = uT a 2 := uT_herm (a := a) 2
  have e1 : (lM a H).submatrix (revAll a) (revAll a) = H • (uT a 2).submatrix (revAll a) (revAll a) +
      ((tripleProduct a 0 1 2).submatrix (revAll a) (revAll a) - (1 / 2 : ℂ) •
        ((sq a).submatrix (revAll a) (revAll a) * (uT a 2).submatrix (revAll a) (revAll a) -
          (uT a 2).submatrix (revAll a) (revAll a) * (sq a).submatrix (revAll a) (revAll a))) := by
    simp only [submatrix_mul_equiv]; rfl
  rw [e1, U_rev, K_rev, sq_rev, lM_lX, lX]
  simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, hU]
  rw [show (sq a)ᴴ = sq a from sq_herm, show (tripleProduct a 0 1 2)ᴴ = tripleProduct a 0 1 2 from K_herm]
  simp only [map_neg, map_div₀, map_one, Complex.conj_conj, RCLike.star_def]
  rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
  simp only [mul_neg, neg_mul]
  module

lemma V_rev (v : E a) : relE (revAll a) v ∈ V a (-M) ↔ v ∈ V a M := by
  have h2 : op (gT a 2) (relE (revAll a) v) = -relE (revAll a) (op (gT a 2) v) := by
    rw [← relE_op, gT_rev]
    simp [rs]
  rw [mem_V, mem_V, h2, ← map_neg, ← map_smul, (relE (revAll a)).injective.eq_iff]
  push_cast
  constructor <;> intro h
  · have := congrArg Neg.neg h; rw [neg_neg] at this; rw [this]; module
  · rw [h]; module

/-- **The reflection of the pencil.** -/
theorem rank_reflect (H : ℂ) : finrank ℂ ↥((V a M).map (op (lM a H))) =
    finrank ℂ ↥((V a (-M)).map (op (lM a (-conj H)))) := by
  have e : lM a H = ((lM a H).submatrix (revAll a) (revAll a)).submatrix (revAll a).symm (revAll a).symm := by
    ext p q; simp
  rw [← rank_relE (M := M) (M' := -M) (revAll a) V_rev (lM a H), lM_rev]
  refine rank_adj (fun v hv => lM_mem _ hv) fun v hv => ?_
  rw [← lM_rev]
  have hv' : relE (revAll a) ((relE (revAll a)).symm v) = v := (relE (revAll a)).apply_symm_apply v
  rw [← hv', relE_op, V_rev]
  exact lM_mem _ ((V_rev _).1 (by rwa [hv']))

lemma rank_U_reflect : finrank ℂ ↥((V a M).map (op (uT a 2))) = finrank ℂ ↥((V a (-M)).map (op (uT a 2))) := by
  rw [← rank_relE (M := M) (M' := -M) (revAll a) V_rev (uT a 2), U_rev, map_neg, Submodule.map_neg]

/-- It suffices to look below the lattice. -/
lemma rank_of_off (h : ∀ (M : ℤ) (H : ℂ), Off a H →
      finrank ℂ ↥((V a M).map (op (uT a 2))) ≤ finrank ℂ ↥((V a M).map (op (lM a H)))) (M : ℤ) {H : ℂ}
    (hH : ¬∃ k : ℕ, k ≤ a 0 + a 1 + a 2 ∧ H = -((a 0 + a 1 + a 2 : ℕ) : ℂ) / 2 + k) :
    finrank ℂ ↥((V a M).map (op (uT a 2))) ≤ finrank ℂ ↥((V a M).map (op (lM a H))) := by
  by_cases h1 : Off a H
  · exact h M H h1
  · rw [Off] at h1
    push Not at h1
    obtain ⟨n, hn⟩ := h1
    rw [rank_reflect, rank_U_reflect]
    refine h _ _ fun k hk => hH ⟨n, ?_, hn⟩
    rw [hn] at hk
    simp only [map_add, map_neg, map_div₀, Complex.conj_natCast] at hk
    rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2] at hk
    have h2 : ((a 0 + a 1 + a 2 : ℕ) : ℂ) = ((n + k : ℕ) : ℂ) := by push_cast at hk ⊢; linear_combination hk
    have h3 : a 0 + a 1 + a 2 = n + k := by exact_mod_cast h2
    omega

/-- Sorting three spins of equal parity. -/
lemma exists_sort (h1 : (a 0 + a 1) % 2 = 0) (h2 : (a 2 + a 0) % 2 = 0) : ∃ τ : Equiv.Perm (Fin 3),
    a (τ 2) ≤ a (τ 0) ∧ a (τ 0) ≤ a (τ 1) ∧ ∀ i, a i % 2 = a 0 % 2 := by
  have hs := Tuple.monotone_sort a
  refine ⟨Tuple.sort a * finRotate 3, ?_, ?_, ?_⟩
  · exact hs (by decide : (0 : Fin 3) ≤ 1)
  · exact hs (by decide : (1 : Fin 3) ≤ 2)
  · intro i; fin_cases i <;> simp <;> omega

/-- Theorem A.1 for equal parities. -/
theorem rank_equal' (h1 : (a 0 + a 1) % 2 = 0) (h2 : (a 2 + a 0) % 2 = 0) (M : ℤ) {H : ℂ} (hH : Off a H) :
    finrank ℂ ↥((V a M).map (op (uT a 2))) ≤ finrank ℂ ↥((V a M).map (op (lM a H))) := by
  obtain ⟨τ, k1, k2, hpar⟩ := exists_sort h1 h2
  have hsum : a (τ 0) + a (τ 1) + a (τ 2) = a 0 + a 1 + a 2 := by
    have := Equiv.sum_comp τ a; rwa [Fin.sum_univ_three, Fin.sum_univ_three] at this
  have p0 := hpar (τ 0)
  have p1 := hpar (τ 1)
  have p2 := hpar (τ 2)
  have h := rank_equal (a := a ∘ τ) (M := M) (H := H) (by simp only [Function.comp_apply]; omega)
    (by simp only [Function.comp_apply]; omega) k1 k2 (fun n hn => hH n (by
      rw [← hsum]; exact hn))
  rwa [((same_perm τ a) M).1 H, ((same_perm τ a) M).2] at h

end PForm

end ThreeSpin
