/-
Helpers for `ThreeSpin.PencilForm`: general facts on ranks. The rank of a matrix with two colours, the
rank on a subspace through a basis, the rank of a real matrix over `ℂ`, and the semicontinuity of the
rank along a line of operators.
-/
import ThreeSpin.PencilFormSpec
import Mathlib.LinearAlgebra.Matrix.Rank

namespace ThreeSpin

namespace PForm

open Finset Matrix Module

section Blocks

set_option linter.unusedSectionVars false

variable {m₁ m₂ n₁ n₂ : Type} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]

/-- The rank of a block diagonal matrix. -/
lemma rank_blocks (B : Matrix m₁ n₁ ℂ) (C : Matrix m₂ n₂ ℂ) :
    (fromBlocks B 0 0 C).rank = B.rank + C.rank := by
  let e : ((m₁ → ℂ) × (m₂ → ℂ)) ≃ₗ[ℂ] (m₁ ⊕ m₂ → ℂ) := (LinearEquiv.sumArrowLequivProdArrow m₁ m₂ ℂ ℂ).symm
  let f : ((n₁ → ℂ) × (n₂ → ℂ)) ≃ₗ[ℂ] (n₁ ⊕ n₂ → ℂ) := (LinearEquiv.sumArrowLequivProdArrow n₁ n₂ ℂ ℂ).symm
  have h : (fromBlocks B 0 0 C).mulVecLin ∘ₗ f.toLinearMap =
      e.toLinearMap ∘ₗ (B.mulVecLin.prodMap C.mulVecLin) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, y⟩ := x
    change fromBlocks B 0 0 C *ᵥ Sum.elim x y = Sum.elim (B *ᵥ x) (C *ᵥ y)
    rw [fromBlocks_mulVec]; simp
  have h1 : LinearMap.range (fromBlocks B 0 0 C).mulVecLin =
      (LinearMap.range (B.mulVecLin.prodMap C.mulVecLin)).map e.toLinearMap := by
    rw [← LinearMap.range_comp, ← h, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [Matrix.rank, h1, LinearEquiv.finrank_map_eq, LinearMap.range_prodMap]
  let g : ↥((LinearMap.range B.mulVecLin).prod (LinearMap.range C.mulVecLin)) ≃ₗ[ℂ]
      ↥(LinearMap.range B.mulVecLin) × ↥(LinearMap.range C.mulVecLin) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [g.finrank_eq, finrank_prod]; rfl

end Blocks

section Colour

variable {n : Type} [Fintype n]

lemma rank_sub_le {m₀ n₀ : Type} [Fintype m₀] [Fintype n₀] (N : Matrix n n ℂ) (r : m₀ → n) (c : n₀ → n) :
    (N.submatrix r c).rank ≤ N.rank := by
  rw [← eRank_toNat_eq_rank, ← eRank_toNat_eq_rank]
  exact ENat.toNat_le_toNat (eRank_submatrix_le _ _ _)
    (ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card _))
      ((eRank_le_card_width _).trans (by rw [ENat.card_eq_coe_fintype_card])))

/-- The rank of a matrix that joins two colours. -/
lemma rank_bip (N : Matrix n n ℂ) (col : n → Bool) (h : ∀ p q, col p = col q → N p q = 0) :
    (N.submatrix (Subtype.val : {p // col p = true} → n) (Subtype.val : {p // col p = false} → n)).rank +
      (N.submatrix (Subtype.val : {p // col p = false} → n) (Subtype.val : {p // col p = true} → n)).rank ≤
      N.rank := by
  rw [← rank_blocks]
  refine le_trans (le_of_eq ?_) (rank_sub_le N
    (Sum.elim (Subtype.val : {p // col p = true} → n) (Subtype.val : {p // col p = false} → n))
    (Sum.elim (Subtype.val : {p // col p = false} → n) (Subtype.val : {p // col p = true} → n)))
  congr 1
  ext p q
  rcases p with p | p <;> rcases q with q | q <;> simp only [fromBlocks, of_apply, Sum.elim_inl, Sum.elim_inr,
    submatrix_apply, Matrix.zero_apply]
  · exact (h _ _ (p.2.trans q.2.symm)).symm
  · exact (h _ _ (p.2.trans q.2.symm)).symm

/-- The rank from an invertible square block. -/
lemma rank_ge_of_det {m₀ n₀ ι : Type} [Fintype m₀] [Fintype n₀] [Fintype ι] [DecidableEq ι]
    (N : Matrix m₀ n₀ ℂ) (r : ι → m₀) (c : ι → n₀) (h : (N.submatrix r c).det ≠ 0) : Fintype.card ι ≤ N.rank := by
  rw [← rank_of_det_ne_zero h, ← eRank_toNat_eq_rank, ← eRank_toNat_eq_rank]
  exact ENat.toNat_le_toNat (eRank_submatrix_le _ _ _)
    (ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card _))
      ((eRank_le_card_width _).trans (by rw [ENat.card_eq_coe_fintype_card])))

/-- The rank of an injective matrix. -/
lemma rank_of_inj {m₀ n₀ : Type} [Fintype m₀] [Fintype n₀] (N : Matrix m₀ n₀ ℂ)
    (h : ∀ w, N *ᵥ w = 0 → w = 0) : N.rank = Fintype.card n₀ := by
  have h1 : LinearMap.ker N.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro w hw; exact h w hw
  have h2 := N.mulVecLin.finrank_range_add_finrank_ker
  rw [h1, finrank_bot, add_zero, finrank_fintype_fun_eq_card] at h2
  exact h2

end Colour

section Basis

variable {E ι : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι]

/-- The rank of an operator on a subspace through a basis of it. -/
lemma finrank_map_basis {V : Submodule ℂ E} {t : ι → E} (h1 : LinearIndependent ℂ t)
    (h2 : Submodule.span ℂ (Set.range t) = V) (X : E →ₗ[ℂ] E) (N : Matrix ι ι ℂ)
    (h : ∀ q, X (t q) = ∑ p, N p q • t p) : finrank ℂ ↥(V.map X) = N.rank := by
  let Φ : (ι → ℂ) →ₗ[ℂ] E := Fintype.linearCombination ℂ t
  have hΦ : ∀ g, Φ g = ∑ p, g p • t p := fun g => Fintype.linearCombination_apply _ _ _
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro g hg
    have := Fintype.linearIndependent_iff.1 h1 g (by rw [← hΦ]; exact hg)
    exact (Submodule.mem_bot ℂ).2 (funext this)
  have hr : LinearMap.range Φ = V := by rw [← h2]; exact Fintype.range_linearCombination ℂ t
  have hc : X ∘ₗ Φ = Φ ∘ₗ N.mulVecLin := by
    refine LinearMap.ext fun g => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hΦ, hΦ, map_sum]
    simp only [map_smul, h, smul_sum, mulVecLin_apply, mulVec, dotProduct, sum_smul, smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [mul_comm]
  rw [← hr, ← LinearMap.range_comp, hc, LinearMap.range_comp, Matrix.rank]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Φ hinj _)).symm

end Basis

section Closed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Semicontinuity**: a bound for the rank at infinitely many points of a line holds on the line. -/
lemma finrank_line_le (V : Submodule ℂ E) (f g : E →ₗ[ℂ] E) {s : Set ℂ} (hs : s.Infinite) {r : ℕ}
    (h : ∀ H ∈ s, finrank ℂ ↥(V.map (f + H • g)) ≤ r) (H₀ : ℂ) : finrank ℂ ↥(V.map (f + H₀ • g)) ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  set W := V.map (f + H₀ • g) with hW
  set n := finrank ℂ ↥W with hn
  let b := stdOrthonormalBasis ℂ ↥W
  have hv : ∀ i, ∃ v ∈ V, (f + H₀ • g) v = b i := fun i => (b i).2
  choose v hv1 hv2 using hv
  let P : Matrix (Fin n) (Fin n) (Polynomial ℂ) := fun i j =>
    Polynomial.C (inner ℂ (b i : E) (f (v j))) + Polynomial.X * Polynomial.C (inner ℂ (b i : E) (g (v j)))
  have hP : ∀ H, P.det.eval H = (Matrix.of fun i j => inner ℂ (b i : E) ((f + H • g) (v j))).det := by
    intro H
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    change Polynomial.eval H (Polynomial.C (inner ℂ (b i : E) (f (v j))) +
      Polynomial.X * Polynomial.C (inner ℂ (b i : E) (g (v j)))) = inner ℂ (b i : E) (f (v j) + H • g (v j))
    rw [inner_add_right, inner_smul_right, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
  have h0 : P.det ≠ 0 := by
    intro h0
    have h1 := hP H₀
    have h2 : (Matrix.of fun i j => inner ℂ (b i : E) ((f + H₀ • g) (v j))) = 1 := by
      ext i j
      rw [of_apply, hv2, one_apply]
      exact b.inner_eq_ite i j
    rw [h0, h2, det_one, Polynomial.eval_zero] at h1
    exact zero_ne_one h1
  obtain ⟨H, hH, hne⟩ : ∃ H ∈ s, P.det.eval H ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 (Polynomial.eq_zero_of_infinite_isRoot _ (hs.mono hall))
  have hind : LinearIndependent ℂ fun j => (⟨(f + H • g) (v j), v j, hv1 j, rfl⟩ : ↥(V.map (f + H • g))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [hP] at hne
    have h3 := eq_zero_of_mulVec_eq_zero hne (v := c) (by
      ext i
      have h4 := congrArg (fun w : ↥(V.map (f + H • g)) => inner ℂ (b i : E) (w : E)) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right, Submodule.coe_zero,
        inner_zero_right] at h4
      rw [mulVec, dotProduct, Pi.zero_apply, ← h4]
      exact sum_congr rfl fun j _ => mul_comm _ _)
    exact fun i => congrFun h3 i
  have := hind.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact absurd (h H hH) (by omega)

end Closed

section Real

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A real matrix has the same nullity over `ℂ`. -/
lemma rank_ofReal (A : Matrix n n ℝ) : (A.map (fun x : ℝ => (x : ℂ))).rank = A.rank := by
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form A
  let φ : ℝ →+* ℂ := Complex.ofRealHom
  have hd : ∀ X : Matrix n n ℝ, IsUnit X → IsUnit (X.map φ).det := by
    intro X hX
    have h1 := (isUnit_iff_isUnit_det X).1 hX
    have h2 : (X.map φ).det = φ X.det := (RingHom.map_det φ X).symm
    rw [h2]; exact h1.map φ
  have h1 : V.map φ * A.map φ * U.map φ = (fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ) 0 0
      (0 : Matrix (Fin (Fintype.card n - A.rank)) (Fin (Fintype.card n - A.rank)) ℂ)).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
    ext i j
    rw [map_apply, submatrix_apply, submatrix_apply]
    rcases e i with x | x <;> rcases e j with y | y
    · change φ ((1 : Matrix (Fin A.rank) (Fin A.rank) ℝ) x y) = (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ) x y
      rw [one_apply, one_apply]; split_ifs <;> simp
    all_goals exact map_zero φ
  have h2 := congrArg Matrix.rank h1
  rw [rank_mul_eq_left_of_isUnit_det _ _ (hd U hU), rank_mul_eq_right_of_isUnit_det _ _ (hd V hV),
    rank_submatrix, rank_blocks, rank_one, rank_zero, add_zero, Fintype.card_fin] at h2
  exact h2

end Real

end PForm

end ThreeSpin
