/-
Helpers for `VolumeGap.Pencil`: the slices of a vector of the five-valent vertex along the first leg, and
the reduction of `T` on the invariant space to `-(L·U)` on the highest-weight vectors of four legs.
-/
import VolumeGap.PencilThree
import VolumeGap.NormalForm

namespace VolumeGap

namespace PencilAux

open Finset Matrix Racah Module
open scoped Kronecker

set_option linter.unusedSectionVars false

section Slice

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] {S : ℕ}
  (e : ι ≃ Fin (S + 1) × X)

/-- The slices along the first leg. -/
def slice : EuclideanSpace ℂ ι ≃ₗ[ℂ] (Fin (S + 1) → EuclideanSpace ℂ X) where
  toFun ψ i := WithLp.toLp 2 fun x => ψ (e.symm (i, x))
  invFun φ := WithLp.toLp 2 fun q => φ (e q).1 (e q).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := by ext q; simp
  right_inv φ := by ext i x; simp

lemma slice_apply (ψ : EuclideanSpace ℂ ι) (i : Fin (S + 1)) (x : X) :
    slice e ψ i x = ψ (e.symm (i, x)) := rfl

/-- An operator on the other legs. -/
def rest (Q : Matrix X X ℂ) : Matrix ι ι ℂ := ((1 : Matrix (Fin (S + 1)) (Fin (S + 1)) ℂ) ⊗ₖ Q).submatrix e e

/-- An operator on the first leg. -/
def first (A : Matrix (Fin (S + 1)) (Fin (S + 1)) ℂ) : Matrix ι ι ℂ :=
  (A ⊗ₖ (1 : Matrix X X ℂ)).submatrix e e

lemma slice_rest (Q : Matrix X X ℂ) (ψ : EuclideanSpace ℂ ι) (i : Fin (S + 1)) :
    slice e (toEuclideanLin (rest e Q) ψ) i = toEuclideanLin Q (slice e ψ i) := by
  ext x
  rw [slice_apply, op_apply, op_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [rest, kroneckerMap_apply, one_apply, slice_apply]

lemma slice_first (A : Matrix (Fin (S + 1)) (Fin (S + 1)) ℂ) (ψ : EuclideanSpace ℂ ι) (i : Fin (S + 1)) :
    slice e (toEuclideanLin (first e A) ψ) i = act A (slice e ψ) i := by
  ext x
  rw [slice_apply, op_apply, ← e.symm.sum_comp, Fintype.sum_prod_type, act, WithLp.ofLp_sum,
    Finset.sum_apply]
  simp [first, kroneckerMap_apply, one_apply, slice_apply]

lemma rest_mul (P Q : Matrix X X ℂ) : rest e P * rest e Q = rest e (P * Q) := by
  rw [rest, rest, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]; rfl

lemma rest_add (P Q : Matrix X X ℂ) : rest e (P + Q) = rest e P + rest e Q := by
  rw [rest, kronecker_add]; rfl

lemma rest_smul (c : ℂ) (Q : Matrix X X ℂ) : rest e (c • Q) = c • rest e Q := by
  rw [rest, kronecker_smul]; rfl

lemma rest_sub (P Q : Matrix X X ℂ) : rest e (P - Q) = rest e P - rest e Q := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Q, rest_add, rest_smul, neg_one_smul, ← sub_eq_add_neg]

lemma first_rest (A : Matrix (Fin (S + 1)) (Fin (S + 1)) ℂ) (Q : Matrix X X ℂ) :
    first e A * rest e Q = rest e Q * first e A := by
  rw [first, rest, submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp

end Slice

variable (S n : ℕ) (a : Fin 3 → ℕ)

/-- The five spins. -/
abbrev sp : Fin 5 → ℕ := ![S, a 0, a 1, a 2, n]

/-- The states of the vertex, with the first and the last leg split off. -/
def legs : SpinIndex (sp S n a) ≃ Fin (S + 1) × (SpinIndex a × Fin (n + 1)) where
  toFun q := (q 0, (fun I => match I with
    | 0 => q 1
    | 1 => q 2
    | 2 => q 3), q 4)
  invFun r := fun I => match I with
    | 0 => r.1
    | 1 => r.2.1 0
    | 2 => r.2.1 1
    | 3 => r.2.1 2
    | 4 => r.2.2
  left_inv q := by funext I; fin_cases I <;> rfl
  right_inv r := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext I; fin_cases I <;> rfl

lemma legs_fst_eq (p q : SpinIndex (sp S n a)) :
    (legs S n a p).2.1 = (legs S n a q).2.1 ↔ p 1 = q 1 ∧ p 2 = q 2 ∧ p 3 = q 3 := by
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [IsEmpty.forall_iff, and_true]
  rfl

lemma spinOn_first (k : Fin 3) : spinOn (sp S n a) 0 k = first (legs S n a) (spinMat S k) := by
  ext p q
  simp only [spinOn, first, submatrix_apply, kroneckerMap_apply, one_apply, Prod.ext_iff, legs_fst_eq,
    mul_ite, mul_one, mul_zero]
  refine if_congr ?_ rfl rfl
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  constructor
  · intro h
    exact ⟨⟨h.2.1 (by decide), h.2.2.1 (by decide), h.2.2.2.1 (by decide)⟩, h.2.2.2.2 (by decide)⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨fun h => absurd rfl h, fun _ => h1, fun _ => h2, fun _ => h3, fun _ => h4⟩

lemma spinOn_last (k : Fin 3) : spinOn (sp S n a) 4 k = rest (legs S n a) (up5 n (spinMat n k)) := by
  ext p q
  have e : rest (legs S n a) (up5 n (spinMat n k)) p q =
      if p 0 = q 0 ∧ (p 1 = q 1 ∧ p 2 = q 2 ∧ p 3 = q 3) then spinMat n k (p 4) (q 4) else 0 := by
    simp only [rest, submatrix_apply, kroneckerMap_apply, one_apply, legs_fst_eq, ite_mul, one_mul,
      zero_mul, ite_and]
    rfl
  rw [e]
  refine if_congr ?_ rfl rfl
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  constructor
  · intro h
    exact ⟨h.1 (by decide), h.2.1 (by decide), h.2.2.1 (by decide), h.2.2.2.1 (by decide)⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨fun _ => h0, fun _ => h1, fun _ => h2, fun _ => h3, fun h => absurd rfl h⟩

lemma rest_up3_apply (A : Matrix (SpinIndex a) (SpinIndex a) ℂ) (p q : SpinIndex (sp S n a)) :
    rest (legs S n a) (up3 n A) p q =
      if p 0 = q 0 ∧ p 4 = q 4 then A (legs S n a p).2.1 (legs S n a q).2.1 else 0 := by
  change _ = if (legs S n a p).1 = (legs S n a q).1 ∧ (legs S n a p).2.2 = (legs S n a q).2.2 then
    A (legs S n a p).2.1 (legs S n a q).2.1 else 0
  simp only [rest, submatrix_apply, kroneckerMap_apply, one_apply, ite_mul, one_mul, zero_mul, ite_and,
    mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

lemma spinOn_mid (k : Fin 3) :
    spinOn (sp S n a) 1 k = rest (legs S n a) (up3 n (spinOn a 0 k)) ∧
    spinOn (sp S n a) 2 k = rest (legs S n a) (up3 n (spinOn a 1 k)) ∧
    spinOn (sp S n a) 3 k = rest (legs S n a) (up3 n (spinOn a 2 k)) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext p q <;> rw [rest_up3_apply] <;> unfold spinOn <;> rw [← ite_and] <;>
    refine if_congr ?_ rfl rfl <;> simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  · constructor
    · intro h
      exact ⟨⟨h.1 (by decide), h.2.2.2.2 (by decide)⟩, fun h => absurd rfl h,
        fun _ => h.2.2.1 (by decide), fun _ => h.2.2.2.1 (by decide)⟩
    · rintro ⟨⟨h0, h4⟩, -, h2, h3⟩
      exact ⟨fun _ => h0, fun h => absurd rfl h, fun _ => h2 (by decide), fun _ => h3 (by decide),
        fun _ => h4⟩
  · constructor
    · intro h
      exact ⟨⟨h.1 (by decide), h.2.2.2.2 (by decide)⟩, fun _ => h.2.1 (by decide),
        fun h => absurd rfl h, fun _ => h.2.2.2.1 (by decide)⟩
    · rintro ⟨⟨h0, h4⟩, h1, -, h3⟩
      exact ⟨fun _ => h0, fun _ => h1 (by decide), fun h => absurd rfl h, fun _ => h3 (by decide),
        fun _ => h4⟩
  · constructor
    · intro h
      exact ⟨⟨h.1 (by decide), h.2.2.2.2 (by decide)⟩, fun _ => h.2.1 (by decide),
        fun _ => h.2.2.1 (by decide), fun h => absurd rfl h⟩
    · rintro ⟨⟨h0, h4⟩, h1, h2, -⟩
      exact ⟨fun _ => h0, fun _ => h1 (by decide), fun _ => h2 (by decide), fun h => absurd rfl h,
        fun _ => h4⟩

lemma total_eq (k : Fin 3) : ∑ I, spinOn (sp S n a) I k =
    first (legs S n a) (spinMat S k) + rest (legs S n a) (four n (gT a) k) := by
  obtain ⟨h1, h2, h3⟩ := spinOn_mid S n a k
  rw [Fin.sum_univ_five, spinOn_first, h1, h2, h3, spinOn_last, four_apply, gT, Fin.sum_univ_three,
    up3_add, up3_add, rest_add, rest_add, rest_add]
  abel

/-- The part of `T` on legs `1` to `4`: `J₁·U`. -/
lemma triple_eq : tripleProduct (sp S n a) 0 1 2 + (tripleProduct (sp S n a) 0 1 3 +
      tripleProduct (sp S n a) 0 2 3) =
    ∑ k, rest (legs S n a) (up3 n (uT a k)) * first (legs S n a) (spinMat S k) := by
  simp only [tripleProduct, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← first_rest, ← spinOn_first]
  simp only [(spinOn_mid S n a _).1, (spinOn_mid S n a _).2.1, (spinOn_mid S n a _).2.2, rest_mul,
    up3_mul, ← rest_sub, ← up3_sub, ← mul_add, ← rest_add, ← up3_add]
  congr 3
  simp only [uT, Pi.add_apply, cross]
  abel

/-- **Step 1** for the vertex. -/
theorem finrank_vertex (μ : ℂ) {Hz : Submodule ℂ (EuclideanSpace ℂ (SpinIndex a × Fin (n + 1)))}
    (hHz : ∀ h, h ∈ Hz ↔ toEuclideanLin (jPlus (four n (gT a))) h = 0 ∧
      toEuclideanLin (four n (gT a) 2) h = ((S : ℂ) / 2) • h ∧
      toEuclideanLin (dot (fun k => up3 n (uT a k)) (four n (gT a))) h = -(μ • h)) :
    finrank ℂ ↥(invariantSpace (sp S n a) ⊓
        LinearMap.ker (toEuclideanLin (tripleProduct (sp S n a) 0 1 2 +
          tripleProduct (sp S n a) 0 3 4) - μ • LinearMap.id)) = finrank ℂ ↥Hz := by
  set W := invariantSpace (sp S n a) ⊓ LinearMap.ker (toEuclideanLin (tripleProduct (sp S n a) 0 1 2 +
          tripleProduct (sp S n a) 0 3 4) - μ • LinearMap.id) with hWdef
  have C := core_three a S n
  have hinv : ∀ ψ, ψ ∈ invariantSpace (sp S n a) ↔ ∀ k i, act (spinMat S k) (slice (legs S n a) ψ) i +
      toEuclideanLin (four n (gT a) k) (slice (legs S n a) ψ i) = 0 := by
    intro ψ
    rw [mem_invariantSpace]
    refine forall_congr' fun k => ?_
    rw [total_eq, ← (slice (legs S n a)).map_eq_zero_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, slice_first, slice_rest]
    rfl
  have hT : ∀ ψ ∈ invariantSpace (sp S n a), ∀ i,
      slice (legs S n a) (toEuclideanLin (tripleProduct (sp S n a) 0 1 2 +
          tripleProduct (sp S n a) 0 3 4) ψ) i =
        -toEuclideanLin (dot (fun k => up3 n (uT a k)) (four n (gT a))) (slice (legs S n a) ψ i) := by
    intro ψ hψ i
    rw [map_add, LinearMap.add_apply, ← collapse _ hψ, ← LinearMap.add_apply, ← map_add, triple_eq,
      dot, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, Finset.sum_apply,
      ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [op_mul, slice_rest, slice_first, op_mul, ← map_neg]
    congr 1
    exact eq_neg_of_add_eq_zero_left ((hinv ψ).1 hψ k i)
  have hW : ∀ φ : Fin (S + 1) → EuclideanSpace ℂ (SpinIndex a × Fin (n + 1)),
      φ ∈ W.map (slice (legs S n a)).toLinearMap ↔
      (∀ k i, act (spinMat S k) φ i + (fun k => (toEuclideanLin (four n (gT a) k) :
        Module.End ℂ (EuclideanSpace ℂ (SpinIndex a × Fin (n + 1))))) k (φ i) = 0) ∧
      ∀ i, toEuclideanLin (dot (fun k => up3 n (uT a k)) (four n (gT a))) (φ i) = -(μ • φ i) := by
    intro φ
    obtain ⟨ψ, rfl⟩ := (slice (legs S n a)).surjective φ
    have e : slice (legs S n a) ψ ∈ W.map (slice (legs S n a)).toLinearMap ↔ ψ ∈ W :=
      
      ⟨fun ⟨_, hx, h⟩ => (slice (legs S n a)).injective h ▸ hx, fun h => ⟨ψ, h, rfl⟩⟩
    rw [e, hWdef, Submodule.mem_inf, hinv]
    refine and_congr_right fun h => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, ← (slice (legs S n a)).injective.eq_iff,
      funext_iff]
    refine forall_congr' fun i => ?_
    rw [hT ψ ((hinv ψ).2 h), neg_eq_iff_eq_neg]
    rfl
  rw [(LinearEquiv.submoduleMap (slice (legs S n a)) W).finrank_eq]
  refine finrank_leg (Z := toEuclideanLin (four n (gT a) 2)) (P := toEuclideanLin (jPlus (four n (gT a))))
    (M := toEuclideanLin (jMinus (four n (gT a)))) rfl ?_ ?_ C.hL C.adjL C.DM μ hW hHz
  · rw [jPlus, map_add, map_smul]
  · rw [jMinus, map_sub, map_smul]

end PencilAux

end VolumeGap
