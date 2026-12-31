/-
The recoupling basis of `VolumeGap.SpinDecomp` on the space of a five-valent vertex: an orthonormal
basis of the invariant space, numbered by the sites of the grid, of joint eigenvectors of
`(J₂ + J₃)²` and `(J₄ + J₅)²` (`exists_site_basis`).
-/
import VolumeGap.SpinDecomp

namespace VolumeGap

open Matrix Finset
open scoped Kronecker

variable (a : Fin 5 → ℕ)

/-- The states of the vertex as an iterated product. -/
def fiveEquiv : SpinIndex a ≃ Five (a 0) (a 1) (a 2) (a 3) (a 4) where
  toFun p := (p 0, (p 1, p 2), (p 3, p 4))
  invFun q := fun I => match I with
    | 0 => q.1
    | 1 => q.2.1.1
    | 2 => q.2.1.2
    | 3 => q.2.2.1
    | 4 => q.2.2.2
  left_inv p := by funext I; fin_cases I <;> rfl
  right_inv q := rfl

/-- The angular momentum of the pair `(2, 3)`. -/
noncomputable def opK (k : Fin 3) : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  spinOn a 1 k + spinOn a 2 k

/-- The angular momentum of the pair `(4, 5)`. -/
noncomputable def opL (k : Fin 3) : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  spinOn a 3 k + spinOn a 4 k

lemma spinOn_zero_eq (k : Fin 3) : spinOn a 0 k =
    ((spinMat (a 0) k) ⊗ₖ (1 : Matrix ((Fin (a 1 + 1) × Fin (a 2 + 1)) × (Fin (a 3 + 1) × Fin (a 4 + 1)))
      _ ℂ)).submatrix (fiveEquiv a) (fiveEquiv a) := by
  ext p q
  simp only [spinOn, submatrix_apply, kroneckerMap_apply, one_apply, fiveEquiv, Equiv.coe_fn_mk,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  congr 1
  simp [Fin.forall_fin_succ, and_assoc]

lemma opK_eq (k : Fin 3) : opK a k =
    (pairK (a 0) (a 1) (a 2) (a 3) (a 4) k).submatrix (fiveEquiv a) (fiveEquiv a) := by
  ext p q
  simp only [opK, Matrix.add_apply, spinOn, submatrix_apply, pairK, tens, kroneckerMap_apply, one_apply,
    fiveEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  by_cases h0 : p 0 = q 0 <;> by_cases h1 : p 1 = q 1 <;> by_cases h2 : p 2 = q 2 <;>
    by_cases h3 : p 3 = q 3 <;> by_cases h4 : p 4 = q 4 <;> simp [h0, h1, h2, h3, h4]

lemma opL_eq (k : Fin 3) : opL a k =
    (pairL (a 0) (a 1) (a 2) (a 3) (a 4) k).submatrix (fiveEquiv a) (fiveEquiv a) := by
  ext p q
  simp only [opL, Matrix.add_apply, spinOn, submatrix_apply, pairL, tens, kroneckerMap_apply, one_apply,
    fiveEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  by_cases h0 : p 0 = q 0 <;> by_cases h1 : p 1 = q 1 <;> by_cases h2 : p 2 = q 2 <;>
    by_cases h3 : p 3 = q 3 <;> by_cases h4 : p 4 = q 4 <;> simp [h0, h1, h2, h3, h4]

lemma sum_spinOn_eq (k : Fin 3) : ∑ I, spinOn a I k =
    (total (a 0) (a 1) (a 2) (a 3) (a 4) k).submatrix (fiveEquiv a) (fiveEquiv a) := by
  have h : ∑ I, spinOn a I k = spinOn a 0 k + opK a k + opL a k := by
    rw [Fin.sum_univ_five, opK, opL]; abel
  rw [h, spinOn_zero_eq, opK_eq, opL_eq]
  have : total (a 0) (a 1) (a 2) (a 3) (a 4) k = (spinMat (a 0) k) ⊗ₖ 1 +
      pairK (a 0) (a 1) (a 2) (a 3) (a 4) k + pairL (a 0) (a 1) (a 2) (a 3) (a 4) k := by
    rw [total, tens, pairK, pairL, add_assoc, ← kronecker_add]; rfl
  rw [this]; rfl

/-- **The recoupling basis** on the space of the vertex. -/
theorem exists_site_basis :
    ∃ e : gridSite (a 0) (a 1) (a 2) (a 3) (a 4) → SpinIndex a → ℂ,
      (∀ p k, (∑ I, spinOn a I k) *ᵥ e p = 0) ∧
      (∀ p, star (e p) ⬝ᵥ e p = 1) ∧ (∀ p q, p ≠ q → star (e p) ⬝ᵥ e q = 0) ∧
      (∀ φ, (∀ k, (∑ I, spinOn a I k) *ᵥ φ = 0) → φ = ∑ p, (star (e p) ⬝ᵥ φ) • e p) ∧
      (∀ p, casimir (opK a) *ᵥ e p = casZ p.1.1 • e p) ∧
      (∀ p, casimir (opL a) *ᵥ e p = casZ p.1.2 • e p) := by
  obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := exists_site_basis_five (a 0) (a 1) (a 2) (a 3) (a 4)
  have hm : ∀ (M : Matrix _ _ ℂ) (v : Five (a 0) (a 1) (a 2) (a 3) (a 4) → ℂ),
      M.submatrix (fiveEquiv a) (fiveEquiv a) *ᵥ (v ∘ fiveEquiv a) = (M *ᵥ v) ∘ fiveEquiv a := by
    intro M v
    rw [submatrix_mulVec_equiv]
    congr 2
  have hd : ∀ v w : Five (a 0) (a 1) (a 2) (a 3) (a 4) → ℂ,
      star (v ∘ fiveEquiv a) ⬝ᵥ (w ∘ fiveEquiv a) = star v ⬝ᵥ w := fun v w =>
    Equiv.sum_comp (fiveEquiv a) fun x => star v x * w x
  have hc : ∀ (M : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ) (N : Fin 3 → Matrix _ _ ℂ),
      (∀ k, M k = (N k).submatrix (fiveEquiv a) (fiveEquiv a)) →
      casimir M = (casimir N).submatrix (fiveEquiv a) (fiveEquiv a) := by
    intro M N h
    simp only [casimir, h, submatrix_mul_equiv, Fin.sum_univ_three]
    rfl
  refine ⟨fun p => e p ∘ fiveEquiv a, fun p k => ?_, fun p => ?_, fun p q hpq => ?_,
    fun φ hφ => ?_, fun p => ?_, fun p => ?_⟩
  · rw [sum_spinOn_eq, hm, h1]; rfl
  · rw [hd, h2]
  · rw [hd, h3 p q hpq]
  · have hφ' : φ = (φ ∘ (fiveEquiv a).symm) ∘ fiveEquiv a := by ext x; simp
    have h7 := h4 (φ ∘ (fiveEquiv a).symm) fun k => by
      have := hφ k
      rw [sum_spinOn_eq, hφ', hm] at this
      ext x
      have := congrFun this ((fiveEquiv a).symm x)
      simpa using this
    have h8 : ∀ p, star (e p ∘ fiveEquiv a) ⬝ᵥ φ = star (e p) ⬝ᵥ (φ ∘ (fiveEquiv a).symm) :=
      fun p => by conv_lhs => rw [hφ', hd]
    simp only [h8]
    conv_lhs => rw [hφ', h7]
    ext x
    simp [Finset.sum_apply]
  · rw [hc _ _ (opK_eq a), hm, h5]; rfl
  · rw [hc _ _ (opL_eq a), hm, h6]; rfl

end VolumeGap
