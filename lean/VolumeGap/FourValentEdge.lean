/-
A vertex with an additional edge of spin `0`: the operators and the invariant space of the first four edges
are those of the four-valent vertex. Used for Theorem 3.1 of "The Volume Gap at Five-Valent Vertices".
-/
import VolumeGap.SpinRelabel

namespace VolumeGap

open Matrix Finset

/-- `IsInvEigenvalue` in terms of `mulVec`, at every valence. -/
lemma isInvEigenvalue_iff' {n : ℕ} (a : Fin n → ℕ) (A : Matrix (SpinIndex a) (SpinIndex a) ℂ) (μ : ℂ) :
    IsInvEigenvalue a A μ ↔
      ∃ ψ : SpinIndex a → ℂ, (∀ k, (∑ I, spinOn a I k) *ᵥ ψ = 0) ∧ ψ ≠ 0 ∧ A *ᵥ ψ = μ • ψ := by
  constructor
  · rintro ⟨ψ, h1, h2, h3⟩
    rw [mem_invariantSpace] at h1
    refine ⟨WithLp.ofLp ψ, fun k => congrArg WithLp.ofLp (h1 k), ?_, congrArg WithLp.ofLp h3⟩
    exact fun h => h2 (WithLp.ofLp_injective 2 h)
  · rintro ⟨ψ, h1, h2, h3⟩
    refine ⟨WithLp.toLp 2 ψ, ?_, ?_, congrArg (WithLp.toLp 2) h3⟩
    · rw [mem_invariantSpace]
      exact fun k => congrArg (WithLp.toLp 2) (h1 k)
    · exact fun h => h2 (WithLp.toLp_injective 2 h)

lemma spinMat_of_eq_zero {a : ℕ} (h : a = 0) (k : Fin 3) : spinMat a k = 0 := by
  subst h
  ext p q
  obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : q = 0 := Subsingleton.elim (α := Fin 1) _ _
  fin_cases k <;> simp [spinMat, spinPlus]

variable (b : Fin 5 → ℕ)

/-- The four-valent part of the spins. -/
abbrev firstFour : Fin 4 → ℕ := fun i => b i.castSucc

/-- The states of the vertex without the edge of spin `0`. -/
def dropEquiv (h : b (Fin.last 4) = 0) : SpinIndex b ≃ SpinIndex (firstFour b) where
  toFun p := fun i => p i.castSucc
  invFun p := Fin.snoc (α := fun I => Fin (b I + 1)) p 0
  left_inv p := by
    funext I
    refine Fin.lastCases ?_ (fun i => ?_) I
    · beta_reduce
      rw [Fin.snoc_last]
      have : (p (Fin.last 4) : ℕ) < b (Fin.last 4) + 1 := (p (Fin.last 4)).2
      exact Fin.ext (by rw [Fin.val_zero]; omega)
    · beta_reduce
      rw [Fin.snoc_castSucc]
  right_inv p := by
    funext i
    beta_reduce
    rw [Fin.snoc_castSucc]

variable {b} (h : b (Fin.last 4) = 0)

include h in
lemma spinOn_last (k : Fin 3) : spinOn b (Fin.last 4) k = 0 := by
  ext p q
  rw [spinOn, spinMat_of_eq_zero h]
  simp

lemma spinOn_castSucc (i : Fin 4) (k : Fin 3) :
    spinOn b i.castSucc k = (spinOn (firstFour b) i k).submatrix (dropEquiv b h) (dropEquiv b h) := by
  ext p q
  simp only [spinOn, submatrix_apply]
  have : (∀ L, L ≠ i.castSucc → p L = q L) ↔
      ∀ L, L ≠ i → dropEquiv b h p L = dropEquiv b h q L := by
    constructor
    · exact fun H L hL => H L.castSucc fun h' => hL (Fin.castSucc_injective _ h')
    · intro H L
      refine Fin.lastCases (fun _ => ?_) (fun l hl => ?_) L
      · have h1 : (p (Fin.last 4) : ℕ) < b (Fin.last 4) + 1 := (p (Fin.last 4)).2
        have h2 : (q (Fin.last 4) : ℕ) < b (Fin.last 4) + 1 := (q (Fin.last 4)).2
        exact Fin.ext (by omega)
      · exact H l fun h' => hl (by rw [h'])
  simp only [this]
  rfl

lemma tripleProduct_castSucc (I K L : Fin 4) : tripleProduct b I.castSucc K.castSucc L.castSucc =
    (tripleProduct (firstFour b) I K L).submatrix (dropEquiv b h) (dropEquiv b h) := by
  unfold tripleProduct
  simp only [spinOn_castSucc h, submatrix_mul_equiv]
  ext p q
  simp only [Matrix.sum_apply, submatrix_apply, Matrix.mul_apply, Matrix.sub_apply]
  refine sum_congr rfl fun k _ => ?_
  exact Equiv.sum_comp (dropEquiv b h) (fun x => spinOn (firstFour b) I k (dropEquiv b h p) x *
    (∑ j, spinOn (firstFour b) K (k + 1) x j * spinOn (firstFour b) L (k + 2) j (dropEquiv b h q) -
      ∑ j, spinOn (firstFour b) K (k + 2) x j * spinOn (firstFour b) L (k + 1) j (dropEquiv b h q)))

lemma tot_castSucc (k : Fin 3) : ∑ I, spinOn b I k =
    (∑ I, spinOn (firstFour b) I k).submatrix (dropEquiv b h) (dropEquiv b h) := by
  rw [Fin.sum_univ_castSucc, spinOn_last h, add_zero]
  ext p q
  simp only [spinOn_castSucc h, Matrix.sum_apply, submatrix_apply]

lemma drop_mulVec (M : Matrix (SpinIndex (firstFour b)) (SpinIndex (firstFour b)) ℂ)
    (ψ : SpinIndex (firstFour b) → ℂ) :
    M.submatrix (dropEquiv b h) (dropEquiv b h) *ᵥ (ψ ∘ dropEquiv b h) = (M *ᵥ ψ) ∘ dropEquiv b h := by
  rw [submatrix_mulVec_equiv]
  congr 2
  ext x; simp

/-- An edge of spin `0` does not change the eigenvalues on the invariant space. -/
theorem isInvEigenvalue_drop (A : Matrix (SpinIndex (firstFour b)) (SpinIndex (firstFour b)) ℂ) (μ : ℂ) :
    IsInvEigenvalue b (A.submatrix (dropEquiv b h) (dropEquiv b h)) μ ↔
      IsInvEigenvalue (firstFour b) A μ := by
  rw [isInvEigenvalue_iff', isInvEigenvalue_iff']
  have hinj : Function.Injective fun φ : SpinIndex (firstFour b) → ℂ => φ ∘ dropEquiv b h :=
    (dropEquiv b h).surjective.injective_comp_right
  constructor
  · rintro ⟨ψ, h1, h2, h3⟩
    obtain ⟨φ, rfl⟩ : ∃ φ, ψ = φ ∘ dropEquiv b h := ⟨ψ ∘ (dropEquiv b h).symm, by ext x; simp⟩
    refine ⟨φ, fun k => ?_, fun h' => h2 (by rw [h']; rfl), ?_⟩
    · have := h1 k
      rw [tot_castSucc h, drop_mulVec] at this
      exact hinj this
    · rw [drop_mulVec] at h3
      exact hinj h3
  · rintro ⟨φ, h1, h2, h3⟩
    refine ⟨φ ∘ dropEquiv b h, fun k => ?_, fun h' => h2 (hinj h'), ?_⟩
    · rw [tot_castSucc h, drop_mulVec, h1 k]; rfl
    · rw [drop_mulVec, h3]; rfl

end VolumeGap
