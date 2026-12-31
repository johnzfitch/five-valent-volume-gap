/-
Relabelling the edges of a five-valent vertex: the operators and the invariant space of the spins
`a ∘ ρ` are those of the spins `a` (`isInvEigenvalue_relabel`), and at equal weights the normal form
does not change under the cyclic permutation of the four outer edges (`isInvEigenvalue_rotate`).
"The Volume Gap at Five-Valent Vertices", Proposition 4.5.
-/
import VolumeGap.SpinElements

namespace VolumeGap

open Matrix Finset Racah

/-- The states of the relabelled vertex. -/
def relabelEquiv5 (a : Fin 5 → ℕ) (ρ : Equiv.Perm (Fin 5)) : SpinIndex (a ∘ ρ) ≃ SpinIndex a :=
  Equiv.piCongrLeft (fun I => Fin (a I + 1)) ρ

lemma relabel_apply (a : Fin 5 → ℕ) (ρ : Equiv.Perm (Fin 5)) (p : SpinIndex (a ∘ ρ)) (I : Fin 5) :
    relabelEquiv5 a ρ p (ρ I) = p I :=
  Equiv.piCongrLeft_apply_apply (fun I => Fin (a I + 1)) ρ p I

variable (a : Fin 5 → ℕ) (ρ : Equiv.Perm (Fin 5))

lemma spinOn_relabel (I : Fin 5) (k : Fin 3) :
    spinOn (a ∘ ρ) I k = (spinOn a (ρ I) k).submatrix (relabelEquiv5 a ρ) (relabelEquiv5 a ρ) := by
  ext p q
  simp only [spinOn, submatrix_apply, relabel_apply]
  have : (∀ L, L ≠ ρ I → relabelEquiv5 a ρ p L = relabelEquiv5 a ρ q L) ↔ ∀ L, L ≠ I → p L = q L := by
    rw [← ρ.forall_congr_right]
    simp only [relabel_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  simp only [this]
  rfl

lemma tripleProduct_relabel (I K L : Fin 5) : tripleProduct (a ∘ ρ) I K L =
    (tripleProduct a (ρ I) (ρ K) (ρ L)).submatrix (relabelEquiv5 a ρ) (relabelEquiv5 a ρ) := by
  simp only [tripleProduct, spinOn_relabel, submatrix_mul_equiv, Fin.sum_univ_three]
  simp only [← submatrix_sub, ← Pi.sub_apply, submatrix_mul_equiv]
  rfl

lemma relabel_mulVec (M : Matrix (SpinIndex a) (SpinIndex a) ℂ) (ψ : SpinIndex a → ℂ) :
    M.submatrix (relabelEquiv5 a ρ) (relabelEquiv5 a ρ) *ᵥ (ψ ∘ relabelEquiv5 a ρ) = (M *ᵥ ψ) ∘ relabelEquiv5 a ρ := by
  rw [submatrix_mulVec_equiv]
  congr 2
  ext x; simp

lemma tot_relabel (k : Fin 3) :
    tot (a ∘ ρ) k = (tot a k).submatrix (relabelEquiv5 a ρ) (relabelEquiv5 a ρ) := by
  have : tot a k = ∑ I, spinOn a (ρ I) k := (Equiv.sum_comp ρ fun I => spinOn a I k).symm
  rw [this, tot]
  ext p q
  simp only [spinOn_relabel, Matrix.sum_apply, submatrix_apply]

/-- `IsInvEigenvalue` in terms of `mulVec`. -/
lemma isInvEigenvalue_iff (A : Matrix (SpinIndex a) (SpinIndex a) ℂ) (μ : ℂ) :
    IsInvEigenvalue a A μ ↔
      ∃ ψ : SpinIndex a → ℂ, (∀ k, tot a k *ᵥ ψ = 0) ∧ ψ ≠ 0 ∧ A *ᵥ ψ = μ • ψ := by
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

lemma isInvEigenvalue_relabel (A : Matrix (SpinIndex a) (SpinIndex a) ℂ) (μ : ℂ) :
    IsInvEigenvalue (a ∘ ρ) (A.submatrix (relabelEquiv5 a ρ) (relabelEquiv5 a ρ)) μ ↔ IsInvEigenvalue a A μ := by
  rw [isInvEigenvalue_iff, isInvEigenvalue_iff]
  have hinj : Function.Injective fun φ : SpinIndex a → ℂ => φ ∘ relabelEquiv5 a ρ :=
    (relabelEquiv5 a ρ).surjective.injective_comp_right
  constructor
  · rintro ⟨ψ, h1, h2, h3⟩
    obtain ⟨φ, rfl⟩ : ∃ φ, ψ = φ ∘ relabelEquiv5 a ρ := ⟨ψ ∘ (relabelEquiv5 a ρ).symm, by ext x; simp⟩
    refine ⟨φ, fun k => ?_, fun h => h2 (by rw [h]; rfl), ?_⟩
    · have := h1 k
      rw [tot_relabel, relabel_mulVec] at this
      exact hinj this
    · rw [relabel_mulVec] at h3
      exact hinj h3
  · rintro ⟨φ, h1, h2, h3⟩
    refine ⟨φ ∘ relabelEquiv5 a ρ, fun k => ?_, fun h => h2 (hinj h), ?_⟩
    · rw [tot_relabel, relabel_mulVec, h1]; rfl
    · rw [relabel_mulVec, h3]; rfl

/-- `J₁·((J₂ + J₄) × (J₃ + J₅))` vanishes on invariant vectors. -/
lemma cyclic_on_inv {ψ : SpinIndex a → ℂ} (h : ∀ k, tot a k *ᵥ ψ = 0) :
    (tripleProduct a 0 1 2 + tripleProduct a 0 3 4) *ᵥ ψ =
      (tripleProduct a 0 2 3 + tripleProduct a 0 4 1) *ᵥ ψ := by
  let E : Matrix (SpinIndex a) Unit ℂ := of fun x _ => ψ x
  have hE : ∀ M : Matrix (SpinIndex a) (SpinIndex a) ℂ, ∀ x, (M * E) x () = (M *ᵥ ψ) x :=
    fun M x => rfl
  have cc : ∀ {I K : Fin 5}, I ≠ K → Comm (spinOn a I) (spinOn a K) := spinOn_Comm a
  have ang : ∀ {I K : Fin 5}, I ≠ K → IsAng (spinOn a I + spinOn a K) := by
    intro I K hIK
    have : IsVec (spinOn a I + spinOn a K) (spinOn a I + spinOn a K) :=
      ((spinOn_isAng a I).isVec.add_left (cc hIK.symm)).add
        (by rw [add_comm (spinOn a I)]; exact (spinOn_isAng a K).isVec.add_left (cc hIK))
    exact fun k => (this k).2.1
  have c2 : ∀ {I K L : Fin 5}, I ≠ K → I ≠ L → Comm (spinOn a I) (spinOn a K + spinOn a L) :=
    fun h1 h2 => Comm.symm' (Comm.add_left' (cc h1.symm) (cc h2.symm))
  have key := triple_on_inv a (s := spinOn a 0) (j := spinOn a 1 + spinOn a 3)
    (k := spinOn a 2 + spinOn a 4) (l := 0) (E := E) (ang (by decide)) (ang (by decide))
    (Comm.add_left' (c2 (by decide) (by decide)) (c2 (by decide) (by decide)))
    (c2 (by decide) (by decide)) (c2 (by decide) (by decide))
    (fun k l => by simp) (fun k l => by simp) (fun k => by
      have h1 : tot a k * E = 0 := by ext x u; exact congrFun (h k) x
      rw [tot, Fin.sum_univ_five] at h1
      rw [← sub_eq_zero, ← h1]
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.add_mul, add_zero]
      abel)
  have h0 : dot (0 : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ)
      (cross (spinOn a 1 + spinOn a 3) (spinOn a 2 + spinOn a 4)) = 0 := by
    simp [dot_eq]
  rw [h0, Matrix.zero_mul, neg_zero] at key
  have hx : dot (spinOn a 0) (cross (spinOn a 1 + spinOn a 3) (spinOn a 2 + spinOn a 4)) =
      (tripleProduct a 0 1 2 + tripleProduct a 0 3 4) -
        (tripleProduct a 0 2 3 + tripleProduct a 0 4 1) := by
    have e1 : ∀ k l, spinOn a 3 k * spinOn a 2 l = spinOn a 2 l * spinOn a 3 k :=
      fun k l => cc (by decide) k l
    have e2 : ∀ k l, spinOn a 1 k * spinOn a 4 l = spinOn a 4 l * spinOn a 1 k :=
      fun k l => cc (by decide) k l
    simp only [tripleProduct, dot, cross, Pi.add_apply, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_add, add_mul, mul_sub, e1, e2]
    abel
  rw [hx] at key
  ext x
  have := congrFun (congrFun key x) ()
  rw [hE, sub_mulVec] at this
  exact sub_eq_zero.1 this

/-- The cyclic permutation of the four outer edges. -/
def rot : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 3, 4, 1]
  invFun := ![0, 4, 1, 2, 3]
  left_inv := by decide
  right_inv := by decide

/-- At equal weights the cyclic permutation of the outer edges does not change the spectrum. -/
theorem isInvEigenvalue_rotate (t : ℝ) (μ : ℂ) :
    IsInvEigenvalue (a ∘ rot) (Complex.I • normalForm t t (a ∘ rot)) μ ↔
      IsInvEigenvalue a (Complex.I • normalForm t t a) μ := by
  have h1 : Complex.I • normalForm t t (a ∘ rot) =
      ((Complex.I * (-4 * Complex.I) * t) •
        (tripleProduct a 0 2 3 + tripleProduct a 0 4 1)).submatrix (relabelEquiv5 a rot) (relabelEquiv5 a rot) := by
    rw [normalForm, tripleProduct_relabel, tripleProduct_relabel, ← smul_add, smul_smul, smul_smul]
    rfl
  have h2 : Complex.I • normalForm t t a = (Complex.I * (-4 * Complex.I) * t) •
      (tripleProduct a 0 1 2 + tripleProduct a 0 3 4) := by
    rw [normalForm, ← smul_add, smul_smul, smul_smul]
  rw [h1, isInvEigenvalue_relabel, h2, isInvEigenvalue_iff, isInvEigenvalue_iff]
  refine exists_congr fun ψ => and_congr_right fun hψ => ?_
  rw [smul_mulVec, smul_mulVec, cyclic_on_inv a hψ]

end VolumeGap
