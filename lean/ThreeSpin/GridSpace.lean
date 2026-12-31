/-
Lemma 2.1 of "The Three-Spin Limit of the Five-Valent Volume Operator": the space of three spins as the
tensor product of the pair `(1, 2)` and the spin `3`, and `IsUzEigenvalue` in terms of `mulVec`.
-/
import ThreeSpin.GridPair

namespace ThreeSpin

open Matrix Finset VolumeGap VolumeGap.Racah
open scoped Kronecker

variable (a : Fin 3 → ℕ)

/-- The states of the three spins as an iterated product. -/
def threeEquiv : SpinIndex a ≃ (Fin (a 0 + 1) × Fin (a 1 + 1)) × Fin (a 2 + 1) where
  toFun p := ((p 0, p 1), p 2)
  invFun q := fun I => match I with
    | 0 => q.1.1
    | 1 => q.1.2
    | 2 => q.2
  left_inv p := by funext I; fin_cases I <;> rfl
  right_inv q := rfl

lemma spinOn_zero_eq (k : Fin 3) : spinOn a 0 k =
    (jB (a 0) (a 1) k ⊗ₖ (1 : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ)).submatrix (threeEquiv a)
      (threeEquiv a) := by
  ext p q
  simp only [spinOn, submatrix_apply, kroneckerMap_apply, one_apply, threeEquiv, Equiv.coe_fn_mk, jB]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  by_cases h0 : p 0 = q 0 <;> by_cases h1 : p 1 = q 1 <;> by_cases h2 : p 2 = q 2 <;>
    simp [h0, h1, h2]

lemma spinOn_one_eq (k : Fin 3) : spinOn a 1 k =
    (jC (a 0) (a 1) k ⊗ₖ (1 : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ)).submatrix (threeEquiv a)
      (threeEquiv a) := by
  ext p q
  simp only [spinOn, submatrix_apply, kroneckerMap_apply, one_apply, threeEquiv, Equiv.coe_fn_mk, jC]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  by_cases h0 : p 0 = q 0 <;> by_cases h1 : p 1 = q 1 <;> by_cases h2 : p 2 = q 2 <;>
    simp [h0, h1, h2]

lemma spinOn_two_eq (k : Fin 3) : spinOn a 2 k =
    ((1 : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (Fin (a 0 + 1) × Fin (a 1 + 1)) ℂ) ⊗ₖ
      spinMat (a 2) k).submatrix (threeEquiv a) (threeEquiv a) := by
  ext p q
  simp only [spinOn, submatrix_apply, kroneckerMap_apply, one_apply, threeEquiv, Equiv.coe_fn_mk,
    Prod.mk.injEq]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  by_cases h0 : p 0 = q 0 <;> by_cases h1 : p 1 = q 1 <;> by_cases h2 : p 2 = q 2 <;>
    simp [h0, h1, h2]

/-- The third component of the total angular momentum. -/
noncomputable def totZ : Matrix (SpinIndex a) (SpinIndex a) ℂ := ∑ I, spinOn a I 2

lemma totZ_eq : totZ a = (pairJ (a 0) (a 1) 2 ⊗ₖ (1 : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ) +
    (1 : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (Fin (a 0 + 1) × Fin (a 1 + 1)) ℂ) ⊗ₖ
      spinMat (a 2) 2).submatrix (threeEquiv a) (threeEquiv a) := by
  rw [totZ, Fin.sum_univ_three, spinOn_zero_eq, spinOn_one_eq, spinOn_two_eq, pairJ_eq, Pi.add_apply,
    add_kronecker]
  rfl

/-- `2U` in terms of the pair and the third spin. -/
lemma uz_eq : (2 : ℂ) • uz a =
    (((2 : ℂ) • cross (jB (a 0) (a 1)) (jC (a 0) (a 1)) 2) ⊗ₖ
        (1 : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ) +
      Complex.I • (jPlus (pairJ (a 0) (a 1)) ⊗ₖ (spinPlus (a 2))ᴴ -
        (jPlus (pairJ (a 0) (a 1)))ᴴ ⊗ₖ spinPlus (a 2))).submatrix
      (threeEquiv a) (threeEquiv a) := by
  have hrep : IsRep (pairJ (a 0) (a 1)) := (spinMat_isRep _).tens (spinMat_isRep _)
  have h1 : uz a = (cross (jB (a 0) (a 1)) (jC (a 0) (a 1)) 2 ⊗ₖ
        (1 : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ) +
      (pairJ (a 0) (a 1) 0 ⊗ₖ spinMat (a 2) 1 - pairJ (a 0) (a 1) 1 ⊗ₖ spinMat (a 2) 0)).submatrix
      (threeEquiv a) (threeEquiv a) := by
    simp only [uz, crossZ, spinOn_zero_eq, spinOn_one_eq, spinOn_two_eq, submatrix_mul_equiv,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [cross_two, pairJ_eq, Pi.add_apply, Pi.add_apply]
    ext p q
    simp only [submatrix_apply, Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]
    ring
  rw [h1, hrep.plus_conj, (eq_of_plus_minus (pairJ (a 0) (a 1))).1,
    (eq_of_plus_minus (pairJ (a 0) (a 1))).2, spinMat_zero, spinMat_one]
  ext p q
  simp only [submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    kroneckerMap_apply, smul_eq_mul]
  have hI : (1 / (2 * Complex.I) : ℂ) = -(Complex.I / 2) := by
    rw [one_div, mul_inv, Complex.inv_I]; ring
  rw [hI]
  ring

/-- `IsUzEigenvalue` in terms of `mulVec`. -/
lemma isUzEigenvalue_iff_mulVec {a : Fin 3 → ℕ} {M : ℤ} {μ : ℝ} : IsUzEigenvalue a M μ ↔
    ∃ ψ : SpinIndex a → ℂ, totZ a *ᵥ ψ = ((M : ℂ) / 2) • ψ ∧ ψ ≠ 0 ∧ uz a *ᵥ ψ = (μ : ℂ) • ψ := by
  constructor
  · rintro ⟨ψ, h1, h2, h3⟩
    refine ⟨WithLp.ofLp ψ, ?_, fun h => h2 (WithLp.ofLp_injective 2 h), congrArg WithLp.ofLp h3⟩
    rw [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1
    exact congrArg WithLp.ofLp h1
  · rintro ⟨ψ, h1, h2, h3⟩
    refine ⟨WithLp.toLp 2 ψ, ?_, fun h => h2 (WithLp.toLp_injective 2 h),
      congrArg (WithLp.toLp 2) h3⟩
    rw [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact congrArg (WithLp.toLp 2) h1

end ThreeSpin
