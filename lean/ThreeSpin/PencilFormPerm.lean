/-
Helpers for `ThreeSpin.PencilForm`: the ranks of `U_z` and of `ℒ(H)` do not depend on the order of the
three spins (`rank_perm`), and the reflection `M → -M`, `H → -H̄` (`rank_reflect`).
-/
import ThreeSpin.PencilFormRank
import ThreeSpin.PencilFormHops
import VolumeGap.NormalFormAlgebra

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux
open scoped Kronecker

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ}

variable (a) in
/-- `H U + K - [G², U] / 2`. -/
noncomputable def lX (H : ℂ) (U K : Matrix (SpinIndex a) (SpinIndex a) ℂ) :
    Matrix (SpinIndex a) (SpinIndex a) ℂ := H • U + (K - (1 / 2 : ℂ) • (sq a * U - U * sq a))

lemma lM_lX (H : ℂ) : lM a H = lX a H (uT a 2) (tripleProduct a 0 1 2) := rfl

/-- The states of the relabelled spins. -/
noncomputable def relE (e : SpinIndex b ≃ SpinIndex a) : E a ≃ₗ[ℂ] E b :=
  (WithLp.linearEquiv 2 ℂ (SpinIndex a → ℂ)).trans
    ((LinearEquiv.funCongrLeft ℂ ℂ e).trans (WithLp.linearEquiv 2 ℂ (SpinIndex b → ℂ)).symm)

lemma relE_op {b : Fin 3 → ℕ} (e : SpinIndex b ≃ SpinIndex a) (X : Matrix (SpinIndex a) (SpinIndex a) ℂ) (v : E a) :
    op (X.submatrix e e) (relE e v) = relE e (op X v) :=
  congrArg (WithLp.toLp 2) (equiv_mulVec e X (WithLp.ofLp v))

lemma rank_relE {b : Fin 3 → ℕ} (e : SpinIndex b ≃ SpinIndex a) {M' : ℤ}
    (hV : ∀ v, relE e v ∈ V b M' ↔ v ∈ V a M) (X : Matrix (SpinIndex a) (SpinIndex a) ℂ) :
    finrank ℂ ↥((V b M').map (op (X.submatrix e e))) = finrank ℂ ↥((V a M).map (op X)) := by
  have h1 : V b M' = (V a M).map (relE e).toLinearMap := by
    ext w
    constructor
    · intro hw
      refine ⟨(relE e).symm w, (hV _).1 ?_, (relE e).apply_symm_apply w⟩
      rwa [LinearEquiv.apply_symm_apply]
    · rintro ⟨v, hv, rfl⟩; exact (hV v).2 hv
  have h2 : (op (X.submatrix e e)) ∘ₗ (relE e).toLinearMap = (relE e).toLinearMap ∘ₗ (op X) :=
    LinearMap.ext fun v => relE_op e X v
  rw [h1, ← Submodule.map_comp, h2, Submodule.map_comp]
  exact LinearEquiv.finrank_map_eq _ _

/-- A conjugation that preserves the weight. -/
lemma rank_conj {Q X Y : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h1 : Q * Q = 1) (h2 : gT a 2 * Q = Q * gT a 2)
    (h3 : Q * X = Y * Q) : finrank ℂ ↥((V a M).map (op Y)) = finrank ℂ ↥((V a M).map (op X)) := by
  have hQ : ∀ v, op Q (op Q v) = v := fun v => by rw [← op_mul, h1, op_one]
  have hV : V a M = (V a M).map (op Q) := by
    ext w
    constructor
    · intro hw; exact ⟨op Q w, V_stable h2 hw, hQ w⟩
    · rintro ⟨v, hv, rfl⟩; exact V_stable h2 hv
  have hc : op Y ∘ₗ op Q = op Q ∘ₗ op X := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← op_mul, ← op_mul, h3]
  have hinj : Function.Injective (op Q) := fun x y h => by rw [← hQ x, h, hQ]
  conv_lhs => rw [hV]
  rw [← Submodule.map_comp, hc, Submodule.map_comp]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm

/-! ### The order of the spins -/

section Relabel

variable (σ : Equiv.Perm (Fin 3))

lemma gT_relabel (k : Fin 3) : gT (a ∘ σ) k = (gT a k).submatrix (relabel3 a σ) (relabel3 a σ) := by
  have : gT a k = ∑ I, spinOn a (σ I) k := (Equiv.sum_comp σ fun I => spinOn a I k).symm
  rw [gT, this]
  ext p q
  simp only [Matrix.sum_apply, submatrix_apply, spinOn_relabel3]

lemma sub_mul' (e : SpinIndex (a ∘ σ) ≃ SpinIndex a) (X Y : Matrix (SpinIndex a) (SpinIndex a) ℂ) :
    X.submatrix e e * Y.submatrix e e = (X * Y).submatrix e e := submatrix_mul_equiv _ _ _ _ _

lemma sq_relabel : sq (a ∘ σ) = (sq a).submatrix (relabel3 a σ) (relabel3 a σ) := by
  simp only [sq, dot_eq, gT_relabel, sub_mul']
  rfl

lemma uT_relabel : uT (a ∘ σ) 2 = (crossZ a (σ 0) (σ 1) + crossZ a (σ 0) (σ 2) + crossZ a (σ 1) (σ 2)).submatrix
    (relabel3 a σ) (relabel3 a σ) := by
  change uz (a ∘ σ) = _
  rw [uz, crossZ_relabel3, crossZ_relabel3, crossZ_relabel3]
  rfl

lemma triple_relabel : tripleProduct (a ∘ σ) 0 1 2 = (tripleProduct a (σ 0) (σ 1) (σ 2)).submatrix
    (relabel3 a σ) (relabel3 a σ) := by
  rw [tripleProduct, tripleProduct]
  simp only [spinOn_relabel3, sub_mul']
  ext p q
  simp only [Matrix.sum_apply, submatrix_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_apply, mul_apply, ← (relabel3 a σ).sum_comp]
  rfl

lemma lM_relabel (H : ℂ) : lM (a ∘ σ) H = (lX a H (crossZ a (σ 0) (σ 1) + crossZ a (σ 0) (σ 2) +
    crossZ a (σ 1) (σ 2)) (tripleProduct a (σ 0) (σ 1) (σ 2))).submatrix (relabel3 a σ) (relabel3 a σ) := by
  rw [lM_lX, lX, uT_relabel, triple_relabel, sq_relabel, sub_mul', sub_mul']
  rfl

lemma V_relabel (v : E a) : relE (relabel3 a σ) v ∈ V (a ∘ σ) M ↔ v ∈ V a M := by
  rw [mem_V, mem_V, gT_relabel, relE_op, ← map_smul]
  exact (relE (relabel3 a σ)).injective.eq_iff

end Relabel

/-- The ranks of `ℒ(H)` and of `U_z` agree for two orders. -/
def SameRank (a b : Fin 3 → ℕ) : Prop := ∀ M : ℤ,
  (∀ H, finrank ℂ ↥((V a M).map (op (lM a H))) = finrank ℂ ↥((V b M).map (op (lM b H)))) ∧
    finrank ℂ ↥((V a M).map (op (uT a 2))) = finrank ℂ ↥((V b M).map (op (uT b 2)))

/-- Reversing the order. -/
lemma same_swap02 (a : Fin 3 → ℕ) : SameRank (a ∘ Equiv.swap (0 : Fin 3) 2) a := by
  intro M
  have hneg : ∀ X : Matrix (SpinIndex a) (SpinIndex a) ℂ, finrank ℂ ↥((V a M).map (op (-X))) =
      finrank ℂ ↥((V a M).map (op X)) := fun X => by rw [map_neg, Submodule.map_neg]
  have hu : crossZ a (Equiv.swap (0 : Fin 3) 2 0) (Equiv.swap (0 : Fin 3) 2 1) +
      crossZ a (Equiv.swap (0 : Fin 3) 2 0) (Equiv.swap (0 : Fin 3) 2 2) +
      crossZ a (Equiv.swap (0 : Fin 3) 2 1) (Equiv.swap (0 : Fin 3) 2 2) = -uT a 2 := by
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      crossZ_symm (a := a) (I := 1) (K := 2) (by decide),
      crossZ_symm (a := a) (I := 0) (K := 2) (by decide),
      crossZ_symm (a := a) (I := 0) (K := 1) (by decide)]
    change _ = -uz a
    rw [uz]; abel
  have hk : tripleProduct a (Equiv.swap (0 : Fin 3) 2 0) (Equiv.swap (0 : Fin 3) 2 1)
      (Equiv.swap (0 : Fin 3) 2 2) = -tripleProduct a 0 1 2 := by
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), tripleProduct_cycle a (by decide) (by decide),
      tripleProduct_cycle a (by decide) (by decide), tripleProduct_swap a (by decide)]
  refine ⟨fun H => ?_, ?_⟩
  · have e : lX a H (-uT a 2) (-tripleProduct a 0 1 2) = -lM a H := by
      rw [lM_lX, lX, lX, mul_neg, neg_mul]
      module
    rw [lM_relabel, rank_relE _ (V_relabel _), hu, hk, e, hneg]
  · rw [uT_relabel, rank_relE _ (V_relabel _), hu, hneg]

/-- Exchanging the first two spins. -/
lemma same_swap01 (a : Fin 3 → ℕ) : SameRank (a ∘ Equiv.swap (0 : Fin 3) 1) a := by
  intro M
  obtain ⟨R, r1, r2, r3, r4, r5⟩ := exists_sign (a 0) (a 1)
  set J := pairJ (a 0) (a 1) with hJ
  set C := cross (jB (a 0) (a 1)) (jC (a 0) (a 1)) with hC
  have hrep : IsRep J := (spinMat_isRep _).tens (spinMat_isRep _)
  have j0 : J 0 = (1 / 2 : ℂ) • (jPlus J + (jPlus J)ᴴ) := by
    rw [hrep.plus_conj, jPlus, jMinus]; module
  have j1 : J 1 = (-(Complex.I / 2)) • (jPlus J - (jPlus J)ᴴ) := by
    rw [hrep.plus_conj, jPlus, jMinus]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  have q0 : R * J 0 = J 0 * R := by
    rw [j0, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, r3, r4]
  have q1 : R * J 1 = J 1 * R := by
    rw [j1, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, r3, r4]
  have hv : IsVec J C := ThreeSpin.isVec_cross (jB_isAng _ _) (jC_isAng _ _) (jB_jC _ _)
  obtain ⟨-, -, v2, -, -, -, v6⟩ := vec_rules hv
  have c2 : R * C 2 = -(C 2 * R) := by
    have : (2 : ℂ) • (R * C 2) = (2 : ℂ) • (-(C 2 * R)) := by
      rw [← mul_smul_comm, r5, smul_mul_assoc, smul_neg]
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) this
  have c2' : ∀ X, R * (C 2 * X) = -(C 2 * (R * X)) := fun X => by
    rw [← mul_assoc, c2, neg_mul, mul_assoc]
  have q0' : ∀ X, R * (J 0 * X) = J 0 * (R * X) := fun X => by rw [← mul_assoc, q0, mul_assoc]
  have q1' : ∀ X, R * (J 1 * X) = J 1 * (R * X) := fun X => by rw [← mul_assoc, q1, mul_assoc]
  have e0 : C 0 = (-Complex.I) • (J 1 * C 2 - C 2 * J 1) := by
    rw [v2]; match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  have e1 : C 1 = (-Complex.I) • (C 2 * J 0 - J 0 * C 2) := by
    rw [v6]; match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  have c0 : R * C 0 = -(C 0 * R) := by
    rw [e0, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, q1', c2, c2', q1, mul_assoc, mul_assoc]
    simp only [mul_neg]; module
  have c1 : R * C 1 = -(C 1 * R) := by
    rw [e1, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, q0', c2, c2', q0, mul_assoc, mul_assoc]
    simp only [mul_neg]; module
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (SpinIndex a) (SpinIndex a) ℂ, Q = kr R 1 := ⟨_, rfl⟩
  have hQQ : Q * Q = 1 := by
    rw [hQ, kr_mul, r1, Matrix.one_mul, kr, one_kronecker_one, submatrix_one_equiv]
  have krneg : ∀ X Y, kr (a := a) (-X) Y = -kr X Y := fun X Y => by
    ext p q; simp only [kr, Matrix.neg_apply, submatrix_apply, kroneckerMap_apply, neg_mul]
  have hcomm : ∀ {X} (Y), R * X = X * R → Q * kr X Y = kr X Y * Q := fun Y h => by
    rw [hQ, kr_mul, kr_mul, h, Matrix.one_mul, Matrix.mul_one]
  have hanti : ∀ {X} (Y), R * X = -(X * R) → Q * kr X Y = -(kr X Y * Q) := fun Y h => by
    rw [hQ, kr_mul, kr_mul, h, Matrix.one_mul, Matrix.mul_one, krneg]
  have hG : ∀ k, Q * gT a k = gT a k * Q := by
    intro k
    have h1 : Q * kr (a := a) 1 (spinMat (a 2) k) = kr 1 (spinMat (a 2) k) * Q :=
      hcomm _ (by rw [Matrix.one_mul, Matrix.mul_one])
    rw [gT_kr, mul_add, add_mul, h1]
    congr 1
    fin_cases k
    · exact hcomm _ q0
    · exact hcomm _ q1
    · exact hcomm _ r2
  have hsq : Q * sq a = sq a * Q := by
    have hh : ∀ k, Q * (gT a k * gT a k) = gT a k * gT a k * Q := fun k => by
      rw [← mul_assoc, hG, mul_assoc, hG, mul_assoc]
    simp only [sq, dot_eq, mul_add, add_mul, hh]
  have hz : crossZ a 0 1 = kr (C 2) 1 := by
    simp only [crossZ, spin0, spin1, kr_mul, Matrix.one_mul, hC, cross_two]
    ext p q
    simp only [kr, Matrix.sub_apply, submatrix_apply, kroneckerMap_apply]; ring
  have hu' : crossZ a (Equiv.swap (0 : Fin 3) 1 0) (Equiv.swap (0 : Fin 3) 1 1) +
      crossZ a (Equiv.swap (0 : Fin 3) 1 0) (Equiv.swap (0 : Fin 3) 1 2) +
      crossZ a (Equiv.swap (0 : Fin 3) 1 1) (Equiv.swap (0 : Fin 3) 1 2) =
      uT a 2 - (2 : ℂ) • kr (C 2) 1 := by
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), crossZ_symm (a := a) (I := 0) (K := 1) (by decide)]
    change _ = uz a - _
    rw [uz, ← hz]; module
  have hk : tripleProduct a (Equiv.swap (0 : Fin 3) 1 0) (Equiv.swap (0 : Fin 3) 1 1)
      (Equiv.swap (0 : Fin 3) 1 2) = -tripleProduct a 0 1 2 := by
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), tripleProduct_cycle a (by decide) (by decide),
      tripleProduct_swap a (by decide)]
  have hU : Q * uT a 2 = (uT a 2 - (2 : ℂ) • kr (C 2) 1) * Q := by
    have h1 := hcomm (spinMat (a 2) 1) q0
    have h2 := hcomm (spinMat (a 2) 0) q1
    have h3 := hanti (X := C 2) 1 c2
    have e : uT a 2 = kr (C 2) 1 + (kr (J 0) (spinMat (a 2) 1) - kr (J 1) (spinMat (a 2) 0)) := uT_kr 2
    rw [e, mul_add, mul_sub, h1, h2, h3, sub_mul, add_mul, sub_mul, smul_mul_assoc]
    module
  have hK : Q * tripleProduct a 0 1 2 = (-tripleProduct a 0 1 2) * Q := by
    have e : tripleProduct a 0 1 2 = kr (C 0) (spinMat (a 2) 0) + kr (C 1) (spinMat (a 2) 1) +
        kr (C 2) (spinMat (a 2) 2) := by
      rw [tripleProduct, Fin.sum_univ_three]
      simp only [spin0, spin1, spin2, kr_mul, Matrix.one_mul, Matrix.mul_one, mul_sub, hC, cross_zero, cross_one,
        cross_two, zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
      ext p q
      simp only [kr, Matrix.sub_apply, Matrix.add_apply, submatrix_apply, kroneckerMap_apply]; ring
    rw [e, mul_add, mul_add, hanti _ c0, hanti _ c1, hanti _ c2]
    simp only [neg_mul, add_mul]; abel
  refine ⟨fun H => ?_, ?_⟩
  · rw [lM_relabel, rank_relE _ (V_relabel _), hu', hk]
    refine rank_conj hQQ (hG 2).symm ?_
    rw [lM_lX, lX, lX]
    generalize uT a 2 - (2 : ℂ) • kr (C 2) 1 = U' at hU ⊢
    generalize tripleProduct a 0 1 2 = K at hK ⊢
    generalize sq a = G at hsq ⊢
    generalize uT a 2 = U at hU ⊢
    have g1 : Q * (G * U) = G * U' * Q := by rw [← mul_assoc, hsq, mul_assoc, hU, mul_assoc]
    have g2 : Q * (U * G) = U' * G * Q := by rw [← mul_assoc, hU, mul_assoc, hsq, mul_assoc]
    rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_sub, g1, g2, hU, hK, add_mul, sub_mul,
      smul_mul_assoc, smul_mul_assoc, sub_mul]
  · rw [uT_relabel, rank_relE _ (V_relabel _), hu']
    exact rank_conj hQQ (hG 2).symm hU

/-- **The order of the spins does not matter.** -/
theorem same_perm (σ : Equiv.Perm (Fin 3)) : ∀ a : Fin 3 → ℕ, SameRank (a ∘ σ) a := by
  have hmul : ∀ σ τ : Equiv.Perm (Fin 3), (∀ a, SameRank (a ∘ σ) a) → (∀ a, SameRank (a ∘ τ) a) →
      ∀ a : Fin 3 → ℕ, SameRank (a ∘ (σ * τ : Equiv.Perm (Fin 3))) a := fun σ τ h1 h2 a M =>
    ⟨fun H => ((h2 (a ∘ σ) M).1 H).trans ((h1 a M).1 H), (h2 (a ∘ σ) M).2.trans (h1 a M).2⟩
  have h : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 0 1 * Equiv.swap 0 2 ∨
      σ = Equiv.swap 0 2 * Equiv.swap 0 1 ∨ σ = Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 0 1) := by
    revert σ; decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun a M => ⟨fun _ => rfl, rfl⟩
  · exact same_swap01
  · exact same_swap02
  · exact hmul _ _ same_swap01 same_swap02
  · exact hmul _ _ same_swap02 same_swap01
  · exact hmul _ _ same_swap01 (hmul _ _ same_swap02 same_swap01)

end PForm

end ThreeSpin
