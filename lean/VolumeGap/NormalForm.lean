/-
"The Volume Gap at Five-Valent Vertices", Section 2 (the commutator form of the triple product and
the reduced signs), Lemmas 4.1 and 4.3 and Theorem 1.1 (the normal form), for the operator itself.
-/
import VolumeGap.Operator
import VolumeGap.SignOrbits
import VolumeGap.NormalFormRelabel

namespace VolumeGap

open Matrix Finset

/-! ### FROZEN definitions and statements -/

/-- `(J_I + J_K)²`. -/
noncomputable def pairCasimir {n : ℕ} (a : Fin n → ℕ) (I K : Fin n) :
    Matrix (SpinIndex a) (SpinIndex a) ℂ := ∑ k, (spinOn a I k + spinOn a K k) ^ 2

/-- **Equation (2).** `[(J_I + J_K)², (J_K + J_L)²] = -4i J_I·(J_K × J_L)` for distinct edges. -/
theorem commutator_pairCasimir {n : ℕ} (a : Fin n → ℕ) {I K L : Fin n} (h1 : I ≠ K) (h2 : K ≠ L)
    (h3 : I ≠ L) :
    pairCasimir a I K * pairCasimir a K L - pairCasimir a K L * pairCasimir a I K =
      (-4 * Complex.I) • tripleProduct a I K L := by
  exact commutator_squares (fun k l => spinOn_commute a h1.symm k l)
    (fun k l => spinOn_commute a h3.symm k l) (fun k l => spinOn_commute a h2.symm k l)
    (spinOn_comm a K) (spinOn_casimir a I) (spinOn_casimir a K) (spinOn_casimir a L)

/-- The signs of five tangents, as the coefficients of `volumeQ`. -/
noncomputable def tangentSign (v : Fin 5 → Fin 3 → ℝ) (I K L : Fin 5) : ℝ :=
  (SignType.sign (Matrix.det ![v I, v K, v L]) : ℤ)

/-- The signs of the tangents are the alternating extension `χ` of `signOfVectors`. -/
lemma tangentSign_eq {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v) (I K L : Fin 5) :
    tangentSign v I K L = (chi (signOfVectors v) I K L : ℤ) := by
  rw [tangentSign, chi_signOfVectors hv]

/-- **Equation (3)** at valence five: on invariant vectors
`Q = ∑_{I<K<L≤4} σ(IKL) q̂_{IKL}` with the reduced signs `σ`. -/
theorem volumeQ_eq_reduced (a : Fin 5 → ℕ) (v : Fin 5 → Fin 3 → ℝ) (hv : GeneralPosition v)
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (volumeQ a (tangentSign v)) ψ =
      toEuclideanLin ((-4 * Complex.I) •
        (((reducedSign (signOfVectors v) 0 : ℤ) : ℂ) • tripleProduct a 0 1 2 +
         ((reducedSign (signOfVectors v) 1 : ℤ) : ℂ) • tripleProduct a 0 1 3 +
         ((reducedSign (signOfVectors v) 2 : ℤ) : ℂ) • tripleProduct a 0 2 3 +
         ((reducedSign (signOfVectors v) 3 : ℤ) : ℂ) • tripleProduct a 1 2 3)) ψ := by
  have closure : ∀ I K : Fin 5, I ≠ K → _ := fun I K h => sum_tripleProduct_ne (a := a) h hψ
  have c01 := closure 0 1 (by decide)
  have c02 := closure 0 2 (by decide)
  have c03 := closure 0 3 (by decide)
  have c12 := closure 1 2 (by decide)
  have c13 := closure 1 3 (by decide)
  have c23 := closure 2 3 (by decide)
  simp only [Fin.sum_univ_five] at c01 c02 c03 c12 c13 c23
  rw [tripleProduct_swap a (show (2 : Fin 5) ≠ 1 by decide)] at c02
  rw [tripleProduct_swap a (show (3 : Fin 5) ≠ 1 by decide),
    tripleProduct_swap a (show (3 : Fin 5) ≠ 2 by decide)] at c03
  rw [← tripleProduct_cycle a (show (0 : Fin 5) ≠ 1 by decide) (show (0 : Fin 5) ≠ 2 by decide)]
    at c12
  rw [← tripleProduct_cycle a (show (0 : Fin 5) ≠ 1 by decide) (show (0 : Fin 5) ≠ 3 by decide),
    tripleProduct_swap a (show (3 : Fin 5) ≠ 2 by decide)] at c13
  rw [← tripleProduct_cycle a (show (0 : Fin 5) ≠ 2 by decide) (show (0 : Fin 5) ≠ 3 by decide),
    ← tripleProduct_cycle a (show (1 : Fin 5) ≠ 2 by decide) (show (1 : Fin 5) ≠ 3 by decide)]
    at c23
  simp at c01 c02 c03 c12 c13 c23
  have hQ : volumeQ a (tangentSign v) = (-4 * Complex.I) •
      ((tangentSign v 0 1 2 : ℂ) • tripleProduct a 0 1 2 +
        (tangentSign v 0 1 3 : ℂ) • tripleProduct a 0 1 3 +
        (tangentSign v 0 1 4 : ℂ) • tripleProduct a 0 1 4 +
        (tangentSign v 0 2 3 : ℂ) • tripleProduct a 0 2 3 +
        (tangentSign v 0 2 4 : ℂ) • tripleProduct a 0 2 4 +
        (tangentSign v 0 3 4 : ℂ) • tripleProduct a 0 3 4 +
        (tangentSign v 1 2 3 : ℂ) • tripleProduct a 1 2 3 +
        (tangentSign v 1 2 4 : ℂ) • tripleProduct a 1 2 4 +
        (tangentSign v 1 3 4 : ℂ) • tripleProduct a 1 3 4 +
        (tangentSign v 2 3 4 : ℂ) • tripleProduct a 2 3 4) := by
    simp [volumeQ, Fin.sum_univ_five]
    module
  have r0 : reducedSign (signOfVectors v) 0 = chi (signOfVectors v) 0 1 2 -
    chi (signOfVectors v) 0 1 4 + chi (signOfVectors v) 0 2 4 - chi (signOfVectors v) 1 2 4 := rfl
  have r1 : reducedSign (signOfVectors v) 1 = chi (signOfVectors v) 0 1 3 -
    chi (signOfVectors v) 0 1 4 + chi (signOfVectors v) 0 3 4 - chi (signOfVectors v) 1 3 4 := rfl
  have r2 : reducedSign (signOfVectors v) 2 = chi (signOfVectors v) 0 2 3 -
    chi (signOfVectors v) 0 2 4 + chi (signOfVectors v) 0 3 4 - chi (signOfVectors v) 2 3 4 := rfl
  have r3 : reducedSign (signOfVectors v) 3 = chi (signOfVectors v) 1 2 3 -
    chi (signOfVectors v) 1 2 4 + chi (signOfVectors v) 1 3 4 - chi (signOfVectors v) 2 3 4 := rfl
  rw [hQ, r0, r1, r2, r3]
  simp only [tangentSign_eq hv, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  push_cast
  linear_combination (norm := module)
    ((-4 * Complex.I) * (chi (signOfVectors v) 0 1 4 : ℂ)) • c01 +
    ((-4 * Complex.I) * (chi (signOfVectors v) 0 2 4 : ℂ)) • c02 +
    ((-4 * Complex.I) * (chi (signOfVectors v) 0 3 4 : ℂ)) • c03 +
    ((-4 * Complex.I) * (chi (signOfVectors v) 1 2 4 : ℂ)) • c12 +
    ((-4 * Complex.I) * (chi (signOfVectors v) 1 3 4 : ℂ)) • c13 +
    ((-4 * Complex.I) * (chi (signOfVectors v) 2 3 4 : ℂ)) • c23

/-- **Lemma 4.3.** On invariant vectors `J₁·((J₂ + J₃) × J₄) = J₁·(J₄ × J₅)`. -/
theorem collapse (a : Fin 5 → ℕ) {ψ : EuclideanSpace ℂ (SpinIndex a)}
    (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (tripleProduct a 0 1 3 + tripleProduct a 0 2 3) ψ =
      toEuclideanLin (tripleProduct a 0 3 4) ψ := by
  have h := sum_tripleProduct_ne (a := a) (show (0 : Fin 5) ≠ 3 by decide) hψ
  simp only [Fin.sum_univ_five] at h
  rw [tripleProduct_swap a (show (3 : Fin 5) ≠ 1 by decide),
    tripleProduct_swap a (show (3 : Fin 5) ≠ 2 by decide)] at h
  simp at h
  rw [map_add, LinearMap.add_apply]
  linear_combination (norm := module) -h

lemma tangentSign_swap (v : Fin 5 → Fin 3 → ℝ) (I K L : Fin 5) :
    tangentSign v K I L = -tangentSign v I K L := by
  have h : Matrix.det ![v K, v I, v L] = -Matrix.det ![v I, v K, v L] := by
    simp only [det_rows]; ring
  rw [tangentSign, tangentSign, h, Left.sign_neg]
  simp

lemma tangentSign_swap' (v : Fin 5 → Fin 3 → ℝ) (I K L : Fin 5) :
    tangentSign v I L K = -tangentSign v I K L := by
  have h : Matrix.det ![v I, v L, v K] = -Matrix.det ![v I, v K, v L] := by
    simp only [det_rows]; ring
  rw [tangentSign, tangentSign, h, Left.sign_neg]
  simp

/-- Relabelled vectors are in general position. -/
lemma GeneralPosition.comp {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v)
    (π : Equiv.Perm (Fin 5)) : GeneralPosition (v ∘ π) := by
  intro t h
  have h1 := chi_signOfVectors hv (π (edgeTriple t).1) (π (edgeTriple t).2.1) (π (edgeTriple t).2.2)
  have h2 : Matrix.det ![v (π (edgeTriple t).1), v (π (edgeTriple t).2.1),
    v (π (edgeTriple t).2.2)] = 0 := h
  rw [h2, sign_zero, SignType.coe_zero] at h1
  have hd : ∀ t, (edgeTriple t).1 ≠ (edgeTriple t).2.1 ∧ (edgeTriple t).2.1 ≠ (edgeTriple t).2.2 ∧
      (edgeTriple t).1 ≠ (edgeTriple t).2.2 := by decide
  have hs : ∀ s, signVal (signOfVectors v) s ≠ 0 := fun s => by
    unfold signVal; split_ifs <;> norm_num
  rcases chi_cases (signOfVectors v) (π (edgeTriple t).1) (π (edgeTriple t).2.1)
    (π (edgeTriple t).2.2) with ⟨h3, -, -⟩ | ⟨s, ⟨-, -, h3⟩ | ⟨-, -, h3⟩⟩
  · rcases h3 with h3 | h3 | h3
    exacts [(hd t).1 (π.injective h3), (hd t).2.1 (π.injective h3), (hd t).2.2 (π.injective h3)]
  · exact hs s (h3.symm.trans h1)
  · exact hs s (neg_eq_zero.1 (h3.symm.trans h1))

/-- The signs of the relabelled vectors are the relabelled signs. -/
lemma signOfVectors_comp {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v)
    (π : Equiv.Perm (Fin 5)) : signOfVectors (v ∘ π) = relabel π (signOfVectors v) := by
  funext t
  unfold relabel
  rw [chi_signOfVectors hv]
  change decide (0 < Matrix.det ![v (π _), v (π _), v (π _)]) = _
  rcases lt_trichotomy (Matrix.det ![v (π (edgeTriple t).1), v (π (edgeTriple t).2.1),
    v (π (edgeTriple t).2.2)]) 0 with h | h | h
  · simp [sign_neg h, h.le]
  · simp [h]
  · simp [sign_pos h, h]

/-- **Theorem 1.1 (normal form).** Let the five tangents `v` be in general position. There are a
relabelling `π` of the edges and weights `(α, β)`, one of `(0, 0)`, `(2, 0)`, `(2, 2)`, `(4, 2)`, both
independent of the spins, such that for all spins the operator `Q` of the vertex on its invariant
space is unitarily equivalent to `A_{α,β}` on the invariant space of the relabelled spins. The
weights are `(4, 2)` exactly when a reduced sign is `±4`. -/
theorem normal_form (v : Fin 5 → Fin 3 → ℝ) (hv : GeneralPosition v) :
    ∃ (π : Equiv.Perm (Fin 5)) (α β : ℤ),
      (α, β) ∈ ({(0, 0), (2, 0), (2, 2), (4, 2)} : Finset (ℤ × ℤ)) ∧
      ((α, β) = (4, 2) ↔ ∃ k, |reducedSign (signOfVectors v) k| = 4) ∧
      ∀ a : Fin 5 → ℕ, ∃ W : EuclideanSpace ℂ (SpinIndex a) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (SpinIndex (a ∘ π)),
        (invariantSpace a).map W.toLinearEquiv.toLinearMap = invariantSpace (a ∘ π) ∧
        ∀ ψ ∈ invariantSpace a, W (toEuclideanLin (volumeQ a (tangentSign v)) ψ) =
          toEuclideanLin (normalForm α β (a ∘ π)) (W ψ) := by
  obtain ⟨π, α, β, h1, h2, h3⟩ := exists_relabel_normal (isChirotope_signOfVectors hv)
  refine ⟨π, α, β, h1, h3, fun a => ⟨stateUnitary a π, stateUnitary_map a π, fun ψ hψ => ?_⟩⟩
  have hψ' := (stateUnitary_mem a π).2 hψ
  have hv' := hv.comp π
  have hQ : moveMatrix a π (volumeQ a (tangentSign v)) =
      volumeQ (a ∘ π) (tangentSign (v ∘ π)) :=
    moveMatrix_volumeQ a π _ (tangentSign_swap v) (tangentSign_swap' v)
  have hc := collapse (a ∘ π) hψ'
  rw [stateUnitary_apply, hQ, volumeQ_eq_reduced _ _ hv' hψ', signOfVectors_comp hv, h2]
  unfold normalForm
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at hc ⊢
  rw [← hc]
  simp
  module

end VolumeGap
