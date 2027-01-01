/-
"The Three Pairings on One State", Lemma 3.1: the splitting of the states along three edges, and the bound for the
operators of two overlapping pairs.
-/
import ThreePairings.OverlapPair
import ThreePairings.OverlapNorm

namespace ThreePairings

open Matrix Finset VolumeGap ConservedQuantity

variable {n : ℕ} (a : Fin n → ℕ) {I K L : Fin n}

/-- The states of the vertex as states of the edges `I`, `K`, `L` and of the other edges. -/
noncomputable def splitThree (hIK : I ≠ K) (hKL : K ≠ L) (hIL : I ≠ L) : SpinIndex a ≃
    Fin (a I + 1) × Fin (a K + 1) × Fin (a L + 1) ×
      (∀ J : {J : Fin n // J ≠ I ∧ J ≠ K ∧ J ≠ L}, Fin (a J + 1)) :=
  Equiv.ofBijective (fun x => (x I, x K, x L, fun J => x J)) (by
    constructor
    · intro x y h
      simp only [Prod.mk.injEq] at h
      funext J
      by_cases h1 : J = I
      · subst h1; exact h.1
      by_cases h2 : J = K
      · subst h2; exact h.2.1
      by_cases h3 : J = L
      · subst h3; exact h.2.2.1
      exact congrFun h.2.2.2 ⟨J, h1, h2, h3⟩
    · rintro ⟨i, k, l, z⟩
      let x₀ : SpinIndex a := fun J => if h : J ≠ I ∧ J ≠ K ∧ J ≠ L then z ⟨J, h⟩ else 0
      let x : SpinIndex a := Function.update (Function.update (Function.update x₀ I i) K k) L l
      have h1 : x I = i := by
        simp only [x]; rw [Function.update_of_ne hIL, Function.update_of_ne hIK, Function.update_self]
      have h2 : x K = k := by
        simp only [x]; rw [Function.update_of_ne hKL, Function.update_self]
      have h3 : x L = l := Function.update_self ..
      have h4 : ∀ J : {J : Fin n // J ≠ I ∧ J ≠ K ∧ J ≠ L}, x J.1 = z J := fun J => by
        simp only [x]
        rw [Function.update_of_ne J.2.2.2, Function.update_of_ne J.2.2.1, Function.update_of_ne J.2.1]
        exact dite_eq_left J.2
      exact ⟨x, Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (funext h4)))⟩)

open scoped Matrix.Norms.L2Operator in
/-- The norm bound for operators placed on the pairs `(I, K)` and `(K, L)`. -/
theorem norm_place_mul_le (hIK : I ≠ K) (hKL : K ≠ L) (hIL : I ≠ L)
    {P : Matrix (Fin (a I + 1) × Fin (a K + 1)) (Fin (a I + 1) × Fin (a K + 1)) ℂ}
    {Q : Matrix (Fin (a K + 1) × Fin (a L + 1)) (Fin (a K + 1) × Fin (a L + 1)) ℂ} {cP cQ : ℝ}
    (hcP : 0 ≤ cP) (hcQ : 0 ≤ cQ)
    (hP : ∀ i i', ∑ b, (P * Pᴴ) (i, b) (i', b) = if i = i' then (cP : ℂ) else 0)
    (hQ : ∀ i i', ∑ b, (Qᴴ * Q) (b, i) (b, i') = if i = i' then (cQ : ℂ) else 0) :
    ‖place a hKL Q * place a hIK P‖ ≤ √(cP * cQ) := by
  refine overlap_core (splitThree a hIK hKL hIL) hcP hcQ hP hQ (fun x y => ?_) (fun x y => ?_)
  · have h : (∀ J, J ≠ I → J ≠ K → x J = y J) ↔
        (splitThree a hIK hKL hIL x).2.2 = (splitThree a hIK hKL hIL y).2.2 := by
      change _ ↔ (x L, fun J : {J : Fin n // J ≠ I ∧ J ≠ K ∧ J ≠ L} => x J.1) = (y L, fun J : {J : Fin n // J ≠ I ∧ J ≠ K ∧ J ≠ L} => y J.1)
      rw [Prod.mk.injEq]
      refine ⟨fun h => ⟨h L hIL.symm hKL.symm, funext fun J => h J J.2.1 J.2.2.1⟩, fun h J h1 h2 => ?_⟩
      by_cases h3 : J = L
      · subst h3; exact h.1
      · exact congrFun h.2 ⟨J, h1, h2, h3⟩
    rw [place_apply]
    simp only [h]
    rfl
  · have h : (∀ J, J ≠ K → J ≠ L → x J = y J) ↔
        (splitThree a hIK hKL hIL x).1 = (splitThree a hIK hKL hIL y).1 ∧
          (splitThree a hIK hKL hIL x).2.2.2 = (splitThree a hIK hKL hIL y).2.2.2 := by
      change _ ↔ x I = y I ∧ (fun J : {J : Fin n // J ≠ I ∧ J ≠ K ∧ J ≠ L} => x J.1) = fun J : {J : Fin n // J ≠ I ∧ J ≠ K ∧ J ≠ L} => y J.1
      refine ⟨fun h => ⟨h I hIK hIL, funext fun J => h J J.2.2.1 J.2.2.2⟩, fun h J h2 h3 => ?_⟩
      by_cases h1 : J = I
      · subst h1; exact h.1
      · exact congrFun h.2 ⟨J, h1, h2, h3⟩
    rw [place_apply]
    simp only [h]
    rfl

end ThreePairings
