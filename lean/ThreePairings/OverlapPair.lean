/-
"The Three Pairings on One State", Lemma 3.1: the projection `pairP₀` of a pair of spins, its rank and its partial traces,
and `pairProj` as this projection placed on the edges `I, K`.
-/
import ThreePairings.OverlapAlg

namespace ThreePairings

open Matrix Finset VolumeGap ConservedQuantity
open scoped Kronecker

/-! ### The projection on the pair alone -/

/-- The rank as a sum over the spins `(s + t) / 2 - r` of the pair. -/
lemma sum_rank (s t : ℕ) (A : Finset ℕ) :
    ∑ r : Fin (min s t + 1), (if s + t - 2 * (r : ℕ) ∈ A then s + t - 2 * (r : ℕ) + 1 else 0) =
      ∑ x ∈ A with (s ≤ x + t ∧ t ≤ x + s ∧ x ≤ s + t ∧ (x + s + t) % 2 = 0), (x + 1) := by
  rw [← sum_filter]
  refine sum_bij (fun r _ => s + t - 2 * (r : ℕ)) ?_ ?_ ?_ ?_
  · intro r hr
    have := r.2
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact ⟨hr, by omega, by omega, by omega, by omega⟩
  · intro r _ r' _ h
    have := r.2
    have := r'.2
    exact Fin.ext (by omega)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨⟨(s + t - x) / 2, by omega⟩, ?_, ?_⟩
    · convert hx.1 using 1; dsimp only; omega
    · dsimp only; omega
  · intro _ _; rfl

/-- What is needed of the projection onto the spins `x / 2`, `x ∈ A`, of the pair `s / 2, t / 2`: it is a projection
`p` with constant partial traces, and it is `f(l)` for the indicator function `f`. -/
theorem exists_pairP (s t : ℕ) (A : Finset ℕ) :
    ∃ (E : Fin (min s t + 1) → Matrix (Fin (s + 1) × Fin (t + 1)) (Fin (s + 1) × Fin (t + 1)) ℂ)
      (p : Matrix (Fin (s + 1) × Fin (t + 1)) (Fin (s + 1) × Fin (t + 1)) ℂ),
      ∑ r, E r = 1 ∧ (∀ r, casimir (tens (spinMat s) (spinMat t)) * E r = cas (s + t - 2 * (r : ℕ)) • E r) ∧
      p = ∑ r : Fin (min s t + 1), (if s + t - 2 * (r : ℕ) ∈ A then (1 : ℂ) else 0) • E r ∧
      pᴴ = p ∧ p * p = p ∧
      (∀ i i', ∑ b, p (i, b) (i', b) = if i = i' then
        (((∑ x ∈ A with (s ≤ x + t ∧ t ≤ x + s ∧ x ≤ s + t ∧ (x + s + t) % 2 = 0), (x + 1) : ℕ) : ℂ) / (s + 1)) else 0) ∧
      (∀ i i', ∑ b, p (b, i) (b, i') = if i = i' then
        (((∑ x ∈ A with (s ≤ x + t ∧ t ≤ x + s ∧ x ≤ s + t ∧ (x + s + t) % 2 = 0), (x + 1) : ℕ) : ℂ) / (t + 1)) else 0) := by
  obtain ⟨W, h1, h2, h3, h4⟩ := exists_pair s t
  set p : Matrix (Fin (s + 1) × Fin (t + 1)) (Fin (s + 1) × Fin (t + 1)) ℂ :=
    ∑ r : Fin (min s t + 1), (if s + t - 2 * (r : ℕ) ∈ A then (1 : ℂ) else 0) • (W r * (W r)ᴴ) with hp
  have hJ : ∀ k, (tens (spinMat s) (spinMat t) k)ᴴ = tens (spinMat s) (spinMat t) k :=
    fun k => ((spinMat_isRep s).tens (spinMat_isRep t)).herm k
  have h4' : ∀ r k, (W r)ᴴ * tens (spinMat s) (spinMat t) k = spinMat _ k * (W r)ᴴ := fun r k => by
    have := congrArg conjTranspose (h4 r k)
    rwa [conjTranspose_mul, conjTranspose_mul, hJ, (spinMat_isHermitian _ k).eq] at this
  have hE : ∀ r k, tens (spinMat s) (spinMat t) k * (W r * (W r)ᴴ) =
      W r * (W r)ᴴ * tens (spinMat s) (spinMat t) k := fun r k => by
    rw [← Matrix.mul_assoc, h4, Matrix.mul_assoc, Matrix.mul_assoc, h4']
    rfl
  have hcomm : ∀ k, tens (spinMat s) (spinMat t) k * p = p * tens (spinMat s) (spinMat t) k := fun k => by
    rw [hp, Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun r _ => by rw [Matrix.mul_smul, Matrix.smul_mul, hE]
  have hEE : ∀ r r', W r * (W r)ᴴ * (W r' * (W r')ᴴ) = if r = r' then W r * (W r)ᴴ else 0 := fun r r' => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W r)ᴴ]
    split_ifs with h
    · subst h; rw [h1, Matrix.one_mul]
    · rw [h2 r r' h, Matrix.zero_mul, Matrix.mul_zero]
  have htr : p.trace = ((∑ x ∈ A with (s ≤ x + t ∧ t ≤ x + s ∧ x ≤ s + t ∧ (x + s + t) % 2 = 0), (x + 1) : ℕ) : ℂ) := by
    rw [← sum_rank, hp, trace_sum, Nat.cast_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [trace_smul, trace_mul_comm, h1, trace_one, Fintype.card_fin]
    split_ifs <;> simp
  refine ⟨fun r => W r * (W r)ᴴ, p, h3, fun r => ?_, rfl, ?_, ?_, fun i i' => ?_, fun i i' => ?_⟩
  · rw [← Matrix.mul_assoc, casimir_mul (h4 r), Matrix.smul_mul]
  · rw [hp, conjTranspose_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    split_ifs <;> simp
  · conv_lhs => rw [hp]
    rw [Matrix.sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_sum, sum_eq_single r]
    · rw [Matrix.smul_mul, Matrix.mul_smul, hEE, ite_eq_left rfl, smul_smul]
      split_ifs <;> simp
    · intro r' _ hr
      rw [Matrix.smul_mul, Matrix.mul_smul, hEE, ite_eq_right hr.symm, smul_zero, smul_zero]
    · simp
  · have := congrFun (congrFun (schur fun k => ptrR_comm (hcomm k)) i) i'
    rw [trace_ptrR, htr, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  · have := congrFun (congrFun (schur fun k => ptrL_comm (hcomm k)) i) i'
    rw [trace_ptrL, htr, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this

/-! ### Placing an operator on two edges -/

variable {n : ℕ} (a : Fin n → ℕ) {I K : Fin n}

/-- The states of the vertex as states of the pair `(I, K)` and of the other edges. -/
noncomputable def splitTwo (hIK : I ≠ K) : SpinIndex a ≃
    (Fin (a I + 1) × Fin (a K + 1)) × (∀ J : {J : Fin n // J ≠ I ∧ J ≠ K}, Fin (a J + 1)) :=
  Equiv.ofBijective (fun x => ((x I, x K), fun J => x J)) (by
    constructor
    · intro x y h
      simp only [Prod.mk.injEq] at h
      funext J
      by_cases h1 : J = I
      · subst h1; exact h.1.1
      by_cases h2 : J = K
      · subst h2; exact h.1.2
      exact congrFun h.2 ⟨J, h1, h2⟩
    · rintro ⟨⟨i, k⟩, z⟩
      let x₀ : SpinIndex a := fun J => if h : J ≠ I ∧ J ≠ K then z ⟨J, h⟩ else 0
      let x : SpinIndex a := Function.update (Function.update x₀ I i) K k
      have h1 : x I = i := by
        simp only [x]; rw [Function.update_of_ne hIK, Function.update_self]
      have h2 : x K = k := Function.update_self ..
      have h3 : ∀ J : {J : Fin n // J ≠ I ∧ J ≠ K}, x J.1 = z J := fun J => by
        simp only [x]; rw [Function.update_of_ne J.2.2, Function.update_of_ne J.2.1]
        exact dite_eq_left J.2
      exact ⟨x, Prod.ext (Prod.ext h1 h2) (funext h3)⟩)

/-- An operator of the pair `(I, K)` on the space of the vertex. -/
noncomputable def place (hIK : I ≠ K) (M : Matrix (Fin (a I + 1) × Fin (a K + 1)) (Fin (a I + 1) × Fin (a K + 1)) ℂ) :
    Op a :=
  (M ⊗ₖ (1 : Matrix (∀ J : {J : Fin n // J ≠ I ∧ J ≠ K}, Fin (a J + 1)) _ ℂ)).submatrix (splitTwo a hIK) (splitTwo a hIK)

variable (hIK : I ≠ K)

lemma place_apply (M : Matrix (Fin (a I + 1) × Fin (a K + 1)) (Fin (a I + 1) × Fin (a K + 1)) ℂ) (x y : SpinIndex a) :
    place a hIK M x y = if ∀ J, J ≠ I → J ≠ K → x J = y J then M (x I, x K) (y I, y K) else 0 := by
  change M (x I, x K) (y I, y K) * (1 : Matrix _ _ ℂ) (fun J : {J : Fin n // J ≠ I ∧ J ≠ K} => x J.1) (fun J : {J : Fin n // J ≠ I ∧ J ≠ K} => y J.1) = _
  have : ((fun J : {J : Fin n // J ≠ I ∧ J ≠ K} => x J.1) = fun J : {J : Fin n // J ≠ I ∧ J ≠ K} => y J.1) ↔ ∀ J, J ≠ I → J ≠ K → x J = y J :=
    ⟨fun h J h1 h2 => congrFun h ⟨J, h1, h2⟩, fun h => funext fun J => h J J.2.1 J.2.2⟩
  rw [one_apply]
  simp only [this, mul_ite, mul_one, mul_zero]

lemma place_mul (M N : Matrix (Fin (a I + 1) × Fin (a K + 1)) (Fin (a I + 1) × Fin (a K + 1)) ℂ) :
    place a hIK (M * N) = place a hIK M * place a hIK N := by
  rw [place, place, place, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

lemma place_one : place a hIK 1 = 1 := by
  rw [place, one_kronecker_one, submatrix_one_equiv]

lemma place_sum {ρ : Type*} (s : Finset ρ)
    (M : ρ → Matrix (Fin (a I + 1) × Fin (a K + 1)) (Fin (a I + 1) × Fin (a K + 1)) ℂ) :
    place a hIK (∑ r ∈ s, M r) = ∑ r ∈ s, place a hIK (M r) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [place_apply, Matrix.sum_apply]
  split_ifs <;> simp

lemma place_smul (c : ℂ) (M : Matrix (Fin (a I + 1) × Fin (a K + 1)) (Fin (a I + 1) × Fin (a K + 1)) ℂ) :
    place a hIK (c • M) = c • place a hIK M := by
  rw [place, smul_kronecker]; rfl

lemma place_tens (k : Fin 3) : place a hIK (tens (spinMat (a I)) (spinMat (a K)) k) = spinOn a I k + spinOn a K k := by
  ext x y
  rw [place_apply, Matrix.add_apply]
  change _ = (if ∀ L, L ≠ I → x L = y L then _ else _) + (if ∀ L, L ≠ K → x L = y L then _ else _)
  have e : tens (spinMat (a I)) (spinMat (a K)) k (x I, x K) (y I, y K) =
      (if x K = y K then spinMat (a I) k (x I) (y I) else 0) + (if x I = y I then spinMat (a K) k (x K) (y K) else 0) := by
    change spinMat (a I) k (x I) (y I) * (1 : Matrix _ _ ℂ) (x K) (y K) +
      (1 : Matrix _ _ ℂ) (x I) (y I) * spinMat (a K) k (x K) (y K) = _
    rw [one_apply, one_apply]
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  have h1 : (∀ L, L ≠ I → x L = y L) ↔ (∀ J, J ≠ I → J ≠ K → x J = y J) ∧ x K = y K :=
    ⟨fun h => ⟨fun J hJ _ => h J hJ, h K hIK.symm⟩, fun h J hJ => by
      by_cases hK : J = K
      · subst hK; exact h.2
      · exact h.1 J hJ hK⟩
  have h2 : (∀ L, L ≠ K → x L = y L) ↔ (∀ J, J ≠ I → J ≠ K → x J = y J) ∧ x I = y I :=
    ⟨fun h => ⟨fun J _ hJ => h J hJ, h I hIK⟩, fun h J hJ => by
      by_cases hI : J = I
      · subst hI; exact h.2
      · exact h.1 J hI hJ⟩
  rw [e]
  simp only [h1, h2]
  by_cases h : ∀ J, J ≠ I → J ≠ K → x J = y J
  · simp only [eq_true h, true_and, ite_true]
  · simp only [eq_false h, false_and, ite_false, add_zero]

lemma pairCas_eq_place : pairCas a I K = place a hIK (casimir (tens (spinMat (a I)) (spinMat (a K)))) := by
  rw [casimir, place_sum, pairCas]
  exact sum_congr rfl fun k _ => by rw [place_mul, place_tens]

/-- The eigenvalue `l (l + 1)` belongs to the spin `l`. -/
lemma spinOf_cas (d : ℕ) : spinOf ((d : ℝ) / 2 * ((d : ℝ) / 2 + 1)) = (d : ℝ) / 2 := by
  rw [spinOf, show 1 + 4 * ((d : ℝ) / 2 * ((d : ℝ) / 2 + 1)) = ((d : ℝ) + 1) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

/-- `f(l_{IK})` through the resolution of the identity of the pair. -/
lemma pairFun_eq_place {ρ : Type*} [Fintype ρ] (f : ℝ → ℂ) {d : ρ → ℕ}
    {E : ρ → Matrix (Fin (a I + 1) × Fin (a K + 1)) (Fin (a I + 1) × Fin (a K + 1)) ℂ} (h1 : ∑ r, E r = 1)
    (h : ∀ r, casimir (tens (spinMat (a I)) (spinMat (a K))) * E r = cas (d r) • E r) :
    pairFun a I K f = place a hIK (∑ r, f ((d r : ℝ) / 2) • E r) := by
  rw [pairFun, matFun_eq_sum (pairCas_isHermitian a I K) _ (E := fun r => place a hIK (E r))
    (c := fun r => (d r : ℝ) / 2 * ((d r : ℝ) / 2 + 1)), place_sum]
  · exact sum_congr rfl fun r _ => by rw [spinOf_cas, place_smul]
  · rw [← place_sum, h1, place_one]
  · intro r
    rw [pairCas_eq_place a hIK, ← place_mul, h, place_smul]
    congr 1
    simp [cas]

end ThreePairings
