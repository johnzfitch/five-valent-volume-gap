/-
The eigenvalues of `(J_I + J_K)²` for a pair of different edges are `l (l + 1)` with
`l = |j_I - j_K|, …, j_I + j_K` (`pairCas_eigenvalue`), by restriction to the two factors and `exists_pair`.
-/
import ConservedQuantity.PairFun

namespace ConservedQuantity

open Matrix Finset VolumeGap

variable {n : ℕ} (a : Fin n → ℕ)

/-- An operator on one edge acts on a vector through the coordinate of that edge. -/
lemma onEdge_mulVec (I : Fin n) (A : Matrix (Fin (a I + 1)) (Fin (a I + 1)) ℂ) (φ : SpinIndex a → ℂ) (p : SpinIndex a) :
    (onEdge a I A *ᵥ φ) p = ∑ x, A (p I) x * φ (Function.update p I x) := by
  have hinj : Function.Injective fun x : Fin (a I + 1) => Function.update p I x := Function.update_injective p I
  rw [mulVec, dotProduct]
  rw [← Fintype.sum_of_injective _ hinj (fun x => onEdge a I A p (Function.update p I x) * φ (Function.update p I x)) _
    ?_ fun _ => rfl]
  · refine sum_congr rfl fun x _ => ?_
    rw [onEdge, ite_eq_left fun L hL => by simp [hL]]
    simp
  · intro r hr
    have : ¬ ∀ L, L ≠ I → p L = r L := fun h => hr ⟨r I, funext fun L => by
      by_cases hL : L = I
      · subst hL; simp
      · simpa [hL] using h L hL⟩
    rw [onEdge, ite_eq_right this, zero_mul]

variable {I K : Fin n}

/-- The vector as a function of the coordinates `I`, `K` alone. -/
def res (I K : Fin n) (p : SpinIndex a) (φ : SpinIndex a → ℂ) : Fin (a I + 1) × Fin (a K + 1) → ℂ := fun x =>
  φ (Function.update (Function.update p I x.1) K x.2)

lemma res_pair (hIK : I ≠ K) (p : SpinIndex a) (φ : SpinIndex a → ℂ) (k : Fin 3) :
    res a I K p ((spinOn a I k + spinOn a K k) *ᵥ φ) = tens (spinMat (a I)) (spinMat (a K)) k *ᵥ res a I K p φ := by
  ext ⟨x, y⟩
  rw [tens, add_mulVec, add_mulVec, Pi.add_apply, kronecker_one_mulVec, one_kronecker_mulVec]
  change (onEdge a I _ *ᵥ φ) _ + (onEdge a K _ *ᵥ φ) _ = _
  rw [onEdge_mulVec, onEdge_mulVec]
  congr 1
  · refine sum_congr rfl fun z _ => ?_
    dsimp only [res]
    have e : Function.update (Function.update (Function.update p I x) K y) I z =
        Function.update (Function.update p I z) K y := by
      ext L
      by_cases h1 : L = I
      · subst h1; simp [hIK]
      · by_cases h2 : L = K
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [Function.update_of_ne hIK, Function.update_self]
    exact congrArg (fun q => spinMat (a I) k x z * φ q) e
  · refine sum_congr rfl fun z _ => ?_
    dsimp only [res]
    rw [Function.update_self, Function.update_idem]

lemma pairCas_mulVec (φ : SpinIndex a → ℂ) : pairCas a I K *ᵥ φ =
    ∑ k, (spinOn a I k + spinOn a K k) *ᵥ ((spinOn a I k + spinOn a K k) *ᵥ φ) := by
  rw [pairCas, sum_mulVec]; simp only [mulVec_mulVec]

lemma res_pairCas (hIK : I ≠ K) (p : SpinIndex a) (φ : SpinIndex a → ℂ) :
    res a I K p (pairCas a I K *ᵥ φ) = casimir (tens (spinMat (a I)) (spinMat (a K))) *ᵥ res a I K p φ := by
  have h : ∀ f : Fin 3 → SpinIndex a → ℂ, res a I K p (∑ k, f k) = ∑ k, res a I K p (f k) := fun f => by
    ext x; simp only [res, Finset.sum_apply]
  rw [pairCas_mulVec, h, casimir, sum_mulVec]
  refine sum_congr rfl fun k _ => ?_
  rw [res_pair a hIK, res_pair a hIK, mulVec_mulVec]

/-- The eigenvalues of the Casimir operator of a pair. -/
theorem pairCas_eigen (hIK : I ≠ K) {φ : SpinIndex a → ℂ} (hφ : φ ≠ 0) {μ : ℂ} (h : pairCas a I K *ᵥ φ = μ • φ) :
    ∃ r ≤ min (a I) (a K), μ = cas (a I + a K - 2 * r) := by
  obtain ⟨p, hp⟩ : ∃ p, φ p ≠ 0 := by
    by_contra h0; push Not at h0; exact hφ (funext h0)
  have h1 := res_pairCas a hIK p φ
  have h2 : res a I K p (μ • φ) = μ • res a I K p φ := rfl
  rw [h, h2] at h1
  set v := res a I K p φ
  have hv : v ≠ 0 := by
    intro h0
    refine hp ?_
    have := congrFun h0 (p I, p K)
    simpa [v, res] using this
  obtain ⟨W, h3, h4, h5, h6⟩ := exists_pair (a I) (a K)
  obtain ⟨r, hr⟩ : ∃ r, (W r)ᴴ *ᵥ v ≠ 0 := by
    by_contra h0; push Not at h0
    refine hv ?_
    rw [← one_mulVec v, ← h5, sum_mulVec]
    exact sum_eq_zero fun r _ => by rw [← mulVec_mulVec, h0, mulVec_zero]
  refine ⟨r, by omega, ?_⟩
  have h7 := casimir_mul (h6 r)
  have hherm : (casimir (tens (spinMat (a I)) (spinMat (a K))))ᴴ = casimir (tens (spinMat (a I)) (spinMat (a K))) := by
    have := ((spinMat_isRep (a I)).tens (spinMat_isRep (a K))).herm
    simp only [casimir, conjTranspose_sum, conjTranspose_mul, (this _).eq]
  have h8 := congrArg conjTranspose h7
  rw [conjTranspose_mul, hherm, conjTranspose_smul] at h8
  have h9 : (W r)ᴴ *ᵥ (casimir (tens (spinMat (a I)) (spinMat (a K))) *ᵥ v) = _ := mulVec_mulVec _ _ _
  rw [h8, ← h1, mulVec_smul, smul_mulVec] at h9
  have h10 : (μ - star (cas (a I + a K - 2 * r))) • ((W r)ᴴ *ᵥ v) = 0 := by rw [sub_smul, h9, sub_self]
  have h11 := sub_eq_zero.1 ((smul_eq_zero.1 h10).resolve_right hr)
  rw [h11, cas]
  simp

/-- The eigenvalues of the spin operator of a pair. -/
theorem spin_eigenvalue (hIK : I ≠ K) (i : SpinIndex a) :
    ∃ x : ℕ, |(a I : ℤ) - a K| ≤ x ∧ x ≤ a I + a K ∧ (x + a I + a K) % 2 = 0 ∧
      (pairCas_isHermitian a I K).eigenvalues i = (x : ℝ) / 2 * ((x : ℝ) / 2 + 1) ∧
        spinOf ((pairCas_isHermitian a I K).eigenvalues i) = (x : ℝ) / 2 := by
  obtain ⟨r, hr, h⟩ := pairCas_eigen a hIK (eigen_col_ne_zero (pairCas_isHermitian a I K) i)
    (eigen_col (pairCas_isHermitian a I K) i)
  have h1 : (pairCas_isHermitian a I K).eigenvalues i =
      ((a I + a K - 2 * r : ℕ) : ℝ) / 2 * (((a I + a K - 2 * r : ℕ) : ℝ) / 2 + 1) := by
    apply Complex.ofReal_injective
    refine h.trans ?_
    unfold cas; push_cast; ring
  refine ⟨a I + a K - 2 * r, ?_, by omega, by omega, h1, ?_⟩
  · rw [abs_le]; omega
  · rw [h1, spinOf_cas (by positivity)]

theorem pairFun_cas (hIK : I ≠ K) : pairFun a I K (fun l => l * (l + 1)) = pairCas a I K := by
  conv_rhs => rw [← matFun_id (pairCas_isHermitian a I K)]
  refine matFun_congr _ fun i => ?_
  obtain ⟨x, -, -, -, h1, h2⟩ := spin_eigenvalue a hIK i
  rw [h2, h1]; push_cast; ring

end ConservedQuantity
