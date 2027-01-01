/-
"The Three Pairings on One State", Lemma 3.1, the algebra on two factors: `matFun` from a resolution of the identity,
Schur's lemma for the spin matrices, and the projection `pairP₀` of a pair with its partial traces.
-/
import ConservedQuantity.Defs
import VolumeGap.SpinDecomp

namespace ThreePairings

open Matrix Finset VolumeGap ConservedQuantity
open scoped Kronecker

/-! ### `matFun` on eigenspaces -/

/-- `f(A) E = f(c) E` when `A E = c E`. -/
lemma matFun_mul_of_eigen {ι κ : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℂ) {E : Matrix ι κ ℂ} {c : ℝ} (h : A * E = (c : ℂ) • E) :
    matFun hA f * E = f c • E := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hs : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have h1 : diagonal (fun i => (hA.eigenvalues i : ℂ)) * (Uᴴ * E) = (c : ℂ) • (Uᴴ * E) := by
    calc _ = Uᴴ * (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ * E) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      _ = _ := by rw [← hs, h, Matrix.mul_smul]
  have h2 : diagonal (fun i => f (hA.eigenvalues i)) * (Uᴴ * E) = f c • (Uᴴ * E) := by
    ext i j
    have := congrFun (congrFun h1 i) j
    rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul] at this
    rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases hz : (Uᴴ * E) i j = 0
    · rw [hz, mul_zero, mul_zero]
    · have : hA.eigenvalues i = c := by exact_mod_cast mul_right_cancel₀ hz this
      rw [this]
  change U * diagonal (fun i => f (hA.eigenvalues i)) * Uᴴ * E = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_smul, ← Matrix.mul_assoc, hUU',
    Matrix.one_mul]

/-- `f(A) = ∑ f(c_r) E_r` for a resolution of the identity into eigenspaces of `A`. -/
lemma matFun_eq_sum {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℂ) {E : ρ → Matrix ι ι ℂ} {c : ρ → ℝ} (h1 : ∑ r, E r = 1)
    (h : ∀ r, A * E r = (c r : ℂ) • E r) : matFun hA f = ∑ r, f (c r) • E r := by
  rw [← Matrix.mul_one (matFun hA f), ← h1, Matrix.mul_sum]
  exact sum_congr rfl fun r _ => matFun_mul_of_eigen hA f (h r)

/-! ### Schur's lemma for the spin matrices -/

/-- A matrix that commutes with the three spin matrices is a scalar. -/
lemma schur {s : ℕ} {R : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ}
    (h : ∀ k, spinMat s k * R = R * spinMat s k) :
    R = (R.trace / (s + 1)) • (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) := by
  have hd : ∀ i j, i ≠ j → R i j = 0 := fun i j hij => by
    have := congrFun (congrFun (h 2) i) j
    rw [spinMat_two, diagonal_mul, mul_diagonal] at this
    have h2 : ((j : ℕ) - (i : ℕ) : ℂ) * R i j = 0 := by
      simp only [spinWeight] at this
      linear_combination this
    refine (mul_eq_zero.1 h2).resolve_left fun h0 => hij (Fin.ext ?_)
    exact_mod_cast (sub_eq_zero.1 h0).symm
  have hp : spinPlus s * R = R * spinPlus s := by
    rw [← jPlus_spinMat, jPlus, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      h, h]
  have hstep : ∀ (n : ℕ) (hn : n + 1 < s + 1), R ⟨n + 1, hn⟩ ⟨n + 1, hn⟩ = R ⟨n, by omega⟩ ⟨n, by omega⟩ := by
    intro n hn
    have := congrFun (congrFun hp ⟨n, by omega⟩) ⟨n + 1, hn⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single ⟨n + 1, hn⟩, sum_eq_single ⟨n, by omega⟩,
      mul_comm] at this
    · refine mul_right_cancel₀ ?_ this
      rw [spinPlus_apply, ite_eq_left rfl]
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((s : ℝ) + 1 - ((n + 1 : ℕ) : ℝ)) := by
        have : ((n + 1 : ℕ) : ℝ) < s + 1 := by exact_mod_cast hn
        have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        exact mul_pos this (by linarith)
      exact_mod_cast (Real.sqrt_pos.2 this).ne'
    · intro b _ hb; rw [hd _ _ hb.symm, zero_mul]
    · simp
    · intro b _ hb; rw [hd _ _ hb, mul_zero]
    · simp
  have hall : ∀ (n : ℕ) (hn : n < s + 1), R ⟨n, hn⟩ ⟨n, hn⟩ = R 0 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro hn; rw [hstep n hn, ih]
  have ht : R.trace = (s + 1) * R 0 0 := by
    have h0 : ∀ i, R.diag i = R 0 0 := fun i => hall i i.2
    rw [trace, sum_congr rfl fun i _ => h0 i]
    simp
  have hs : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero s)
  rw [ht, mul_div_cancel_left₀ _ hs]
  ext i j
  by_cases hij : i = j
  · subst hij; simpa using hall i i.2
  · rw [hd i j hij]; simp [hij]

/-! ### Partial traces -/

section ptr

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The partial trace over the second factor. -/
def ptrR (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ := fun i i' => ∑ j, M (i, j) (i', j)

/-- The partial trace over the first factor. -/
def ptrL (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ := fun j j' => ∑ i, M (i, j) (i, j')

lemma trace_ptrR (M : Matrix (α × β) (α × β) ℂ) : (ptrR M).trace = M.trace := by
  simp [ptrR, trace, Fintype.sum_prod_type]

lemma trace_ptrL (M : Matrix (α × β) (α × β) ℂ) : (ptrL M).trace = M.trace := by
  simp only [ptrL, trace, Fintype.sum_prod_type, diag_apply]
  exact sum_comm

lemma ptrR_comm {J : Fin 3 → Matrix α α ℂ} {J' : Fin 3 → Matrix β β ℂ} {M : Matrix (α × β) (α × β) ℂ} {k : Fin 3}
    (h : tens J J' k * M = M * tens J J' k) : J k * ptrR M = ptrR M * J k := by
  ext i i'
  have h1 : ∑ j, (tens J J' k * M) (i, j) (i', j) = ∑ j, (M * tens J J' k) (i, j) (i', j) := by rw [h]
  simp only [tens, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, _root_.add_mul, _root_.mul_add, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, one_apply, sum_add_distrib, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    sum_ite_eq, sum_ite_eq', sum_ite_irrel, sum_const_zero, mem_univ, ite_true] at h1
  have h2 : ∑ x, ∑ x', J' k x x' * M (i, x') (i', x) = ∑ x, ∑ x', M (i, x) (i', x') * J' k x' x := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [h2] at h1
  have h3 := add_right_cancel h1
  simp only [Matrix.mul_apply, ptrR, mul_sum, sum_mul]
  rw [sum_comm, h3, sum_comm]

lemma ptrL_comm {J : Fin 3 → Matrix α α ℂ} {J' : Fin 3 → Matrix β β ℂ} {M : Matrix (α × β) (α × β) ℂ} {k : Fin 3}
    (h : tens J J' k * M = M * tens J J' k) : J' k * ptrL M = ptrL M * J' k := by
  ext i i'
  have h1 : ∑ j, (tens J J' k * M) (j, i) (j, i') = ∑ j, (M * tens J J' k) (j, i) (j, i') := by rw [h]
  simp only [tens, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, _root_.add_mul, _root_.mul_add, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, one_apply, sum_add_distrib, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    sum_ite_eq, sum_ite_eq', sum_ite_irrel, sum_const_zero, mem_univ, ite_true] at h1
  have h2 : ∑ x, ∑ x', J k x x' * M (x', i) (x, i') = ∑ x, ∑ x', M (x, i) (x', i') * J k x' x := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [h2] at h1
  have h3 := add_left_cancel h1
  simp only [Matrix.mul_apply, ptrL, mul_sum, sum_mul]
  rw [sum_comm, h3, sum_comm]

end ptr

end ThreePairings
