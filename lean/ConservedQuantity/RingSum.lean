/-
Theorem 1.2 of "The Other Conserved Quantity": for four equal outer spins the digamma sum commutes with the
transfer polynomials (`digammaSum_comm`).
-/
import ConservedQuantity.Exchange
import ConservedQuantity.Vertex

namespace ConservedQuantity

open Matrix Finset VolumeGap Racah

set_option linter.unusedSectionVars false

section Trace

variable {A : Type*} [Ring A] [Algebra ℂ A]

lemma trace_ecomm {M N : Matrix (Fin 2) (Fin 2) A} (h : EComm M N) : Matrix.trace (M * N) = Matrix.trace (N * M) := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h _ _ _ _]
  abel

/-- A commutator with the product of two neighbours in the ring. -/
lemma comm_trace {G : A} {c : ℂ} {L L' M : Matrix (Fin 2) (Fin 2) A}
    (h : ∀ p q, G * (L * L') p q - (L * L') p q * G = c • (L p q - L' p q)) (hM : ∀ p q, G * M p q = M p q * G) :
    G * Matrix.trace (L * L' * M) - Matrix.trace (L * L' * M) * G = c • (Matrix.trace (L * M) - Matrix.trace (L' * M)) := by
  have key : ∀ p q, G * ((L * L') p q * M q p) - (L * L') p q * M q p * G = c • (L p q * M q p - L' p q * M q p) := by
    intro p q
    rw [mul_assoc, ← hM, ← mul_assoc, ← mul_assoc, ← sub_mul, h, smul_mul_assoc, sub_mul]
  have e : ∀ N : Matrix (Fin 2) (Fin 2) A, Matrix.trace (N * M) = N 0 0 * M 0 0 + N 0 1 * M 1 0 + (N 1 0 * M 0 1 + N 1 1 * M 1 1) := by
    intro N; simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e, e, e]
  have k1 := key 0 0; have k2 := key 0 1; have k3 := key 1 0; have k4 := key 1 1
  have : G * ((L * L') 0 0 * M 0 0 + (L * L') 0 1 * M 1 0 + ((L * L') 1 0 * M 0 1 + (L * L') 1 1 * M 1 1)) -
      ((L * L') 0 0 * M 0 0 + (L * L') 0 1 * M 1 0 + ((L * L') 1 0 * M 0 1 + (L * L') 1 1 * M 1 1)) * G =
      (G * ((L * L') 0 0 * M 0 0) - (L * L') 0 0 * M 0 0 * G) + (G * ((L * L') 0 1 * M 1 0) - (L * L') 0 1 * M 1 0 * G) +
      ((G * ((L * L') 1 0 * M 0 1) - (L * L') 1 0 * M 0 1 * G) + (G * ((L * L') 1 1 * M 1 1) - (L * L') 1 1 * M 1 1 * G)) := by
    simp only [mul_add, add_mul]; abel
  rw [this, k1, k2, k3, k4]
  module

end Trace

/-- A function of a pair commutes with the sites outside the pair. -/
lemma pairFun_lax {n : ℕ} (a : Fin n → ℕ) {I K L : Fin n} (h1 : L ≠ I) (h2 : L ≠ K) (f : ℝ → ℂ) (u : ℂ) (p q : Fin 2) :
    pairFun a I K f * lax a L u p q = lax a L u p q * pairFun a I K f := by
  have h : ∀ k, pairFun a I K f * spinOn a L k = spinOn a L k * pairFun a I K f := by
    intro k
    refine pairFun_commute a I K ?_ f
    have h3 : ∀ l, (spinOn a I l + spinOn a K l) * spinOn a L k = spinOn a L k * (spinOn a I l + spinOn a K l) := fun l => by
      rw [add_mul, mul_add, spinOn_commute a h1.symm, spinOn_commute a h2.symm]
    rw [pairCas, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_assoc, h3, ← mul_assoc, h3, mul_assoc]
  simp only [lax, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
  congr 1
  split_ifs <;> simp

lemma pairFun_lax_mul {n : ℕ} (a : Fin n → ℕ) {I K L M : Fin n} (h1 : L ≠ I) (h2 : L ≠ K) (h3 : M ≠ I) (h4 : M ≠ K)
    (f : ℝ → ℂ) (u : ℂ) (p q : Fin 2) :
    pairFun a I K f * (lax a L u * lax a M u) p q = (lax a L u * lax a M u) p q * pairFun a I K f := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul, ← mul_assoc, pairFun_lax a h1 h2]
  simp only [mul_assoc, pairFun_lax a h3 h4]

theorem digammaSum_comm (a : Fin 5 → ℕ) (h2 : a 2 = a 1) (h3 : a 3 = a 1) (h4 : a 4 = a 1) (u : ℂ) :
    digammaSum a * transfer a u = transfer a u * digammaSum a := by
  have cc : ∀ {I K : Fin 5}, I ≠ K → EComm (lax a I u) (lax a K u) := fun h => site_comm (spinOn_Comm' a h) u u
  have key : ∀ {I K L M : Fin 5}, I ≠ K → a I = a K → L ≠ I → L ≠ K → M ≠ I → M ≠ K →
      pairFun a I K (fun l => psi (1 + l)) * Matrix.trace (lax a I u * lax a K u * (lax a L u * lax a M u)) -
        Matrix.trace (lax a I u * lax a K u * (lax a L u * lax a M u)) * pairFun a I K (fun l => psi (1 + l)) =
      (Complex.I / 2) • (Matrix.trace (lax a I u * (lax a L u * lax a M u)) -
        Matrix.trace (lax a K u * (lax a L u * lax a M u))) := fun hIK hs a1 a2 a3 a4 =>
    comm_trace (psi_lax a hIK hs u) (pairFun_lax_mul a a1 a2 a3 a4 _ u)
  have k12 := key (I := 1) (K := 2) (L := 3) (M := 4) (by decide) h2.symm (by decide) (by decide) (by decide) (by decide)
  have k23 := key (I := 2) (K := 3) (L := 4) (M := 1) (by decide) (h2.trans h3.symm) (by decide) (by decide) (by decide) (by decide)
  have k34 := key (I := 3) (K := 4) (L := 1) (M := 2) (by decide) (h3.trans h4.symm) (by decide) (by decide) (by decide) (by decide)
  have k41 := key (I := 4) (K := 1) (L := 2) (M := 3) (by decide) h4 (by decide) (by decide) (by decide) (by decide)
  -- all traces of four factors are the same
  have r : ∀ {I K L M : Fin 5}, I ≠ K → I ≠ L → I ≠ M →
      Matrix.trace (lax a K u * lax a L u * (lax a M u * lax a I u)) =
        Matrix.trace (lax a I u * lax a K u * (lax a L u * lax a M u)) := by
    intro I K L M h1 h2 h3
    rw [← Matrix.mul_assoc, ← trace_ecomm (EComm.mul_right (EComm.mul_right (cc h1) (cc h2)) (cc h3))]
    simp only [Matrix.mul_assoc]
  have r3 : ∀ {I K L : Fin 5}, I ≠ K → I ≠ L →
      Matrix.trace (lax a I u * (lax a K u * lax a L u)) = Matrix.trace (lax a K u * (lax a L u * lax a I u)) := by
    intro I K L h1 h2
    rw [trace_ecomm (EComm.mul_right (cc h1) (cc h2)), Matrix.mul_assoc]
  rw [r (I := 1) (K := 2) (L := 3) (M := 4) (by decide) (by decide) (by decide)] at k23
  rw [r (I := 2) (K := 3) (L := 4) (M := 1) (by decide) (by decide) (by decide),
    r (I := 1) (K := 2) (L := 3) (M := 4) (by decide) (by decide) (by decide)] at k34
  rw [r (I := 4) (K := 1) (L := 2) (M := 3) (by decide) (by decide) (by decide) |>.symm] at k41
  have h0 : transfer a u = (1 / 2 : ℂ) • Matrix.trace (lax a 1 u * lax a 2 u * (lax a 3 u * lax a 4 u)) := by
    rw [transfer, Matrix.mul_assoc (lax a 1 u * lax a 2 u)]
  rw [r3 (I := 1) (K := 3) (L := 4) (by decide) (by decide)] at k12
  rw [r3 (I := 2) (K := 4) (L := 1) (by decide) (by decide)] at k23
  rw [r3 (I := 3) (K := 1) (L := 2) (by decide) (by decide)] at k34
  rw [r3 (I := 4) (K := 2) (L := 3) (by decide) (by decide)] at k41
  rw [h0, digammaSum, mul_smul_comm, smul_mul_assoc, ← sub_eq_zero, ← smul_sub]
  generalize Matrix.trace (lax a 1 u * lax a 2 u * (lax a 3 u * lax a 4 u)) = t at *
  have h5 : (pairFun a 1 2 (fun l => psi (1 + l)) + pairFun a 2 3 (fun l => psi (1 + l)) +
      pairFun a 3 4 (fun l => psi (1 + l)) + pairFun a 4 1 (fun l => psi (1 + l))) * t -
      t * (pairFun a 1 2 (fun l => psi (1 + l)) + pairFun a 2 3 (fun l => psi (1 + l)) +
      pairFun a 3 4 (fun l => psi (1 + l)) + pairFun a 4 1 (fun l => psi (1 + l))) = 0 := by
    have h6 := congrArg₂ (· + ·) (congrArg₂ (· + ·) k12 k23) (congrArg₂ (· + ·) k34 k41)
    refine Eq.trans ?_ (h6.trans ?_)
    · simp only [mul_add, add_mul]; abel
    · module
  rw [h5, smul_zero]

end ConservedQuantity
