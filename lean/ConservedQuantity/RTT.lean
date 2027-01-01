/-
The commutation of the transfer polynomials, in an abstract algebra: `RTT w T S` is the exchange relation of two
matrices of size two with operator entries at the difference `w` of the arguments. It holds for one site
(`rtt_site`), it passes to products over different sites (`RTT.mul`), and it gives `(w² + 1) [tr T, tr S] = 0`
(`RTT.trace`).
-/
import VolumeGap.SpinRacah
import ConservedQuantity.Defs

namespace ConservedQuantity

open Matrix Finset VolumeGap Racah

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The exchange relation. -/
def RTT (w : ℂ) (T S : Matrix (Fin 2) (Fin 2) A) : Prop :=
  ∀ p q r s, w • (T p q * S r s - S r s * T p q) = Complex.I • (S r q * T p s - T r q * S p s)

/-- The entries of `T` commute with those of `S`. -/
def EComm (T S : Matrix (Fin 2) (Fin 2) A) : Prop := ∀ p q r s, T p q * S r s = S r s * T p q

lemma EComm.symm {T S : Matrix (Fin 2) (Fin 2) A} (h : EComm T S) : EComm S T := fun p q r s => (h r s p q).symm

lemma EComm.mul_right {T S S' : Matrix (Fin 2) (Fin 2) A} (h : EComm T S) (h' : EComm T S') :
    EComm T (S * S') := by
  intro p q r s
  simp only [Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul, ← mul_assoc, h p q]
  simp only [mul_assoc, h' p q]

lemma EComm.mul_left {T T' S : Matrix (Fin 2) (Fin 2) A} (h : EComm T S) (h' : EComm T' S) :
    EComm (T * T') S := (EComm.mul_right h.symm h'.symm).symm

/-- The relation passes to products over different sites. -/
lemma RTT.mul {w : ℂ} {T S T' S' : Matrix (Fin 2) (Fin 2) A} (h : RTT w T S) (h' : RTT w T' S')
    (c1 : EComm T' S) (c2 : EComm S' T) : RTT w (T * T') (S * S') := by
  intro p q r s
  have key : ∀ x y : Fin 2, w • (T p x * T' x q * (S r y * S' y s) - S r y * S' y s * (T p x * T' x q)) =
      Complex.I • ((S r x * T p y - T r x * S p y) * (T' x q * S' y s) +
        S r y * T p x * (S' y q * T' x s - T' y q * S' x s)) := by
    intro x y
    have e : T p x * T' x q * (S r y * S' y s) - S r y * S' y s * (T p x * T' x q) =
        (T p x * S r y - S r y * T p x) * (T' x q * S' y s) +
          S r y * T p x * (T' x q * S' y s - S' y s * T' x q) := by
      have e1 : T p x * T' x q * (S r y * S' y s) = T p x * S r y * (T' x q * S' y s) := by
        rw [mul_assoc, ← mul_assoc (T' x q), c1 x q r y]; simp only [mul_assoc]
      have e2 : S r y * S' y s * (T p x * T' x q) = S r y * T p x * (S' y s * T' x q) := by
        rw [mul_assoc, ← mul_assoc (S' y s), c2 y s p x]; simp only [mul_assoc]
      rw [e1, e2, sub_mul, mul_sub]; abel
    rw [e, smul_add, ← smul_mul_assoc, h p x r y, ← mul_smul_comm, h' x q y s, smul_mul_assoc, mul_smul_comm, ← smul_add]
  have e3 : ∀ a b c d : Fin 2, ∀ x y, S a x * S' x b * (T c y * T' y d) = S a x * T c y * (S' x b * T' y d) := by
    intro a b c d x y
    rw [mul_assoc, ← mul_assoc (S' x b), c2 x b c y]; simp only [mul_assoc]
  have e4 : ∀ a b c d : Fin 2, ∀ x y, T a x * T' x b * (S c y * S' y d) = T a x * S c y * (T' x b * S' y d) := by
    intro a b c d x y
    rw [mul_assoc, ← mul_assoc (T' x b), c1 x b c y]; simp only [mul_assoc]
  have k00 := key 0 0; have k01 := key 0 1; have k10 := key 1 0; have k11 := key 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have : w • ((T p 0 * T' 0 q + T p 1 * T' 1 q) * (S r 0 * S' 0 s + S r 1 * S' 1 s) -
      (S r 0 * S' 0 s + S r 1 * S' 1 s) * (T p 0 * T' 0 q + T p 1 * T' 1 q)) =
      w • (T p 0 * T' 0 q * (S r 0 * S' 0 s) - S r 0 * S' 0 s * (T p 0 * T' 0 q)) +
      w • (T p 0 * T' 0 q * (S r 1 * S' 1 s) - S r 1 * S' 1 s * (T p 0 * T' 0 q)) +
      w • (T p 1 * T' 1 q * (S r 0 * S' 0 s) - S r 0 * S' 0 s * (T p 1 * T' 1 q)) +
      w • (T p 1 * T' 1 q * (S r 1 * S' 1 s) - S r 1 * S' 1 s * (T p 1 * T' 1 q)) := by
    simp only [← smul_add]; congr 1; simp only [mul_add, add_mul]; abel
  rw [this, k00, k01, k10, k11]
  simp only [← smul_add]; congr 1
  simp only [add_mul, mul_add, sub_mul, mul_sub, e3, e4]
  abel

/-- `(w² + 1) [tr T, tr S] = 0`. -/
lemma RTT.trace_comm {w : ℂ} {T S : Matrix (Fin 2) (Fin 2) A} (h : RTT w T S) :
    (w ^ 2 + 1) • (Matrix.trace T * Matrix.trace S - Matrix.trace S * Matrix.trace T) = 0 := by
  have a00 := h 0 0 0 0; have a01 := h 0 0 1 1; have a10 := h 1 1 0 0; have a11 := h 1 1 1 1
  have b1 := h 1 0 0 1; have b2 := h 0 1 1 0
  obtain ⟨X, hX⟩ : ∃ X, X = Matrix.trace T * Matrix.trace S - Matrix.trace S * Matrix.trace T := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (T 0 1 * S 1 0 - S 1 0 * T 0 1) + (T 1 0 * S 0 1 - S 0 1 * T 1 0) +
      (T 0 0 * S 0 0 - S 0 0 * T 0 0) + (T 1 1 * S 1 1 - S 1 1 * T 1 1) := ⟨_, rfl⟩
  have e1 : w • X = -(Complex.I • Y) := by
    have : X = (T 0 0 * S 0 0 - S 0 0 * T 0 0) +
        (T 0 0 * S 1 1 - S 1 1 * T 0 0) + (T 1 1 * S 0 0 - S 0 0 * T 1 1) + (T 1 1 * S 1 1 - S 1 1 * T 1 1) := by
      rw [hX]; simp only [Matrix.trace_fin_two, mul_add, add_mul]; abel
    rw [this, smul_add, smul_add, smul_add, a00, a01, a10, a11, ← smul_add, ← smul_add, ← smul_add, hY, ← smul_neg]
    congr 1; abel
  have e2 : w • Y = -(Complex.I • X) := by
    rw [hY, smul_add, smul_add, smul_add, a00, b1, b2, a11, ← smul_add, ← smul_add, ← smul_add, hX, ← smul_neg]
    congr 1; simp only [Matrix.trace_fin_two, mul_add, add_mul]; abel
  rw [← hX, add_smul, pow_two, mul_smul, e1, smul_neg, smul_comm, e2, smul_neg, smul_smul, Complex.I_mul_I]
  module

/-- The matrix `u + i σ·J`. -/
noncomputable def site (J : Fin 3 → A) (u : ℂ) : Matrix (Fin 2) (Fin 2) A := fun p q =>
  (if p = q then u • (1 : A) else 0) + Complex.I • ∑ k, pauli k p q • J k

lemma site_apply (J : Fin 3 → A) (u : ℂ) : site J u 0 0 = u • (1 : A) + Complex.I • J 2 ∧
    site J u 0 1 = Complex.I • J 0 + J 1 ∧ site J u 1 0 = Complex.I • J 0 - J 1 ∧
    site J u 1 1 = u • (1 : A) - Complex.I • J 2 := by
  have hI := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [site, Fin.sum_univ_three, pauli, smul_smul, sub_eq_add_neg]

lemma site_comm {J K : Fin 3 → A} (h : Comm J K) (u v : ℂ) : EComm (site J u) (site K v) := by
  intro p q r s
  have h1 : ∀ k, J k * site K v r s = site K v r s * J k := by
    intro k
    simp only [site, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h k]
    split_ifs <;> simp
  rw [site]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h1]
  split_ifs <;> simp

/-- The exchange relation of one site. -/
lemma rtt_site {J : Fin 3 → A} (h : IsAng J) (u v : ℂ) : RTT (u - v) (site J u) (site J v) := by
  have a1 := h.r10; have a2 := h.r21; have a3 := h.r20
  have hI := Complex.I_mul_I
  intro p q r s
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, (site_apply J u).1, (site_apply J u).2.1, (site_apply J u).2.2.1,
      (site_apply J u).2.2.2, (site_apply J v).1, (site_apply J v).2.1, (site_apply J v).2.2.1, (site_apply J v).2.2.2,
      mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, a1, a2, a3, smul_add,
      smul_sub, smul_smul] <;>
    (match_scalars <;> (ring_nf; try simp only [Complex.I_sq, I_cube, Complex.I_pow_four]; try ring_nf))

end ConservedQuantity
