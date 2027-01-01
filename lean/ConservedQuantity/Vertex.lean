/-
Theorem 1.1 of "The Other Conserved Quantity": the transfer polynomials commute (`transfer_comm`), their
coefficients (`transfer_expand`), and on the invariant space `T` and `Q` are two of them (`transfer_mul_inv`).
-/
import ConservedQuantity.Expand
import ConservedQuantity.PairFun

namespace ConservedQuantity

open Matrix Finset VolumeGap Racah

set_option linter.unusedSectionVars false

variable (a : Fin 5 → ℕ)

lemma lax_eq_site {n : ℕ} (a : Fin n → ℕ) (I : Fin n) (u : ℂ) : lax a I u = site (spinOn a I) u := rfl

lemma spinOn_isAng' {n : ℕ} (a : Fin n → ℕ) (I : Fin n) : IsAng (spinOn a I) := spinOn_comm a I

lemma spinOn_Comm' {n : ℕ} (a : Fin n → ℕ) {I K : Fin n} (h : I ≠ K) : Comm (spinOn a I) (spinOn a K) :=
  fun k l => spinOn_commute a h k l

/-! ### The commutation -/

lemma transfer_expand (u : ℂ) : transfer a u =
    u ^ 4 • (1 : Op a) - u ^ 2 • (dot (spinOn a 1) (spinOn a 2) + dot (spinOn a 1) (spinOn a 3) +
        dot (spinOn a 1) (spinOn a 4) + dot (spinOn a 2) (spinOn a 3) + dot (spinOn a 2) (spinOn a 4) +
        dot (spinOn a 3) (spinOn a 4)) +
      u • ((dot (spinOn a 1) (cross (spinOn a 2) (spinOn a 3)) + dot (spinOn a 1) (cross (spinOn a 2) (spinOn a 4))) +
        (dot (spinOn a 1) (cross (spinOn a 3) (spinOn a 4)) + dot (spinOn a 2) (cross (spinOn a 3) (spinOn a 4)))) +
      opQ a :=
  half_trace (spinOn_Comm' a (by decide)) (spinOn_Comm' a (by decide)) (spinOn_Comm' a (by decide))
    (spinOn_Comm' a (by decide)) (spinOn_Comm' a (by decide)) (spinOn_Comm' a (by decide)) u

lemma transfer_continuous : Continuous (transfer a) := by
  have : transfer a = fun u => _ := funext (transfer_expand a)
  rw [this]
  fun_prop

theorem transfer_comm (u v : ℂ) : transfer a u * transfer a v = transfer a v * transfer a u := by
  have hr : ∀ u : ℂ, RTT (u - v) (lax a 1 u * lax a 2 u * lax a 3 u * lax a 4 u)
      (lax a 1 v * lax a 2 v * lax a 3 v * lax a 4 v) := by
    intro u
    have cc : ∀ {I K : Fin 5}, I ≠ K → ∀ u v, EComm (lax a I u) (lax a K v) := fun h u v =>
      site_comm (spinOn_Comm' a h) u v
    have r : ∀ I, RTT (u - v) (lax a I u) (lax a I v) := fun I => rtt_site (spinOn_isAng' a I) u v
    have c12 : ∀ u v, EComm (lax a 3 u) (lax a 1 v * lax a 2 v) := fun u v =>
      EComm.mul_right (cc (by decide) _ _) (cc (by decide) _ _)
    have c123 : ∀ u v, EComm (lax a 4 u) (lax a 1 v * lax a 2 v * lax a 3 v) := fun u v =>
      EComm.mul_right (EComm.mul_right (cc (by decide) _ _) (cc (by decide) _ _)) (cc (by decide) _ _)
    exact (((r 1).mul (r 2) (cc (by decide) _ _) (cc (by decide) _ _)).mul (r 3) (c12 _ _) (c12 _ _)).mul (r 4)
      (c123 _ _) (c123 _ _)
  have hgen : ∀ u : ℂ, (u - v) ^ 2 + 1 ≠ 0 → transfer a u * transfer a v = transfer a v * transfer a u := by
    intro u hu
    have h1 := (smul_eq_zero.1 (hr u).trace_comm).resolve_left hu
    unfold transfer
    rw [smul_mul_smul_comm, smul_mul_smul_comm, sub_eq_zero.1 h1]
  have hd : Dense ({v + Complex.I, v - Complex.I}ᶜ : Set ℂ) := (Set.toFinite _).countable.dense_compl ℂ
  have hc := transfer_continuous a
  refine congrFun (Continuous.ext_on hd (hc.mul continuous_const) (continuous_const.mul hc) fun x hx => hgen x ?_) u
  intro h0
  refine hx ?_
  have h1 : (x - (v + Complex.I)) * (x - (v - Complex.I)) = 0 := by
    linear_combination h0 - Complex.I_mul_I
  rcases mul_eq_zero.1 h1 with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-! ### Scalar operators -/

/-- The operators that commute with the total angular momentum. -/
def IsScalar (B : Op a) : Prop := ∀ k, tot a k * B = B * tot a k

variable {a}

lemma IsScalar.add {B C : Op a} (h : IsScalar a B) (h' : IsScalar a C) : IsScalar a (B + C) := fun k => by
  rw [mul_add, add_mul, h, h']
lemma IsScalar.sub {B C : Op a} (h : IsScalar a B) (h' : IsScalar a C) : IsScalar a (B - C) := fun k => by
  rw [mul_sub, sub_mul, h, h']
lemma IsScalar.mul {B C : Op a} (h : IsScalar a B) (h' : IsScalar a C) : IsScalar a (B * C) := fun k => by
  rw [← mul_assoc, h, mul_assoc, h', mul_assoc]
lemma IsScalar.smul {B : Op a} (h : IsScalar a B) (c : ℂ) : IsScalar a (c • B) := fun k => by
  rw [mul_smul_comm, h, smul_mul_assoc]
lemma isScalar_one : IsScalar a 1 := fun k => by rw [mul_one, one_mul]

lemma isScalar_dot (I K : Fin 5) : IsScalar a (dot (spinOn a I) (spinOn a K)) :=
  dot_comm_of_isVec (isVec_tot a I) (isVec_tot a K)

lemma isScalar_triple {I K L : Fin 5} (h1 : I ≠ K) (h2 : I ≠ L) (h3 : K ≠ L) :
    IsScalar a (dot (spinOn a I) (cross (spinOn a K) (spinOn a L))) := by
  have h := comm_pair (spinOn_isAng a K) (spinOn_isAng a L) (spinOn_Comm a h3) (spinOn_Comm a h1) (spinOn_Comm a h2)
  have hs : IsScalar a (dot (spinOn a I) (spinOn a K - spinOn a L)) :=
    dot_comm_of_isVec (isVec_tot a I) ((isVec_tot a K).sub (isVec_tot a L))
  have h4 := ((isScalar_dot (a := a) K L).mul hs).sub (hs.mul (isScalar_dot K L))
  rw [h] at h4
  have h5 := h4.smul (2 * Complex.I)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul] at h5

lemma isScalar_opT : IsScalar a (opT a) :=
  (isScalar_triple (by decide) (by decide) (by decide)).add (isScalar_triple (by decide) (by decide) (by decide))

lemma isScalar_opQ : IsScalar a (opQ a) :=
  (((isScalar_dot 1 2).mul (isScalar_dot 3 4)).sub ((isScalar_dot 1 3).mul (isScalar_dot 2 4))).add
    ((isScalar_dot 1 4).mul (isScalar_dot 2 3))

lemma isScalar_transfer (u : ℂ) : IsScalar a (transfer a u) := by
  rw [transfer_expand]
  exact (((isScalar_one.smul _).sub ((((((isScalar_dot 1 2).add (isScalar_dot 1 3)).add (isScalar_dot 1 4)).add
    (isScalar_dot 2 3)).add (isScalar_dot 2 4)).add (isScalar_dot 3 4) |>.smul _)).add
    (((isScalar_triple (by decide) (by decide) (by decide)).add
      (isScalar_triple (by decide) (by decide) (by decide))).add
      ((isScalar_triple (by decide) (by decide) (by decide)).add
      (isScalar_triple (by decide) (by decide) (by decide))) |>.smul _)).add isScalar_opQ

lemma isScalar_pairCas (I K : Fin 5) : IsScalar a (pairCas a I K) :=
  dot_comm_of_isVec ((isVec_tot a I).add (isVec_tot a K)) ((isVec_tot a I).add (isVec_tot a K))

lemma isScalar_pairFun (I K : Fin 5) (f : ℝ → ℂ) : IsScalar a (pairFun a I K f) := fun k =>
  (pairFun_commute a I K (isScalar_pairCas I K k).symm f).symm

lemma IsScalar.mem {B : Op a} (h : IsScalar a B) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin B ψ ∈ invariantSpace a := by
  rw [mem_invariantSpace] at hψ ⊢
  intro k
  have h1 : tot a k *ᵥ WithLp.ofLp ψ = 0 := congrArg WithLp.ofLp (hψ k)
  have h2 : tot a k *ᵥ (B *ᵥ WithLp.ofLp ψ) = 0 := by rw [mulVec_mulVec, h, ← mulVec_mulVec, h1, mulVec_zero]
  exact congrArg (WithLp.toLp 2) h2

/-! ### On the invariant space -/

variable {κ : Type*} [Fintype κ] {E : Matrix (SpinIndex a) κ ℂ}

lemma spin_zero_mul (hE : ∀ k, tot a k * E = 0) (k : Fin 3) :
    spinOn a 0 k * E = -((opK a k + opL a k) * E) := by
  have := hE k
  rw [tot_eq] at this
  simp only [Pi.add_apply, Matrix.add_mul] at this ⊢
  rw [← sub_eq_zero, ← this]; abel

lemma sum_dots_mul (hE : ∀ k, tot a k * E = 0) :
    (dot (spinOn a 1) (spinOn a 2) + dot (spinOn a 1) (spinOn a 3) +
        dot (spinOn a 1) (spinOn a 4) + dot (spinOn a 2) (spinOn a 3) + dot (spinOn a 2) (spinOn a 4) +
        dot (spinOn a 3) (spinOn a 4)) * E =
      (1 / 2 * (cas (a 0) - (cas (a 1) + cas (a 2) + cas (a 3) + cas (a 4)))) • E := by
  have hs := spin_zero_mul hE
  have cc : ∀ {I K : Fin 5}, I ≠ K → Comm (spinOn a I) (spinOn a K) := spinOn_Comm a
  have hCas : ∀ I, dot (spinOn a I) (spinOn a I) = cas (a I) • 1 := fun I => spinOn_casimir a I
  have e1 : dot (opK a + opL a) (opK a + opL a) * E = cas (a 0) • E := by
    have e2 : ∀ k, (opK a k + opL a k) * (opK a k + opL a k) * E = spinOn a 0 k * spinOn a 0 k * E := by
      intro k
      have e3 : (opK a k + opL a k) * E = -(spinOn a 0 k * E) := by rw [hs, neg_neg]
      have e4 : (opK a k + opL a k) * spinOn a 0 k = spinOn a 0 k * (opK a k + opL a k) := by
        simp only [opK, opL, add_mul, mul_add, cc (I := 1) (K := 0) (by decide) k k,
          cc (I := 2) (K := 0) (by decide) k k, cc (I := 3) (K := 0) (by decide) k k,
          cc (I := 4) (K := 0) (by decide) k k]
      rw [Matrix.mul_assoc, e3, Matrix.mul_neg, ← Matrix.mul_assoc, e4, Matrix.mul_assoc, e3,
        Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have e5 : dot (spinOn a 0) (spinOn a 0) * E = cas (a 0) • E := by
      rw [hCas, Matrix.smul_mul, Matrix.one_mul]
    rw [← e5, dot_eq, dot_eq]
    simp only [Matrix.add_mul, Pi.add_apply] at e2 ⊢
    rw [e2, e2, e2]
  have e6 : dot (opK a + opL a) (opK a + opL a) = (cas (a 1) + cas (a 2) + cas (a 3) + cas (a 4)) • (1 : Op a) +
      (2 : ℂ) • (dot (spinOn a 1) (spinOn a 2) + dot (spinOn a 1) (spinOn a 3) +
        dot (spinOn a 1) (spinOn a 4) + dot (spinOn a 2) (spinOn a 3) + dot (spinOn a 2) (spinOn a 4) +
        dot (spinOn a 3) (spinOn a 4)) := by
    have cKL : Comm (opK a) (opL a) := Comm.add_left'
      (Comm.symm' (Comm.add_left' (cc (I := 3) (K := 1) (by decide)) (cc (I := 4) (K := 1) (by decide))))
      (Comm.symm' (Comm.add_left' (cc (I := 3) (K := 2) (by decide)) (cc (I := 4) (K := 2) (by decide))))
    rw [dot_add_self cKL, opK_eq_add, opL_eq_add,
      dot_add_self (cc (by decide)), dot_add_self (cc (by decide)), hCas, hCas, hCas, hCas]
    have : dot (spinOn a 1 + spinOn a 2) (spinOn a 3 + spinOn a 4) = dot (spinOn a 1) (spinOn a 3) +
        dot (spinOn a 1) (spinOn a 4) + dot (spinOn a 2) (spinOn a 3) + dot (spinOn a 2) (spinOn a 4) := by
      simp only [dot_eq, Pi.add_apply, add_mul, mul_add]; abel
    rw [this]; module
  rw [e6, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul] at e1
  generalize (dot (spinOn a 1) (spinOn a 2) + dot (spinOn a 1) (spinOn a 3) +
        dot (spinOn a 1) (spinOn a 4) + dot (spinOn a 2) (spinOn a 3) + dot (spinOn a 2) (spinOn a 4) +
        dot (spinOn a 3) (spinOn a 4)) * E = X at e1 ⊢
  have e7 : X = (1 / 2 : ℂ) • (((cas (a 1) + cas (a 2) + cas (a 3) + cas (a 4)) • E + (2 : ℂ) • X) -
      (cas (a 1) + cas (a 2) + cas (a 3) + cas (a 4)) • E) := by module
  rw [e7, e1]; module

lemma opT_mul (hE : ∀ k, tot a k * E = 0) : opT a * E =
    -(((dot (spinOn a 1) (cross (spinOn a 2) (spinOn a 3)) + dot (spinOn a 1) (cross (spinOn a 2) (spinOn a 4))) +
        (dot (spinOn a 1) (cross (spinOn a 3) (spinOn a 4)) + dot (spinOn a 2) (cross (spinOn a 3) (spinOn a 4)))) * E) := by
  have hs := spin_zero_mul hE
  have cc : ∀ {I K : Fin 5}, I ≠ K → Comm (spinOn a I) (spinOn a K) := spinOn_Comm a
  have t1 := triple_on_inv a (spinOn_isAng a 1) (spinOn_isAng a 2) (cc (by decide))
      (cc (by decide)) (cc (by decide)) (Comm.add_left' (cc (I := 3) (by decide)) (cc (I := 4) (by decide)))
      (Comm.add_left' (cc (I := 3) (by decide)) (cc (I := 4) (by decide)))
      (s := spinOn a 0) hs
  have t2 := triple_on_inv a (spinOn_isAng a 3) (spinOn_isAng a 4) (cc (by decide))
      (cc (by decide)) (cc (by decide)) (Comm.add_left' (cc (I := 1) (by decide)) (cc (I := 2) (by decide)))
      (Comm.add_left' (cc (I := 1) (by decide)) (cc (I := 2) (by decide)))
      (s := spinOn a 0) (E := E) (fun i => by
        rw [hs]; congr 2; simp only [opL, opK, Pi.add_apply]; abel)
  have hadd : ∀ x y z : Fin 3 → Op a, dot (x + y) z = dot x z + dot y z := fun x y z => by
    simp only [dot_eq, Pi.add_apply, add_mul]; abel
  have hc : ∀ I : Fin 5, I ≠ 1 → I ≠ 2 → dot (spinOn a I) (cross (spinOn a 1) (spinOn a 2)) =
      dot (spinOn a 1) (cross (spinOn a 2) (spinOn a I)) := by
    intro I h1 h2
    rw [← cross_dot _ _ _ (cc (by decide)) (cc h1.symm) (cc h2.symm)]
    refine dot_comm fun p q => ?_
    simp only [cross, mul_sub, sub_mul, ← mul_assoc, cc h1 p]
    simp only [mul_assoc, cc h2 p]
  have h0 : opT a = dot (spinOn a 0) (cross (spinOn a 1) (spinOn a 2)) +
    dot (spinOn a 0) (cross (spinOn a 3) (spinOn a 4)) := rfl
  rw [h0, Matrix.add_mul, t1, t2, hadd, hadd, hc 3 (by decide) (by decide), hc 4 (by decide) (by decide)]
  simp only [Matrix.add_mul]; abel

/-- **Formula (5)** on the invariant space. -/
theorem transfer_mul_inv (hE : ∀ k, tot a k * E = 0) (u : ℂ) : transfer a u * E =
    (u ^ 4 - 1 / 2 * (cas (a 0) - (cas (a 1) + cas (a 2) + cas (a 3) + cas (a 4))) * u ^ 2) • E -
      u • (opT a * E) + opQ a * E := by
  rw [transfer_expand, Matrix.add_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, sum_dots_mul hE, opT_mul hE, Matrix.one_mul]
  module

end ConservedQuantity
