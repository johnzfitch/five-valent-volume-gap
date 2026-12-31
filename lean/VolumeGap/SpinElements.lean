/-
The operators of the five-valent vertex in the recoupling basis. The scalars `M = L·(J₂ - J₃)` and
`N = K·(J₄ - J₅)`, with `K = J₂ + J₃` and `L = J₄ + J₅`, act on the invariant space by matrices `m`, `n`
on the sites of the grid. `exists_small` lists the relations of `m` and `n` that determine them, and
expresses `i A_{α,β}` by them. "The Volume Gap at Five-Valent Vertices", Proposition 4.4.
-/
import VolumeGap.SpinSite

namespace VolumeGap

open Matrix Finset Racah

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

lemma _root_.VolumeGap.Racah.IsAng.isVec {J : Fin 3 → A} (h : IsAng J) : IsVec J J := by
  intro k
  refine ⟨rfl, h k, ?_⟩
  rw [← neg_sub, h k, neg_smul]

lemma _root_.VolumeGap.Racah.IsVec.add {T x y : Fin 3 → A} (h : IsVec T x) (h' : IsVec T y) :
    IsVec T (x + y) := by
  intro k
  obtain ⟨a1, a2, a3⟩ := h k
  obtain ⟨b1, b2, b3⟩ := h' k
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.add_apply, mul_add, add_mul, a1, b1]
  · simp only [Pi.add_apply, mul_add, add_mul, smul_add, ← a2, ← b2]; abel
  · simp only [Pi.add_apply, mul_add, add_mul, smul_add, ← a3, ← b3]; abel

lemma _root_.VolumeGap.Racah.IsVec.sub {T x y : Fin 3 → A} (h : IsVec T x) (h' : IsVec T y) :
    IsVec T (x - y) := by
  intro k
  obtain ⟨a1, a2, a3⟩ := h k
  obtain ⟨b1, b2, b3⟩ := h' k
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, mul_sub, sub_mul, a1, b1]
  · simp only [Pi.sub_apply, mul_sub, sub_mul, smul_sub, ← a2, ← b2]; abel
  · simp only [Pi.sub_apply, mul_sub, sub_mul, smul_sub, ← a3, ← b3]; abel

/-- A vector operator for `j` that commutes with `k` is one for `j + k`. -/
lemma _root_.VolumeGap.Racah.IsVec.add_left {j k x : Fin 3 → A} (h : IsVec j x) (h' : Comm k x) :
    IsVec (j + k) x := by
  intro i
  obtain ⟨a1, a2, a3⟩ := h i
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.add_apply, mul_add, add_mul, a1, h' i i]
  · simp only [Pi.add_apply, mul_add, add_mul, ← a2, h' i (i + 1)]; abel
  · simp only [Pi.add_apply, mul_add, add_mul, ← a3, h' (i + 1) i]; abel

/-- A scalar product of vector operators is a scalar. -/
lemma dot_comm_of_isVec {T x y : Fin 3 → A} (hx : IsVec T x) (hy : IsVec T y) (k : Fin 3) :
    T k * dot x y = dot x y * T k := by
  have key : ∀ i, T i * dot x y = dot x y * T i := by
    intro i
    have hs : dot x y = x i * y i + x (i + 1) * y (i + 1) + x (i + 2) * y (i + 2) := by
      rw [dot_eq]; fin_cases i <;> simp <;> abel
    have h2 : ∀ {x : Fin 3 → A}, IsVec T x → T i * x (i + 2) - x (i + 2) * T i =
        -Complex.I • x (i + 1) := by
      intro x h
      have := (h (i + 2)).2.2
      rwa [show i + 2 + 1 = i by fin_cases i <;> rfl,
        show i + 2 + 2 = i + 1 by fin_cases i <;> rfl] at this
    have x0 := (hx i).1
    have y0 := (hy i).1
    have x1 := sub_eq_iff_eq_add.1 (hx i).2.1
    have y1 := sub_eq_iff_eq_add.1 (hy i).2.1
    have x2 := sub_eq_iff_eq_add.1 (h2 hx)
    have y2 := sub_eq_iff_eq_add.1 (h2 hy)
    rw [hs]
    simp only [mul_add, add_mul, ← mul_assoc, x0, x1, x2]
    simp only [mul_assoc, y0, y1, y2, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  exact key k

variable {j k l : Fin 3 → A}

/-- The relations of `M = l·(j - k)` with `K² = (j + k)²`: the double commutator and the commutator
that gives the recursion of the links. -/
lemma pair_relations (hj : IsAng j) (hk : IsAng k) (hl : IsAng l) (hjk : Comm j k) (hlj : Comm l j)
    (hlk : Comm l k) {cj ck : ℂ} (h1 : dot j j = cj • 1) (h2 : dot k k = ck • 1) {C M G D : A}
    (hC : C = dot (j + k) (j + k)) (hM : M = dot l (j - k)) (hG : G = dot l (j + k))
    (hD : D = C * M - M * C) :
    D = (4 * Complex.I) • dot l (cross j k) ∧
    C * D - D * C = (2 : ℂ) • (C * M + M * C) - (4 * (cj - ck)) • G ∧
    M * D - D * M = -((2 : ℂ) • (M * M)) - (2 * (cj - ck)) • M + (2 : ℂ) • (G * G)
      - (2 : ℂ) • (G * C) + (4 * (cj + ck)) • G - (4 : ℂ) • (dot l l * C)
      + (4 * (cj + ck)) • dot l l := by
  have e1 := comm_pair hj hk hjk hlj hlk
  have e2 := comm_double hj hk hjk hlj hlk h1 h2
  have e3 := comm_link hj hk hl hjk hlj hlk h1 h2
  have hC' : C = (cj + ck) • 1 + (2 : ℂ) • dot j k := by
    rw [hC, dot_add_self hjk, h1, h2]; module
  rw [← hM] at e1 e2 e3
  rw [← hG] at e2 e3
  rw [← hC'] at e3
  have hD1 : D = (4 * Complex.I) • dot l (cross j k) := by
    have : D = (2 : ℂ) • (dot j k * M - M * dot j k) := by
      rw [hD, hC']; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [this, e1]; module
  refine ⟨hD1, ?_, ?_⟩
  · have : C * D - D * C = (4 : ℂ) • ((2 * Complex.I) •
        (dot j k * dot l (cross j k) - dot l (cross j k) * dot j k)) := by
      rw [hD1, hC']; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [this, e2, hC']; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  · have : M * D - D * M = (2 : ℂ) • ((2 * Complex.I) •
        (M * dot l (cross j k) - dot l (cross j k) * M)) := by
      rw [hD1]; simp only [smul_mul_assoc, mul_smul_comm]
      module
    rw [this, e3]
    module

end Algebra

section Vertex

variable (a : Fin 5 → ℕ)

/-- `J₂ - J₃`. -/
noncomputable def opU (k : Fin 3) : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  spinOn a 1 k - spinOn a 2 k

/-- `J₄ - J₅`. -/
noncomputable def opV (k : Fin 3) : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  spinOn a 3 k - spinOn a 4 k

lemma opK_eq_add : opK a = spinOn a 1 + spinOn a 2 := rfl
lemma opL_eq_add : opL a = spinOn a 3 + spinOn a 4 := rfl
lemma opU_eq_sub : opU a = spinOn a 1 - spinOn a 2 := rfl
lemma opV_eq_sub : opV a = spinOn a 3 - spinOn a 4 := rfl

lemma spinOn_isAng (I : Fin 5) : IsAng (spinOn a I) := spinOn_comm a I

lemma spinOn_Comm {I K : Fin 5} (h : I ≠ K) : Comm (spinOn a I) (spinOn a K) :=
  fun k l => spinOn_commute a h k l

lemma Comm.add_left' {A : Type*} [Ring A] {x y z : Fin 3 → A} (h : Comm x z) (h' : Comm y z) :
    Comm (x + y) z := fun k l => by simp only [Pi.add_apply, add_mul, mul_add, h k l, h' k l]

lemma Comm.sub_left' {A : Type*} [Ring A] {x y z : Fin 3 → A} (h : Comm x z) (h' : Comm y z) :
    Comm (x - y) z := fun k l => by simp only [Pi.sub_apply, sub_mul, mul_sub, h k l, h' k l]

lemma Comm.symm' {A : Type*} [Ring A] {x y : Fin 3 → A} (h : Comm x y) : Comm y x :=
  fun k l => (h l k).symm

/-- The total angular momentum. -/
noncomputable def tot (k : Fin 3) : Matrix (SpinIndex a) (SpinIndex a) ℂ := ∑ I, spinOn a I k

lemma tot_eq : tot a = spinOn a 0 + opK a + opL a := by
  ext1 k
  rw [tot, Fin.sum_univ_five]
  simp only [Pi.add_apply, opK, opL]
  abel

lemma isVec_tot (I : Fin 5) : IsVec (tot a) (spinOn a I) := by
  have key : ∀ k l, tot a k * spinOn a I l - spinOn a I l * tot a k =
      spinOn a I k * spinOn a I l - spinOn a I l * spinOn a I k := by
    intro k l
    rw [tot, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single I (fun K _ hK => ?_) (by simp)
    rw [spinOn_commute a hK, sub_self]
  intro k
  obtain ⟨-, h2, h3⟩ := (spinOn_isAng a I).isVec k
  exact ⟨sub_eq_zero.1 (by rw [key, sub_self]), by rw [key, h2], by rw [key, h3]⟩

/-- On invariant vectors a triple product with the first edge is one with the opposite pair. -/
lemma triple_on_inv {κ : Type*} [Fintype κ] {s j k l : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ}
    (hj : IsAng j) (hk : IsAng k) (hjk : Comm j k) (hsj : Comm s j) (hsk : Comm s k)
    (hlj : Comm l j) (hlk : Comm l k) {E : Matrix (SpinIndex a) κ ℂ}
    (h : ∀ i, s i * E = -((j i + k i + l i) * E)) :
    dot s (cross j k) * E = -(dot l (cross j k) * E) := by
  have c1 : ∀ {x : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ}, Comm x j → Comm x k →
      Comm x (cross j k) := by
    intro x h1 h2 p q
    simp only [cross, mul_sub, sub_mul, ← mul_assoc, h1 p]
    simp only [mul_assoc, h2 p]
  have h0 := dot_cross_add hj hk hjk
  rw [dot_comm (c1 hsj hsk), dot_comm (c1 hlj hlk)]
  have e : dot (cross j k) s * E = -((dot (cross j k) (j + k) + dot (cross j k) l) * E) := by
    simp only [dot_eq, Matrix.add_mul, Matrix.mul_assoc, h, Pi.add_apply, Matrix.mul_add,
      Matrix.mul_neg, neg_add]
    abel
  rw [e, h0, zero_add]

lemma normalForm_eq (α β : ℝ) : Complex.I • normalForm α β a =
    (4 : ℂ) • ((α : ℂ) • dot (spinOn a 0) (cross (spinOn a 1) (spinOn a 2)) +
      (β : ℂ) • dot (spinOn a 0) (cross (spinOn a 3) (spinOn a 4))) := by
  rw [normalForm, smul_smul, show Complex.I * (-4 * Complex.I) = 4 by
    linear_combination (-4 : ℂ) * Complex.I_mul_I]
  rfl

end Vertex

end VolumeGap
