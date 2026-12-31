/-
The matrix elements of `X = J₁·(J₂ × J₃)` and `Y = J₂·(J₄ × J₅)` in the basis `𝔅₂` of Appendix H: the selection
rules, the products, and the matrix of `K = 2 J₂·(J₁ + J₃) + 1/2`, which determines `X²`.
-/
import VolumeGap.SixAlgebra
import VolumeGap.SixBasis

namespace VolumeGap

open Matrix Finset Racah

/-- The properties of the basis of `exists_six_sites`. -/
structure IsSixBasis (n : ℕ) (e : SixSite → SpinIndex (sixSp n) → ℂ) : Prop where
  invalid : ∀ p, ¬ SixValid n p → e p = 0
  inv : ∀ p k, (∑ I, spinOn (sixSp n) I k) *ᵥ e p = 0
  orth : ∀ p q, star (e p) ⬝ᵥ e q = if p = q ∧ SixValid n p then 1 else 0
  complete : ∀ φ, (∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ φ = 0) →
    φ = ∑ p ∈ sixBox n, (star (e p) ⬝ᵥ φ) • e p
  cas13 : ∀ p, casimir (spinOn (sixSp n) 0 + spinOn (sixSp n) 2) *ᵥ e p = cas (sixC n p.1) • e p
  cas45 : ∀ p, casimir (spinOn (sixSp n) 3 + spinOn (sixSp n) 4) *ᵥ e p = cas (2 * p.2.1 + 1) • e p
  cas245 : ∀ p, casimir (spinOn (sixSp n) 1 + spinOn (sixSp n) 3 + spinOn (sixSp n) 4) *ᵥ e p =
    cas (sixH p.2.1 p.2.2) • e p

lemma cas_inj {a b : ℕ} (h : cas a = cas b) : a = b := by
  have h1 : ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0 := by unfold cas at h; linear_combination 4 * h
  have h2 : (a : ℂ) + b + 2 ≠ 0 := by exact_mod_cast (show a + b + 2 ≠ 0 by omega)
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2)

/-- `⟨e p, M e q⟩`. -/
noncomputable def sixBr {n : ℕ} (e : SixSite → SpinIndex (sixSp n) → ℂ)
    (M : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ) (p q : SixSite) : ℂ := star (e p) ⬝ᵥ (M *ᵥ e q)

namespace IsSixBasis

variable {n : ℕ} {e : SixSite → SpinIndex (sixSp n) → ℂ} (h : IsSixBasis n e)
include h

lemma expand {M : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ} (hM : IsScalarOp (sixSp n) M)
    (q : SixSite) : M *ᵥ e q = ∑ r ∈ sixBox n, sixBr e M r q • e r :=
  h.complete _ fun k => hM.mulVec (fun k => h.inv q k) k

omit h in
lemma mem_box {p : SixSite} (hp : SixValid n p) : p ∈ sixBox n := by
  simp only [sixBox, mem_product, mem_univ, mem_range, true_and, and_true]
  have := hp.1
  omega

lemma br_mul (M : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ)
    {M' : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ} (hM : IsScalarOp (sixSp n) M')
    (p q : SixSite) : sixBr e (M * M') p q = ∑ r ∈ sixBox n, sixBr e M p r * sixBr e M' r q := by
  rw [sixBr, ← mulVec_mulVec, h.expand hM, mulVec_sum, dotProduct_sum]
  exact sum_congr rfl fun r _ => by rw [mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]; rfl

lemma br_left {A M : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ} (hM : IsScalarOp (sixSp n) M)
    {v : SixSite → ℂ} (hA : ∀ p, A *ᵥ e p = v p • e p) (p q : SixSite) :
    sixBr e (A * M) p q = v p * sixBr e M p q := by
  by_cases hp : SixValid n p
  · rw [sixBr, ← mulVec_mulVec, h.expand hM, mulVec_sum, dotProduct_sum, sum_eq_single p]
    · rw [mulVec_smul, hA, dotProduct_smul, dotProduct_smul, h.orth]
      simp [hp, mul_comm]
    · intro r _ hr
      rw [mulVec_smul, hA, dotProduct_smul, dotProduct_smul, h.orth]
      simp [hr.symm]
    · exact fun h' => absurd (mem_box hp) h'
  · simp [sixBr, h.invalid p hp]

omit h in
lemma br_right (M : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ)
    {A : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ}
    {v : SixSite → ℂ} (hA : ∀ p, A *ᵥ e p = v p • e p) (p q : SixSite) :
    sixBr e (M * A) p q = v q * sixBr e M p q := by
  rw [sixBr, ← mulVec_mulVec, hA, mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl

lemma comm_rule {A M : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ} (hM : IsScalarOp (sixSp n) M)
    {v : SixSite → ℂ} (hA : ∀ p, A *ᵥ e p = v p • e p) (hc : M * A = A * M) {p q : SixSite}
    (hne : sixBr e M p q ≠ 0) : v p = v q := by
  have h1 := h.br_left hM hA p q
  rw [← hc, br_right M hA] at h1
  exact (mul_right_cancel₀ hne h1).symm

lemma anti_rule {A M : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ} (hM : IsScalarOp (sixSp n) M)
    {v : SixSite → ℂ} (hA : ∀ p, A *ᵥ e p = v p • e p) (hc : M * A = -(A * M)) {p q : SixSite}
    (hne : sixBr e M p q ≠ 0) : v p + v q = 0 := by
  have h1 := h.br_left hM hA p q
  have h2 : sixBr e (M * A) p q = -sixBr e (A * M) p q := by
    rw [hc, sixBr, neg_mulVec, dotProduct_neg]; rfl
  rw [br_right M hA, h1] at h2
  refine (mul_eq_zero.1 (?_ : (v p + v q) * sixBr e M p q = 0)).resolve_right hne
  linear_combination h2

omit h in
/-- A sum over the sites with two terms. -/
lemma sum_block {f : SixSite → ℂ} {ρ : Bool} {i : ℕ} (hi : i ≤ n)
    (hf : ∀ r, ¬ (r.1 = ρ ∧ r.2.1 = i) → f r = 0) :
    ∑ r ∈ sixBox n, f r = f (ρ, i, false) + f (ρ, i, true) := by
  rw [sixBox, sum_product, sum_eq_single ρ (fun ρ' _ hρ => sum_eq_zero fun r _ => hf _ fun h => hρ h.1)
    (by simp), sum_product, sum_eq_single i (fun j _ hj => sum_eq_zero fun r _ => hf _ fun h => hj h.2)
    (fun h => absurd (mem_range.2 (by omega)) h), Fintype.sum_bool, add_comm]

lemma br_one (p q : SixSite) : sixBr e 1 p q = if p = q ∧ SixValid n p then 1 else 0 := by
  rw [sixBr, one_mulVec, h.orth]

end IsSixBasis

/-! ### The operators -/

section Operators

variable (n : ℕ)

/-- `X = J₁·(J₂ × J₃)`. -/
noncomputable def opX := tripleProduct (sixSp n) 0 1 2
/-- `Y = J₂·(J₄ × J₅)`. -/
noncomputable def opY := tripleProduct (sixSp n) 1 3 4
/-- `C = 2 J₁·J₃ + 1/2`. -/
noncomputable def opC := halfOp (spinOn (sixSp n) 0) (spinOn (sixSp n) 2)
/-- `K = 2 J₂·(J₁ + J₃) + 1/2`. -/
noncomputable def opKK := halfOp (spinOn (sixSp n) 1) (spinOn (sixSp n) 0 + spinOn (sixSp n) 2)
/-- `H = 2 J₂·(J₄ + J₅) + 1/2`. -/
noncomputable def opHH := halfOp (spinOn (sixSp n) 1) (spinOn (sixSp n) 3 + spinOn (sixSp n) 4)

/-- The value of `C`. -/
noncomputable def valC (ρ : Bool) : ℂ := if ρ then ((n : ℂ) + 1) / 2 else -((n : ℂ) + 1) / 2
/-- The value of `H`. -/
noncomputable def valH (p : SixSite) : ℂ := if p.2.2 then (p.2.1 : ℂ) + 1 else -((p.2.1 : ℂ) + 1)

variable {n}

lemma six_ang (I : Fin 6) : IsAng (spinOn (sixSp n) I) := spinOn_comm (sixSp n) I

lemma six_Comm {I K : Fin 6} (hIK : I ≠ K) : Comm (spinOn (sixSp n) I) (spinOn (sixSp n) K) :=
  fun k l => spinOn_commute (sixSp n) hIK k l

lemma six_add_right {A : Type*} [Ring A] {x y z : Fin 3 → A} (h1 : Comm x y) (h2 : Comm x z) :
    Comm x (y + z) := fun k l => by simp only [Pi.add_apply, add_mul, mul_add, h1 k l, h2 k l]

lemma six_add_left {A : Type*} [Ring A] {x y z : Fin 3 → A} (h1 : Comm x z) (h2 : Comm y z) :
    Comm (x + y) z := fun k l => by simp only [Pi.add_apply, add_mul, mul_add, h1 k l, h2 k l]

lemma six_ang_add {A : Type*} [Ring A] [Algebra ℂ A] {x y : Fin 3 → A} (hx : IsAng x) (hy : IsAng y)
    (hxy : Comm x y) : IsAng (x + y) := fun k => by
  have a := hx k
  have b := hy k
  simp only [Pi.add_apply, mul_add, add_mul, smul_add, ← a, ← b, hxy k (k + 1), hxy (k + 1) k]
  abel

lemma pauli0 : IsPauli (spinOn (sixSp n) 0) := spinOn_isPauli _ rfl
lemma pauli1 : IsPauli (spinOn (sixSp n) 1) := spinOn_isPauli _ rfl

lemma six_vec (I : Fin 6) : IsVec (fun k => ∑ K, spinOn (sixSp n) K k) (spinOn (sixSp n) I) :=
  isVec_sum_spinOn _ I

lemma scalar_halfOp {x y : Fin 3 → Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ}
    (hx : IsVec (fun k => ∑ K, spinOn (sixSp n) K k) x) (hy : IsVec (fun k => ∑ K, spinOn (sixSp n) K k) y) :
    IsScalarOp (sixSp n) (halfOp x y) := IsScalarOp.halfOp hx hy

lemma scalarX : IsScalarOp (sixSp n) (opX n) := by
  have : opX n = _ := triple_eq_halfOp (pauli0 (n := n)) (six_Comm (by decide)) (six_Comm (by decide))
    (six_Comm (I := 1) (K := 2) (by decide))
  rw [this]
  have a := scalar_halfOp (six_vec (n := n) 0) (six_vec 1)
  have b := scalar_halfOp (six_vec (n := n) 0) (six_vec 2)
  exact ((a.mul b).sub (b.mul a)).smul _

lemma scalarY : IsScalarOp (sixSp n) (opY n) := by
  have : opY n = _ := triple_eq_halfOp (pauli1 (n := n)) (six_Comm (by decide)) (six_Comm (by decide))
    (six_Comm (I := 3) (K := 4) (by decide))
  rw [this]
  have a := scalar_halfOp (six_vec (n := n) 1) (six_vec 3)
  have b := scalar_halfOp (six_vec (n := n) 1) (six_vec 4)
  exact ((a.mul b).sub (b.mul a)).smul _

lemma scalarK : IsScalarOp (sixSp n) (opKK n) := scalar_halfOp (six_vec 1) ((six_vec 0).add (six_vec 2))
lemma scalarC : IsScalarOp (sixSp n) (opC n) := scalar_halfOp (six_vec 0) (six_vec 2)

lemma X_anti_C : opX n * opC n = -(opC n * opX n) :=
  triple_anti_right pauli0 (six_ang 2) (six_Comm (by decide)) (six_Comm (by decide)) (six_Comm (by decide))
    (spinOn_casimir (sixSp n) 2)

lemma opHH_eq : opHH n + (1 / 2 : ℂ) • 1 = halfOp (spinOn (sixSp n) 1) (spinOn (sixSp n) 3) +
    halfOp (spinOn (sixSp n) 1) (spinOn (sixSp n) 4) := by
  rw [opHH, halfOp_add]; abel

lemma Y_anti_H : opY n * (opHH n + (1 / 2 : ℂ) • 1) = -((opHH n + (1 / 2 : ℂ) • 1) * opY n) := by
  have a : opY n * halfOp (spinOn (sixSp n) 1) (spinOn (sixSp n) 3) = _ :=
    triple_anti_left pauli1 (six_ang 3) (six_Comm (by decide)) (six_Comm (by decide)) (six_Comm (by decide))
      (spinOn_casimir (sixSp n) 3)
  have b : opY n * halfOp (spinOn (sixSp n) 1) (spinOn (sixSp n) 4) = _ :=
    triple_anti_right pauli1 (six_ang 4) (six_Comm (by decide)) (six_Comm (by decide)) (six_Comm (by decide))
      (spinOn_casimir (sixSp n) 4)
  rw [opHH_eq, Matrix.mul_add, Matrix.add_mul, a, b, neg_add]
  rfl

/-- A scalar product commutes with one of other edges. -/
lemma dot_commute {A : Type*} [Ring A] {x y z w : Fin 3 → A} (h1 : Comm x z) (h2 : Comm x w) (h3 : Comm y z)
    (h4 : Comm y w) : dot x y * dot z w = dot z w * dot x y := by
  have : ∀ k l, x k * y k * (z l * w l) = z l * w l * (x k * y k) := fun k l => by
    rw [mul_assoc, ← mul_assoc (y k), h3 k l, mul_assoc (z l), h4 k l, ← mul_assoc, h1 k l, mul_assoc,
      ← mul_assoc (x k), h2 k l, mul_assoc, mul_assoc]
  simp only [dot, sum_mul_sum, this]
  exact sum_comm

lemma halfOp_dot_commute {A : Type*} [Ring A] [Algebra ℂ A] {x y z w : Fin 3 → A}
    (h : dot x y * dot z w = dot z w * dot x y) :
    halfOp x y * dot z w = dot z w * halfOp x y := by
  simp only [halfOp, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]

lemma X_comm_45 : opX n * casimir (spinOn (sixSp n) 3 + spinOn (sixSp n) 4) =
    casimir (spinOn (sixSp n) 3 + spinOn (sixSp n) 4) * opX n := by
  have e : opX n = _ := triple_eq_halfOp (pauli0 (n := n)) (six_Comm (by decide)) (six_Comm (by decide))
    (six_Comm (I := 1) (K := 2) (by decide))
  have c : ∀ I : Fin 6, I ≠ 3 → I ≠ 4 → Comm (spinOn (sixSp n) I) (spinOn (sixSp n) 3 + spinOn (sixSp n) 4) :=
    fun I h1 h2 => six_add_right (six_Comm h1) (six_Comm h2)
  have a : ∀ I K : Fin 6, I ≠ 3 → I ≠ 4 → K ≠ 3 → K ≠ 4 → _ := fun I K h1 h2 h3 h4 =>
    halfOp_dot_commute (dot_commute (c I h1 h2) (c I h1 h2) (c K h3 h4) (c K h3 h4))
  have a1 := a 0 1 (by decide) (by decide) (by decide) (by decide)
  have a2 := a 0 2 (by decide) (by decide) (by decide) (by decide)
  change opX n * dot _ _ = dot _ _ * opX n
  rw [e, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_assoc, a2, ← mul_assoc, a1, mul_assoc,
    mul_assoc (halfOp (spinOn (sixSp n) 0) (spinOn (sixSp n) 2)), a1, ← mul_assoc (halfOp _ _) (dot _ _), a2,
    mul_assoc]

lemma Y_comm_C : opY n * opC n = opC n * opY n := by
  have e : opY n = _ := triple_eq_halfOp (pauli1 (n := n)) (six_Comm (by decide)) (six_Comm (by decide))
    (six_Comm (I := 3) (K := 4) (by decide))
  have a : ∀ K : Fin 6, K ≠ 0 → K ≠ 2 → halfOp (spinOn (sixSp n) 1) (spinOn (sixSp n) K) * opC n =
      opC n * halfOp (spinOn (sixSp n) 1) (spinOn (sixSp n) K) := fun K h1 h2 => by
    have := halfOp_dot_commute (dot_commute (six_Comm (n := n) (I := 1) (K := 0) (by decide))
      (six_Comm (I := 1) (K := 2) (by decide)) (six_Comm h1) (six_Comm h2))
    rw [opC]
    nth_rewrite 2 [halfOp]
    nth_rewrite 2 [halfOp]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, this]
  have a1 := a 3 (by decide) (by decide)
  have a2 := a 4 (by decide) (by decide)
  rw [e, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_assoc, a2, ← mul_assoc, a1, mul_assoc,
    mul_assoc (halfOp (spinOn (sixSp n) 1) (spinOn (sixSp n) 4)), a1, ← mul_assoc (halfOp _ _) (opC n), a2,
    mul_assoc]

lemma Y_comm_245 : opY n * casimir (spinOn (sixSp n) 1 + spinOn (sixSp n) 3 + spinOn (sixSp n) 4) =
    casimir (spinOn (sixSp n) 1 + spinOn (sixSp n) 3 + spinOn (sixSp n) 4) * opY n := by
  set T := spinOn (sixSp n) 1 + spinOn (sixSp n) 3 + spinOn (sixSp n) 4 with hT
  have v1 : IsVec T (spinOn (sixSp n) 1) :=
    ((six_ang 1).isVec.add_left (six_Comm (by decide))).add_left (six_Comm (by decide))
  have v3 : IsVec T (spinOn (sixSp n) 3) := by
    rw [hT, add_comm (spinOn (sixSp n) 1)]
    exact ((six_ang 3).isVec.add_left (six_Comm (by decide))).add_left (six_Comm (by decide))
  have v4 : IsVec T (spinOn (sixSp n) 4) := by
    rw [hT, add_comm]
    exact (six_ang 4).isVec.add_left (six_add_left (six_Comm (by decide)) (six_Comm (by decide)))
  have e : opY n = _ := triple_eq_halfOp (pauli1 (n := n)) (six_Comm (by decide)) (six_Comm (by decide))
    (six_Comm (I := 3) (K := 4) (by decide))
  have c : ∀ k, T k * opY n = opY n * T k := by
    intro k
    have a : ∀ y, IsVec T y → T k * halfOp (spinOn (sixSp n) 1) y = halfOp (spinOn (sixSp n) 1) y * T k := by
      intro y hy
      simp only [halfOp, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        dot_comm_of_isVec v1 hy k]
    have a1 := a _ v3
    have a2 := a _ v4
    rw [e, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ← mul_assoc, a1, mul_assoc, a2, ← mul_assoc (T k),
      a2, mul_assoc (halfOp (spinOn (sixSp n) 1) (spinOn (sixSp n) 4)) (T k), a1, mul_assoc, mul_assoc]
  rw [casimir, Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun k _ => by rw [← mul_assoc, ← c, mul_assoc, ← c, mul_assoc]

lemma opC_eq : opC n = casimir (spinOn (sixSp n) 0 + spinOn (sixSp n) 2) - (cas n + 1 / 4) • 1 := by
  have h2 : dot (spinOn (sixSp n) 2) (spinOn (sixSp n) 2) = cas n • 1 := spinOn_casimir (sixSp n) 2
  rw [opC, halfOp_eq_dot pauli0 (six_Comm (by decide)), h2]
  change dot _ _ - _ - _ = dot _ _ - _
  module

lemma K_comm_C : opKK n * opC n = opC n * opKK n := by
  set v := spinOn (sixSp n) 0 + spinOn (sixSp n) 2 with hv
  have hvv : IsVec v v := (six_ang_add (six_ang 0) (six_ang 2) (six_Comm (by decide))).isVec
  have c1 : Comm (spinOn (sixSp n) 1) v := six_add_right (six_Comm (by decide)) (six_Comm (by decide))
  have a : dot (spinOn (sixSp n) 1) v * dot v v = dot v v * dot (spinOn (sixSp n) 1) v := by
    have b : ∀ k, spinOn (sixSp n) 1 k * dot v v = dot v v * spinOn (sixSp n) 1 k := by
      intro k
      simp only [dot, mul_sum, sum_mul]
      exact sum_congr rfl fun l _ => by rw [← mul_assoc, c1, mul_assoc, c1, mul_assoc]
    rw [dot, sum_mul, mul_sum]
    exact sum_congr rfl fun k _ => by
      rw [mul_assoc, dot_comm_of_isVec hvv hvv k, ← mul_assoc, b, mul_assoc]
  have := halfOp_dot_commute a
  rw [opC_eq, opKK, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  change _ * dot v v - _ = dot v v * _ - _
  rw [this]

lemma K_comm_45 : opKK n * casimir (spinOn (sixSp n) 3 + spinOn (sixSp n) 4) =
    casimir (spinOn (sixSp n) 3 + spinOn (sixSp n) 4) * opKK n := by
  have c : ∀ I : Fin 6, I ≠ 3 → I ≠ 4 → Comm (spinOn (sixSp n) I) (spinOn (sixSp n) 3 + spinOn (sixSp n) 4) :=
    fun I h1 h2 => six_add_right (six_Comm h1) (six_Comm h2)
  have c1 := c 1 (by decide) (by decide)
  have c2 := six_add_left (c 0 (by decide) (by decide)) (c 2 (by decide) (by decide))
  exact halfOp_dot_commute (dot_commute c1 c1 c2 c2)

lemma K_sq : opKK n * opKK n = opC n + (cas n + 1 / 2) • 1 := by
  rw [opC_eq, opKK, halfOp_sq pauli1 (six_ang_add (six_ang 0) (six_ang 2) (six_Comm (by decide)))
    (six_add_right (six_Comm (by decide)) (six_Comm (by decide)))]
  change dot _ _ + _ = dot _ _ - _ + _
  module

/-- `16 X² = (n + 1)² - (K + C - 1/2)²`. -/
lemma X_sq : (16 : ℂ) • (opX n * opX n) = (((n : ℂ) + 1) ^ 2) • 1 -
    (opKK n + opC n - (1 / 2 : ℂ) • 1) * (opKK n + opC n - (1 / 2 : ℂ) • 1) := by
  have h1 : dot (spinOn (sixSp n) 1) (spinOn (sixSp n) 1) = cas 1 • 1 := spinOn_casimir (sixSp n) 1
  have h2 : dot (spinOn (sixSp n) 2) (spinOn (sixSp n) 2) = cas n • 1 := spinOn_casimir (sixSp n) 2
  have key := half_triple (pauli0 (n := n)) (six_ang 1) (six_ang 2) (six_Comm (by decide)) (six_Comm (by decide))
    (six_Comm (by decide)) h1 h2
  have c01 : Comm (spinOn (sixSp n) 0) (spinOn (sixSp n) 1) := six_Comm (by decide)
  have c02 : Comm (spinOn (sixSp n) 0) (spinOn (sixSp n) 2) := six_Comm (by decide)
  have c12 : Comm (spinOn (sixSp n) 1) (spinOn (sixSp n) 2) := six_Comm (by decide)
  have e : dot (spinOn (sixSp n) 0 + spinOn (sixSp n) 1 + spinOn (sixSp n) 2)
      (spinOn (sixSp n) 0 + spinOn (sixSp n) 1 + spinOn (sixSp n) 2) - (cas 1 + cas n + 1 / 4) • 1 =
      opKK n + opC n - (1 / 2 : ℂ) • 1 := by
    have e1 : dot (spinOn (sixSp n) 0 + spinOn (sixSp n) 1 + spinOn (sixSp n) 2)
        (spinOn (sixSp n) 0 + spinOn (sixSp n) 1 + spinOn (sixSp n) 2) =
        dot (spinOn (sixSp n) 0) (spinOn (sixSp n) 0) + dot (spinOn (sixSp n) 1) (spinOn (sixSp n) 1) +
        dot (spinOn (sixSp n) 2) (spinOn (sixSp n) 2) +
        (2 : ℂ) • dot (spinOn (sixSp n) 0) (spinOn (sixSp n) 2) +
        (2 : ℂ) • dot (spinOn (sixSp n) 1) (spinOn (sixSp n) 0 + spinOn (sixSp n) 2) := by
      simp only [dot_eq, Pi.add_apply, mul_add, add_mul, ← c01 _ _, ← c02 _ _, ← c12 _ _]
      module
    rw [e1, pauli_dot_self pauli0, h1, h2, opKK, opC, halfOp, halfOp]
    module
  rw [e] at key
  refine key.trans ?_
  congr 2
  simp only [cas]; push_cast; ring

end Operators

end VolumeGap
