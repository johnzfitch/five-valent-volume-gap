/-
The coefficients of the transfer polynomial in an abstract algebra (`half_trace`): four commuting vector
operators give the dot products, the triple products and the operator `Q`.
-/
import ConservedQuantity.RTT

namespace ConservedQuantity

open Matrix Finset VolumeGap Racah

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {A : Type*} [Ring A] [Algebra ℂ A] {a b c e : Fin 3 → A}

/-- The matrix `s + i σ·x`. -/
noncomputable def svec (s : A) (x : Fin 3 → A) : Matrix (Fin 2) (Fin 2) A := fun p q =>
  (if p = q then s else 0) + Complex.I • ∑ k, pauli k p q • x k

lemma svec_apply (s : A) (x : Fin 3 → A) : svec s x 0 0 = s + Complex.I • x 2 ∧
    svec s x 0 1 = Complex.I • x 0 + x 1 ∧ svec s x 1 0 = Complex.I • x 0 - x 1 ∧
    svec s x 1 1 = s - Complex.I • x 2 := by
  have hI := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [svec, Fin.sum_univ_three, pauli, smul_smul, sub_eq_add_neg]

/-- The product of two sites: a scalar and a vector part. -/
lemma site_mul (u v : ℂ) : site a u * site b v =
    svec ((u * v) • (1 : A) - dot a b) (fun k => v • a k + u • b k - cross a b k) := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, (site_apply a u).1, (site_apply a u).2.1,
      (site_apply a u).2.2.1, (site_apply a u).2.2.2, (site_apply b v).1, (site_apply b v).2.1,
      (site_apply b v).2.2.1, (site_apply b v).2.2.2, dot_eq, cross_zero, cross_one, cross_two,
      (svec_apply _ _).1, (svec_apply _ _).2.1, (svec_apply _ _).2.2.1, (svec_apply _ _).2.2.2,
      mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_sub, smul_smul] <;>
    (match_scalars <;> (ring_nf; try simp only [Complex.I_sq, I_cube, Complex.I_pow_four]; try ring_nf))

/-- The half trace of the product of two such matrices. -/
lemma half_trace_mul (s s' : A) (x y : Fin 3 → A) :
    (1 / 2 : ℂ) • Matrix.trace (svec s x * svec s' y) = s * s' - dot x y := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, dot_eq,
      (svec_apply _ _).1, (svec_apply _ _).2.1, (svec_apply _ _).2.2.1, (svec_apply _ _).2.2.2,
      mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq, I_cube, Complex.I_pow_four]; try ring_nf)

/-- `(x × y)·z = x·(y × z)`. -/
lemma cross_dot (x y z : Fin 3 → A) (hyz : Comm x y) (hxz : Comm x z) (h : Comm y z) : dot (cross x y) z = dot x (cross y z) := by
  have c1 := fun p q => (hyz p q).symm
  have c2 := fun p q => (hxz p q).symm
  have c3 := fun p q => (h p q).symm
  simp only [dot_eq, cross_zero, cross_one, cross_two, mul_sub, sub_mul, mul_assoc, c1, c2, c3, assoc_rule (c1 _ _),
    assoc_rule (c2 _ _), assoc_rule (c3 _ _)]
  abel

/-- `(a × b)·(c × e) = (a·c)(b·e) - (a·e)(b·c)`. -/
lemma cross_dot_cross (hab : Comm a b) (hac : Comm a c) (hae : Comm a e) (hbc : Comm b c) (hbe : Comm b e)
    (hce : Comm c e) : dot (cross a b) (cross c e) = dot a c * dot b e - dot a e * dot b c := by
  have c1 := fun p q => (hab p q).symm
  have c2 := fun p q => (hac p q).symm
  have c3 := fun p q => (hae p q).symm
  have c4 := fun p q => (hbc p q).symm
  have c5 := fun p q => (hbe p q).symm
  have c6 := fun p q => (hce p q).symm
  simp only [dot_eq, cross_zero, cross_one, cross_two, mul_sub, sub_mul, mul_add, add_mul, mul_assoc, c1, c2, c3, c4, c5, c6,
    assoc_rule (c1 _ _), assoc_rule (c2 _ _), assoc_rule (c3 _ _), assoc_rule (c4 _ _), assoc_rule (c5 _ _),
    assoc_rule (c6 _ _)]
  abel

/-- **The coefficients of the transfer polynomial.** -/
theorem half_trace (hab : Comm a b) (hac : Comm a c) (hae : Comm a e) (hbc : Comm b c) (hbe : Comm b e)
    (hce : Comm c e) (u : ℂ) :
    (1 / 2 : ℂ) • Matrix.trace (site a u * site b u * site c u * site e u) =
      u ^ 4 • (1 : A) - u ^ 2 • (dot a b + dot a c + dot a e + dot b c + dot b e + dot c e) +
        u • ((dot a (cross b c) + dot a (cross b e)) + (dot a (cross c e) + dot b (cross c e))) +
        (dot a b * dot c e - dot a c * dot b e + dot a e * dot b c) := by
  have h1 := cross_dot_cross hab hac hae hbc hbe hce
  have h2 := cross_dot a b c hab hac hbc
  have h3 := cross_dot a b e hab hae hbe
  rw [Matrix.mul_assoc (site a u * site b u), site_mul, site_mul, half_trace_mul]
  have h4 : dot (fun k => u • a k + u • b k - cross a b k) (fun k => u • c k + u • e k - cross c e k) =
      (u ^ 2) • (dot a c + dot a e + dot b c + dot b e) - u • (dot a (cross c e) + dot b (cross c e))
        - u • (dot (cross a b) c + dot (cross a b) e) + dot (cross a b) (cross c e) := by
    simp only [dot_eq, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [h4, h1, h2, h3]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

end ConservedQuantity
