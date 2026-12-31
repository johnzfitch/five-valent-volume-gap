/-
Helpers for `ThreeSpin.PencilForm`: the commutator identities of Section 7 of "The Three-Spin Limit of
the Five-Valent Volume Operator" in an algebra: `U·G = K`, `N = U_z G_z - U_z + U₊ G₋`, `[G², U_z]`, and
the selection rule of a vector operator.
-/
import ThreeSpin.GridAlg
import VolumeGap.Pencil

namespace ThreeSpin

namespace PForm

open Finset Matrix VolumeGap VolumeGap.Racah VolumeGap.PencilAux

set_option linter.unusedSimpArgs false

section Ring

variable {A : Type*} [Ring A] [Algebra ℂ A] {G U : Fin 3 → A}

/-- `[G², U_z] = G₊ U₋ - U₊ G₋`. -/
lemma sq_comm (hG : IsAng G) (hU : IsVec G U) : dot G G * U 2 - U 2 * dot G G =
    (G 0 + Complex.I • G 1) * (U 0 - Complex.I • U 1) -
      (U 0 + Complex.I • U 1) * (G 0 - Complex.I • G 1) := by
  have a1 := hG.r10; have a2 := hG.r21; have a3 := hG.r20
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := vec_rules hU
  simp only [dot_eq, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, a1, a2, a3, p0, p1, p2, p3, p4,
      p5, p6, assoc_rule a1, assoc_rule a2, assoc_rule a3, assoc_rule (p0 _), assoc_rule p1,
      assoc_rule p2, assoc_rule p3, assoc_rule p4, assoc_rule p5, assoc_rule p6, smul_mul_assoc,
      mul_smul_comm]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)

/-- `[G₊, U₋] = 2 U_z`. -/
lemma plus_minus (hU : IsVec G U) : (G 0 + Complex.I • G 1) * (U 0 - Complex.I • U 1) =
    (U 0 - Complex.I • U 1) * (G 0 + Complex.I • G 1) + (2 : ℂ) • U 2 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := vec_rules hU
  simp only [mul_add, add_mul, mul_sub, sub_mul, p0, p1, p2, p3, p4, p5, p6, smul_mul_assoc, mul_smul_comm]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)

/-- `U·G - [G², U_z] / 2 = U_z G_z - U_z + U₊ G₋`. -/
lemma nForm (hG : IsAng G) (hU : IsVec G U) :
    dot U G - (1 / 2 : ℂ) • (dot G G * U 2 - U 2 * dot G G) =
      U 2 * G 2 - U 2 + (U 0 + Complex.I • U 1) * (G 0 - Complex.I • G 1) := by
  rw [sq_comm hG hU, plus_minus hU, dot_ladder]
  module

/-- The selection rule of a vector operator. -/
lemma double_comm (hG : IsAng G) (hU : IsVec G U) :
    dot G G * (dot G G * U 2 - U 2 * dot G G) - (dot G G * U 2 - U 2 * dot G G) * dot G G =
      (2 : ℂ) • (dot G G * U 2 + U 2 * dot G G) - (4 : ℂ) • (G 2 * dot G U) := by
  have a1 := hG.r10; have a2 := hG.r21; have a3 := hG.r20
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := vec_rules hU
  have hc : ∀ k, dot G G * G k = G k * dot G G := fun k => (dot_comm_of_isVec hG.isVec hG.isVec k).symm
  have hD : ∀ {V : Fin 3 → A}, IsVec G V → dot G G * V 2 - V 2 * dot G G =
      (2 * Complex.I) • (G 1 * V 0 - G 0 * V 1) - (2 : ℂ) • V 2 := by
    intro V hV
    obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := vec_rules hV
    simp only [dot_eq, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, a1, a2, a3, p0, p1, p2, p3, p4,
      p5, p6, assoc_rule a1, assoc_rule a2, assoc_rule a3, assoc_rule (p0 _), assoc_rule p1,
      assoc_rule p2, assoc_rule p3, assoc_rule p4, assoc_rule p5, assoc_rule p6, smul_mul_assoc,
      mul_smul_comm]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  rw [hD hU]
  simp only [dot_eq, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_smul, mul_assoc,
    a1, a2, a3, p0, p1, p2, p3, p4,
    p5, p6, assoc_rule a1, assoc_rule a2, assoc_rule a3, assoc_rule (p0 _), assoc_rule p1,
    assoc_rule p2, assoc_rule p3, assoc_rule p4, assoc_rule p5, assoc_rule p6, smul_mul_assoc,
    mul_smul_comm, mul_neg, smul_neg]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq, I_cube]; try ring_nf)

/-- `U·G = K`. -/
lemma dot_uG {x y z : Fin 3 → A} (hx : IsAng x) (hy : IsAng y) (hz : IsAng z) (hxy : Comm x y)
    (hxz : Comm x z) (hyz : Comm y z) :
    dot (cross x y + cross x z + cross y z) (x + y + z) = dot x (cross y z) := by
  have e1 := dot_cross_add hx hy hxy
  have e2 := dot_cross_add hx hz hxz
  have e3 := dot_cross_add hy hz hyz
  have c1 := fun p q => (hxy p q).symm
  have c2 := fun p q => (hxz p q).symm
  have c3 := fun p q => (hyz p q).symm
  have s : dot (cross x y + cross x z + cross y z) (x + y + z) =
      dot (cross x y) (x + y) + dot (cross x z) (x + z) + dot (cross y z) (y + z) +
        dot (cross x y) z + dot (cross x z) y + dot (cross y z) x := by
    simp only [dot_eq, Pi.add_apply, mul_add, add_mul]; abel
  rw [s, e1, e2, e3]
  simp only [dot_eq, cross_zero, cross_one, cross_two, mul_add, add_mul, sub_mul, mul_sub, mul_assoc,
    c1, c2, c3, assoc_rule (c1 _ _), assoc_rule (c2 _ _), assoc_rule (c3 _ _)]
  abel

end Ring

section Three

variable (a : Fin 3 → ℕ)

lemma dot_uT_gT : dot (uT a) (gT a) = tripleProduct a 0 1 2 := by
  rw [uT, gT_eq]
  exact dot_uG (spinOn_comm a 0) (spinOn_comm a 1) (spinOn_comm a 2) (sComm a (by decide))
    (sComm a (by decide)) (sComm a (by decide))

/-- `N = U_z G_z - U_z + U₊ G₋`. -/
lemma nForm_three : tripleProduct a 0 1 2 - (1 / 2 : ℂ) •
      (dot (gT a) (gT a) * uT a 2 - uT a 2 * dot (gT a) (gT a)) =
    uT a 2 * gT a 2 - uT a 2 + jPlus (uT a) * jMinus (gT a) := by
  rw [← dot_uT_gT]
  exact nForm (gT_isRep a).ang (uT_isVec a)

lemma triple_comm (k : Fin 3) : gT a k * tripleProduct a 0 1 2 = tripleProduct a 0 1 2 * gT a k := by
  rw [← dot_uT_gT]
  exact dot_comm_of_isVec (uT_isVec a) (gT_isRep a).ang.isVec k

lemma gsq_comm (k : Fin 3) : gT a k * dot (gT a) (gT a) = dot (gT a) (gT a) * gT a k :=
  dot_comm_of_isVec (gT_isRep a).ang.isVec (gT_isRep a).ang.isVec k

lemma dot_gT_uT : dot (gT a) (uT a) = tripleProduct a 0 1 2 := by
  rw [← dot_uT_gT, dot, dot]
  exact sum_congr rfl fun k _ => (uT_isVec a k).1

lemma triple_gsq : dot (gT a) (gT a) * tripleProduct a 0 1 2 =
    tripleProduct a 0 1 2 * dot (gT a) (gT a) := by
  rw [dot, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, triple_comm, ← mul_assoc, triple_comm, mul_assoc]

/-- The selection rule. -/
lemma double_three : dot (gT a) (gT a) * (dot (gT a) (gT a) * uT a 2 - uT a 2 * dot (gT a) (gT a)) -
      (dot (gT a) (gT a) * uT a 2 - uT a 2 * dot (gT a) (gT a)) * dot (gT a) (gT a) =
    (2 : ℂ) • (dot (gT a) (gT a) * uT a 2 + uT a 2 * dot (gT a) (gT a)) -
      (4 : ℂ) • (gT a 2 * tripleProduct a 0 1 2) := by
  rw [← dot_gT_uT]
  exact double_comm (gT_isRep a).ang (uT_isVec a)

end Three

end PForm

end ThreeSpin
