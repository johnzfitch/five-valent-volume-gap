/-
Helpers for `VolumeGap.Pencil`: the total spin `G` of three legs and the vector operator
`U = J₂ × J₃ + J₂ × J₄ + J₃ × J₄`.
-/
import VolumeGap.PencilTensor

namespace VolumeGap

namespace PencilAux

open Finset Matrix Racah

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Ring

variable {A : Type*} [Ring A] [Algebra ℂ A] {j k : Fin 3 → A}

/-- `j × k` is a vector operator for `j + k`. -/
lemma isVec_cross (hj : IsAng j) (hk : IsAng k) (hjk : Comm j k) : IsVec (j + k) (cross j k) := by
  have a1 := hj.r10; have a2 := hj.r21; have a3 := hj.r20
  have b1 := hk.r10; have b2 := hk.r21; have b3 := hk.r20
  have c := fun p q => (hjk p q).symm
  intro i
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, cross_zero, cross_one, cross_two, Pi.add_apply, mul_add,
    add_mul, sub_mul, mul_sub, mul_assoc, a1, a2, a3, b1, b2, b3, c, assoc_rule a1, assoc_rule a2,
    assoc_rule a3, assoc_rule b1, assoc_rule b2, assoc_rule b3, assoc_rule (c _ _), smul_mul_assoc,
    mul_smul_comm] <;>
  module

lemma isAng_add (hj : IsAng j) (hk : IsAng k) (hjk : Comm j k) : IsAng (j + k) := by
  intro i
  simp only [Pi.add_apply, mul_add, add_mul, smul_add, ← hj i, ← hk i, hjk _ _]
  abel

lemma comm_cross {l : Fin 3 → A} (h1 : Comm l j) (h2 : Comm l k) : Comm l (cross j k) := by
  intro p q
  simp only [cross, mul_sub, sub_mul, ← mul_assoc, h1 p]
  simp only [mul_assoc, h2 p]

end Ring

variable (a : Fin 3 → ℕ)

/-- `G`. -/
noncomputable def gT (k : Fin 3) : Matrix (SpinIndex a) (SpinIndex a) ℂ := ∑ I, spinOn a I k

/-- `U`. -/
noncomputable def uT : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  cross (spinOn a 0) (spinOn a 1) + cross (spinOn a 0) (spinOn a 2) + cross (spinOn a 1) (spinOn a 2)

lemma gT_eq : gT a = spinOn a 0 + spinOn a 1 + spinOn a 2 := by
  ext1 k; exact Fin.sum_univ_three _

lemma sComm {I K : Fin 3} (h : I ≠ K) : Comm (spinOn a I) (spinOn a K) :=
  fun k l => spinOn_commute a h k l

lemma gT_isRep : IsRep (gT a) where
  herm k := by
    change (∑ I, spinOn a I k)ᴴ = _
    rw [conjTranspose_sum]
    exact sum_congr rfl fun I _ => spinOn_isHermitian a I k
  ang := by
    rw [gT_eq]
    refine isAng_add (isAng_add (spinOn_comm a 0) (spinOn_comm a 1) (sComm a (by decide)))
      (spinOn_comm a 2) ?_
    exact Comm.add_left' (sComm a (show (0 : Fin 3) ≠ 2 by decide)) (sComm a (show (1 : Fin 3) ≠ 2 by decide))

lemma uT_isVec : IsVec (gT a) (uT a) := by
  have h : ∀ {I K L : Fin 3}, I ≠ K → I ≠ L → K ≠ L → gT a = spinOn a I + spinOn a K + spinOn a L →
      IsVec (gT a) (cross (spinOn a I) (spinOn a K)) := by
    intro I K L h1 h2 h3 h
    rw [h]
    exact (isVec_cross (spinOn_comm a I) (spinOn_comm a K) (sComm a h1)).add_left
      (comm_cross (sComm a h2.symm) (sComm a h3.symm))
  refine ((h (L := 2) (by decide) (by decide) (by decide) (gT_eq a)).add
    (h (L := 1) (by decide) (by decide) (by decide) ?_)).add
    (h (L := 0) (by decide) (by decide) (by decide) ?_)
  · rw [gT_eq]; abel
  · rw [gT_eq]; abel

lemma uT_herm (k : Fin 3) : (uT a k).IsHermitian := by
  have h : ∀ {I K : Fin 3}, I ≠ K → (cross (spinOn a I) (spinOn a K) k).IsHermitian := by
    intro I K h
    change (spinOn a I (k + 1) * spinOn a K (k + 2) - spinOn a I (k + 2) * spinOn a K (k + 1))ᴴ = _
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, (spinOn_isHermitian a _ _).eq,
      (spinOn_isHermitian a _ _).eq, (spinOn_isHermitian a _ _).eq, (spinOn_isHermitian a _ _).eq,
      ← spinOn_commute a h, ← spinOn_commute a h]
    rfl
  exact ((h (by decide)).add (h (by decide))).add (h (by decide))

/-- `G₊` raises the weight by one. -/
lemma gPlus_apply_ne {p q : SpinIndex a} (h : jPlus (gT a) p q ≠ 0) :
    ∑ I, (q I : ℕ) = ∑ I, (p I : ℕ) + 1 := by
  have e : jPlus (gT a) = ∑ I, onEdge a I (spinPlus (a I)) := by
    simp only [jPlus, gT, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun I _ => ?_
    rw [spinOn_eq_onEdge, spinOn_eq_onEdge, ← onEdge_smul, ← onEdge_add, ← jPlus_spinMat]
    rfl
  rw [e, Matrix.sum_apply] at h
  obtain ⟨I, -, hI⟩ := exists_ne_zero_of_sum_ne_zero h
  simp only [onEdge] at hI
  split_ifs at hI with h1
  · rw [spinPlus_apply] at hI
    split_ifs at hI with h2
    · rw [← add_sum_erase _ _ (mem_univ I), ← add_sum_erase _ (fun I => (p I : ℕ)) (mem_univ I), ← h2,
        sum_congr rfl fun L hL => by rw [← h1 L (ne_of_mem_erase hL)]]
      ring
    · exact absurd rfl hI
  · exact absurd rfl hI

lemma gPlus_nil : jPlus (gT a) ^ (a 0 + a 1 + a 2 + 1) = 0 := by
  have key : ∀ k, ∀ p q : SpinIndex a, (jPlus (gT a) ^ k) p q ≠ 0 →
      ∑ I, (q I : ℕ) = ∑ I, (p I : ℕ) + k := by
    intro k
    induction k with
    | zero =>
      intro p q h
      rw [pow_zero, one_apply] at h
      split_ifs at h with h1
      · rw [h1]; rfl
      · exact absurd rfl h
    | succ k ih =>
      intro p q h
      rw [pow_succ, mul_apply] at h
      obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero h
      rw [gPlus_apply_ne a (right_ne_zero_of_mul hr), ih _ _ (left_ne_zero_of_mul hr)]
      ring
  ext p q
  by_contra h
  have h1 := key _ p q h
  have h2 : ∑ I, (q I : ℕ) ≤ ∑ I, a I := sum_le_sum fun I _ => Nat.lt_succ_iff.1 (q I).2
  rw [Fin.sum_univ_three a] at h2
  omega

/-- The relations of the pencil for three spins and `a₅ = n`. -/
theorem core_three (S n : ℕ) :
    Core S n (a 0 + a 1 + a 2 + 1) (toEuclideanLin (gT a 2)) (toEuclideanLin (jPlus (gT a)))
      (toEuclideanLin (jMinus (gT a))) (toEuclideanLin (uT a 2)) (toEuclideanLin (jPlus (uT a)))
      (toEuclideanLin (jMinus (uT a)))
      (toEuclideanLin (four n (gT a) 2)) (toEuclideanLin (jPlus (four n (gT a))))
      (toEuclideanLin (jMinus (four n (gT a))))
      (toEuclideanLin (up3 n (uT a 2))) (toEuclideanLin (up3 n (jPlus (uT a))))
      (toEuclideanLin (up3 n (jMinus (uT a))))
      (toEuclideanLin (dot (fun k => up3 n (uT a k)) (four n (gT a))))
      (toEuclideanLin (comp (SpinIndex a) n)ᴴ) (toEuclideanLin (comp (SpinIndex a) n)) :=
  core (gT_isRep a) (uT_isVec a) (uT_herm a) S (Nat.succ_pos _) (gPlus_nil a)

end PencilAux

end VolumeGap
