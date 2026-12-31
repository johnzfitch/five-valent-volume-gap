/-
Helpers for `VolumeGap.Pencil`: the operators of `VolumeGap.PencilCore` for a representation `G` on three
legs and a spin `n / 2`, as matrices on the tensor product.
-/
import VolumeGap.PencilCore
import VolumeGap.PencilLeg
import VolumeGap.SpinElements

namespace VolumeGap

namespace PencilAux

open Finset Matrix Racah
open scoped Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

section Op

variable {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

lemma op_apply (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (i : m) :
    (toEuclideanLin A x) i = ∑ j, A i j * x j := rfl

lemma op_mul (A : Matrix l m ℂ) (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    toEuclideanLin (A * B) x = toEuclideanLin A (toEuclideanLin B x) :=
  congrArg (WithLp.toLp 2) (mulVec_mulVec _ _ _).symm

lemma op_one (x : EuclideanSpace ℂ n) : toEuclideanLin (1 : Matrix n n ℂ) x = x :=
  congrArg (WithLp.toLp 2) (one_mulVec _)

lemma op_pow (A : Matrix n n ℂ) (k : ℕ) (x : EuclideanSpace ℂ n) :
    toEuclideanLin (A ^ k) x = ((toEuclideanLin A : Module.End ℂ (EuclideanSpace ℂ n)) ^ k) x := by
  induction k with
  | zero => rw [pow_zero, op_one]; rfl
  | succ k ih => rw [pow_succ', op_mul, ih, psucc]

lemma op_adj (A : Matrix m n ℂ) (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    inner ℂ (toEuclideanLin Aᴴ x) y = inner ℂ x (toEuclideanLin A y) := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

lemma op_adj' {A B : Matrix n n ℂ} (h : Aᴴ = B) (x y : EuclideanSpace ℂ n) :
    inner ℂ (toEuclideanLin A x) y = inner ℂ x (toEuclideanLin B y) := by
  rw [← h, ← op_adj, conjTranspose_conjTranspose]

/-- The ladder relations of a representation. -/
lemma sl2_of_isAng {J : Fin 3 → Matrix n n ℂ} (h : IsAng J) :
    Sl2 (toEuclideanLin (J 2)) (toEuclideanLin (jPlus J)) (toEuclideanLin (jMinus J)) := by
  have a1 := h.r10; have a2 := h.r21; have a3 := h.r20
  have e1 : J 2 * jPlus J = jPlus J * J 2 + jPlus J := by
    simp only [jPlus, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, a2, a3]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  have e2 : J 2 * jMinus J = jMinus J * J 2 - jMinus J := by
    simp only [jMinus, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, a2, a3]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  have e3 : jPlus J * jMinus J = jMinus J * jPlus J + (2 : ℂ) • J 2 := by
    simp only [jPlus, jMinus, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, a1]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [← op_mul, e1, map_add, LinearMap.add_apply, op_mul]
  · rw [← op_mul, e2, map_sub, LinearMap.sub_apply, op_mul]
  · rw [← op_mul, e3, map_add, LinearMap.add_apply, op_mul, map_smul, LinearMap.smul_apply]

lemma jPlus_star {J : Fin 3 → Matrix n n ℂ} (h : ∀ k, (J k).IsHermitian) : (jPlus J)ᴴ = jMinus J := by
  rw [jPlus, jMinus, conjTranspose_add, conjTranspose_smul, (h 0).eq, (h 1).eq, Complex.star_def,
    Complex.conj_I, neg_smul, sub_eq_add_neg]

lemma jMinus_star {J : Fin 3 → Matrix n n ℂ} (h : ∀ k, (J k).IsHermitian) : (jMinus J)ᴴ = jPlus J := by
  rw [← jPlus_star h, conjTranspose_conjTranspose]

end Op

/-- `X·Y = X_z Y_z + (X₊ Y₋ + X₋ Y₊) / 2`. -/
lemma dot_ladder {A : Type*} [Ring A] [Algebra ℂ A] (x y : Fin 3 → A) : dot x y =
    x 2 * y 2 + (1 / 2 : ℂ) • ((x 0 + Complex.I • x 1) * (y 0 - Complex.I • y 1) +
      (x 0 - Complex.I • x 1) * (y 0 + Complex.I • y 1)) := by
  rw [dot_eq]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)

section Tensor

variable {K : Type*} [Fintype K] [DecidableEq K] (n : ℕ)

/-- An operator on the three legs. -/
abbrev up3 (A : Matrix K K ℂ) : Matrix (K × Fin (n + 1)) (K × Fin (n + 1)) ℂ := A ⊗ₖ 1

/-- An operator on the last leg. -/
abbrev up5 (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (K × Fin (n + 1)) (K × Fin (n + 1)) ℂ := (1 : Matrix K K ℂ) ⊗ₖ B

/-- The angular momentum of the four legs. -/
noncomputable def four (G : Fin 3 → Matrix K K ℂ) : Fin 3 → Matrix (K × Fin (n + 1)) (K × Fin (n + 1)) ℂ :=
  (fun k => up3 n (G k)) + fun k => up5 n (spinMat n k)

variable {n}

lemma up3_apply (A : Matrix K K ℂ) (h : EuclideanSpace ℂ (K × Fin (n + 1))) (p : K) (j : Fin (n + 1)) :
    (toEuclideanLin (up3 n A) h) (p, j) = ∑ q, A p q * h (q, j) := by
  rw [op_apply, Fintype.sum_prod_type]
  simp [kroneckerMap_apply, one_apply]

lemma up5_apply (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (h : EuclideanSpace ℂ (K × Fin (n + 1)))
    (p : K) (j : Fin (n + 1)) :
    (toEuclideanLin (up5 n B) h) (p, j) = ∑ i, B j i * h (p, i) := by
  rw [op_apply, Fintype.sum_prod_type]
  simp [kroneckerMap_apply, one_apply, ite_mul, Finset.sum_ite_eq]

lemma up3_mul (A B : Matrix K K ℂ) : up3 n A * up3 n B = up3 n (A * B) := by
  rw [← mul_kronecker_mul, one_mul]

lemma up3_add (A B : Matrix K K ℂ) : up3 n (A + B) = up3 n A + up3 n B := add_kronecker _ _ _
lemma up3_smul (c : ℂ) (A : Matrix K K ℂ) : up3 n (c • A) = c • up3 n A := smul_kronecker _ _ _
lemma up3_sub (A B : Matrix K K ℂ) : up3 n (A - B) = up3 n A - up3 n B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, up3_add, up3_smul, neg_one_smul, ← sub_eq_add_neg]

lemma up5_add (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    up5 (K := K) n (A + B) = up5 n A + up5 n B := kronecker_add _ _ _
lemma up5_smul (c : ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    up5 (K := K) n (c • A) = c • up5 n A := kronecker_smul _ _ _
lemma up5_sub (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    up5 (K := K) n (A - B) = up5 n A - up5 n B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, up5_add, up5_smul, neg_one_smul, ← sub_eq_add_neg]

lemma up3_up5 (A : Matrix K K ℂ) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    up3 n A * up5 n B = up5 n B * up3 n A := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp

lemma four_apply (G : Fin 3 → Matrix K K ℂ) (k : Fin 3) :
    four n G k = up3 n (G k) + up5 n (spinMat n k) := rfl

lemma jPlus_four (G : Fin 3 → Matrix K K ℂ) :
    jPlus (four n G) = up3 n (jPlus G) + up5 n (spinPlus n) := by
  rw [← jPlus_spinMat]
  simp only [jPlus, four, Pi.add_apply, up3_add, up5_add, up3_smul, up5_smul]; module

lemma jMinus_four (G : Fin 3 → Matrix K K ℂ) :
    jMinus (four n G) = up3 n (jMinus G) + up5 n (spinPlus n)ᴴ := by
  rw [← jMinus_spinMat]
  simp only [jMinus, four, Pi.add_apply, up3_sub, up5_sub, up3_smul, up5_smul]; module

lemma four_herm {G : Fin 3 → Matrix K K ℂ} (hG : ∀ k, (G k).IsHermitian) (k : Fin 3) :
    (four n G k).IsHermitian := by
  change (up3 n (G k) + up5 n (spinMat n k))ᴴ = _
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, (hG k).eq,
    (spinMat_isHermitian n k).eq, conjTranspose_one, conjTranspose_one]
  rfl

lemma up3_isAng {G : Fin 3 → Matrix K K ℂ} (hG : IsAng G) : IsAng (fun k => up3 n (G k)) := by
  intro k
  dsimp only
  rw [up3_mul, up3_mul, ← up3_sub, hG k, up3_smul]

lemma up3_isVec {G U : Fin 3 → Matrix K K ℂ} (h : IsVec G U) :
    IsVec (fun k => up3 n (G k)) (fun k => up3 n (U k)) := by
  intro k
  obtain ⟨h1, h2, h3⟩ := h k
  simp only [up3_mul, ← up3_sub, h1, h2, h3, up3_smul, and_self]

lemma up5_isAng : IsAng (fun k => up5 (K := K) n (spinMat n k)) := by
  intro k
  dsimp only [up5]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, ← up5_sub, spinMat_comm, up5_smul]

lemma four_isAng {G : Fin 3 → Matrix K K ℂ} (hG : IsAng G) : IsAng (four n G) := by
  intro k
  have h1 := up3_isAng (n := n) hG k
  have h2 := up5_isAng (K := K) (n := n) k
  dsimp only at h1 h2
  simp only [four, Pi.add_apply, add_mul, mul_add, smul_add, ← h1, ← h2, up3_up5]
  abel

lemma four_isVec {G U : Fin 3 → Matrix K K ℂ} (h : IsVec G U) :
    IsVec (four n G) (fun k => up3 n (U k)) :=
  (up3_isVec h).add_left fun _ _ => (up3_up5 _ _).symm

variable (K n) in
/-- The component `m₅ = j₅`. -/
def comp : Matrix K (K × Fin (n + 1)) ℂ := (1 : Matrix (K × Fin (n + 1)) _ ℂ).submatrix (fun p => (p, 0)) id

lemma comp_apply (h : EuclideanSpace ℂ (K × Fin (n + 1))) (p : K) :
    (toEuclideanLin (comp K n) h) p = h (p, 0) := by
  rw [op_apply]
  simp [comp, one_apply]

lemma comp_mul_star : comp K n * (comp K n)ᴴ = 1 := by
  ext p q
  rw [mul_apply]
  simp [comp, one_apply, conjTranspose_apply]

lemma comp_up3 (A : Matrix K K ℂ) (h : EuclideanSpace ℂ (K × Fin (n + 1))) :
    toEuclideanLin (comp K n) (toEuclideanLin (up3 n A) h) =
      toEuclideanLin A (toEuclideanLin (comp K n) h) := by
  ext p
  rw [comp_apply, up3_apply, op_apply]
  simp only [comp_apply]

/-- The operators of the pencil satisfy the relations of `Core`. -/
theorem core {G U : Fin 3 → Matrix K K ℂ} (hG : IsRep G) (hU : IsVec G U)
    (hUh : ∀ k, (U k).IsHermitian) (S : ℕ) {N : ℕ} (hN : 0 < N) (hnil : jPlus G ^ N = 0) :
    Core S n N (toEuclideanLin (G 2)) (toEuclideanLin (jPlus G)) (toEuclideanLin (jMinus G))
      (toEuclideanLin (U 2)) (toEuclideanLin (jPlus U)) (toEuclideanLin (jMinus U))
      (toEuclideanLin (four n G 2)) (toEuclideanLin (jPlus (four n G)))
      (toEuclideanLin (jMinus (four n G)))
      (toEuclideanLin (up3 n (U 2))) (toEuclideanLin (up3 n (jPlus U)))
      (toEuclideanLin (up3 n (jMinus U)))
      (toEuclideanLin (dot (fun k => up3 n (U k)) (four n G)))
      (toEuclideanLin (comp K n)ᴴ) (toEuclideanLin (comp K n)) := by
  have hL := four_isAng (n := n) hG.ang
  have hLh := four_herm (n := n) hG.herm
  have hv := four_isVec (n := n) hU
  have hD : ∀ k, four n G k * dot (fun k => up3 n (U k)) (four n G) =
      dot (fun k => up3 n (U k)) (four n G) * four n G k := dot_comm_of_isVec hv hL.isVec
  have hDh : (dot (fun k => up3 n (U k)) (four n G))ᴴ = dot (fun k => up3 n (U k)) (four n G) := by
    rw [dot, conjTranspose_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [conjTranspose_mul, (hLh k).eq, conjTranspose_kronecker, (hUh k).eq, conjTranspose_one]
    exact (hv k).1
  have hDP : jPlus (four n G) * dot (fun k => up3 n (U k)) (four n G) =
      dot (fun k => up3 n (U k)) (four n G) * jPlus (four n G) := by
    rw [jPlus, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hD, hD]
  have hDM : jMinus (four n G) * dot (fun k => up3 n (U k)) (four n G) =
      dot (fun k => up3 n (U k)) (four n G) * jMinus (four n G) := by
    rw [jMinus, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hD, hD]
  have κM : ∀ h, toEuclideanLin (comp K n) (toEuclideanLin (jMinus (four n G)) h) =
      toEuclideanLin (jMinus G) (toEuclideanLin (comp K n) h) := by
    intro h
    rw [jMinus_four, map_add, LinearMap.add_apply, map_add, comp_up3]
    convert add_zero _
    ext p
    rw [comp_apply, up5_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [spinPlus_conjTranspose_apply, ite_eq_right (by simp), zero_mul]
  have κZ : ∀ h, toEuclideanLin (comp K n) (toEuclideanLin (four n G 2) h) =
      toEuclideanLin (G 2) (toEuclideanLin (comp K n) h) +
        ((n : ℂ) / 2) • toEuclideanLin (comp K n) h := by
    intro h
    rw [four_apply, map_add, LinearMap.add_apply, map_add, comp_up3]
    congr 1
    ext p
    rw [comp_apply, up5_apply, sum_eq_single 0]
    · rw [spinMat_two, diagonal_apply_eq, PiLp.smul_apply, comp_apply]
      simp [spinWeight]
    · intro i _ hi
      rw [spinMat_two, diagonal_apply_ne _ hi.symm, zero_mul]
    · simp
  have adjι : ∀ v h, inner ℂ (toEuclideanLin (comp K n)ᴴ v) h = inner ℂ v (toEuclideanLin (comp K n) h) :=
    fun v h => op_adj _ v h
  have Pι : ∀ v, toEuclideanLin (jPlus (four n G)) (toEuclideanLin (comp K n)ᴴ v) =
      toEuclideanLin (comp K n)ᴴ (toEuclideanLin (jPlus G) v) := fun v =>
    ext_inner_right ℂ fun h => by
      rw [op_adj' (jPlus_star hLh), adjι, κM, ← op_adj' (jPlus_star hG.herm), adjι]
  have Zι : ∀ v, toEuclideanLin (four n G 2) (toEuclideanLin (comp K n)ᴴ v) =
      toEuclideanLin (comp K n)ᴴ (toEuclideanLin (G 2) v) +
        ((n : ℂ) / 2) • toEuclideanLin (comp K n)ᴴ v := fun v =>
    ext_inner_right ℂ fun h => by
      rw [op_adj' (hLh 2), adjι, κZ, inner_add_right, inner_add_left, inner_smul_left, inner_smul_right,
        adjι, adjι, op_adj' (hG.herm 2)]
      congr 3
      rw [map_div₀, Complex.conj_natCast]
      congr 1
      exact (Complex.conj_ofReal 2).symm
  have κinj : ∀ h, toEuclideanLin (jPlus (four n G)) h = 0 → toEuclideanLin (comp K n) h = 0 → h = 0 := by
    intro h h1 h0
    have key : ∀ i (hi : i < n + 1), ∀ p, h (p, ⟨i, hi⟩) = 0 := by
      intro i
      induction i with
      | zero => intro hi p; exact (comp_apply h p).symm.trans (by rw [h0]; rfl)
      | succ i ih =>
        intro hi p
        have h2 := congrArg (fun x : EuclideanSpace ℂ (K × Fin (n + 1)) => x (p, ⟨i, by omega⟩)) h1
        dsimp only at h2
        rw [jPlus_four, map_add, LinearMap.add_apply, PiLp.add_apply, up3_apply, up5_apply] at h2
        have h3 := act_plus_lt (fun j => h (p, j)) i hi
        simp only [act, smul_eq_mul] at h3
        rw [h3, sum_eq_zero fun q _ => by rw [ih, mul_zero], zero_add, PiLp.zero_apply] at h2
        exact (mul_eq_zero.1 h2).resolve_left (lk_ne (by omega) (by omega))
    ext ⟨p, i⟩
    exact key i i.2 p
  have Deq : ∀ h, toEuclideanLin (dot (fun k => up3 n (U k)) (four n G)) h =
      toEuclideanLin (up3 n (U 2)) (toEuclideanLin (four n G 2) h) + (1 / 2 : ℂ) •
        (toEuclideanLin (up3 n (jPlus U)) (toEuclideanLin (jMinus (four n G)) h) +
          toEuclideanLin (up3 n (jMinus U)) (toEuclideanLin (jPlus (four n G)) h)) := by
    intro h
    have e : dot (fun k => up3 n (U k)) (four n G) = up3 n (U 2) * four n G 2 + (1 / 2 : ℂ) •
        (up3 n (jPlus U) * jMinus (four n G) + up3 n (jMinus U) * jPlus (four n G)) := by
      rw [dot_ladder]
      simp only [jPlus, jMinus, up3_add, up3_sub, up3_smul]
    rw [e, map_add, LinearMap.add_apply, op_mul, map_smul, LinearMap.smul_apply, map_add,
      LinearMap.add_apply, op_mul, op_mul]
  have κι : ∀ v, toEuclideanLin (comp K n) (toEuclideanLin (comp K n)ᴴ v) = v := fun v => by
    rw [← op_mul, comp_mul_star, op_one]
  have nil : ∀ v, ((toEuclideanLin (jPlus G) : Module.End ℂ (EuclideanSpace ℂ K)) ^ N) v = 0 :=
    fun v => by rw [← op_pow, hnil, map_zero, LinearMap.zero_apply]
  have sG := sl2_of_isAng hG.ang
  have sL := sl2_of_isAng hL
  have aL := op_adj' (jPlus_star hLh)
  have κU : ∀ (A : Matrix K K ℂ) h, toEuclideanLin (comp K n) (toEuclideanLin (up3 n A) h) =
      toEuclideanLin A (toEuclideanLin (comp K n) h) := fun A h => comp_up3 A h
  generalize dot (fun k => up3 n (U k)) (four n G) = Dm at *
  have DZ : ∀ h, toEuclideanLin Dm (toEuclideanLin (four n G 2) h) =
      toEuclideanLin (four n G 2) (toEuclideanLin Dm h) := fun h => by rw [← op_mul, ← op_mul, hD]
  have DP : ∀ h, toEuclideanLin Dm (toEuclideanLin (jPlus (four n G)) h) =
      toEuclideanLin (jPlus (four n G)) (toEuclideanLin Dm h) := fun h => by
    rw [← op_mul, ← op_mul, hDP]
  have DM : ∀ h, toEuclideanLin Dm (toEuclideanLin (jMinus (four n G)) h) =
      toEuclideanLin (jMinus (four n G)) (toEuclideanLin Dm h) := fun h => by
    rw [← op_mul, ← op_mul, hDM]
  have Ds := op_adj' hDh
  exact ⟨sG, sL, aL, adjι, κι, Pι, Zι, κZ, κM, κU _, κU _, κinj, Deq, DZ, DP, DM, Ds, hN, nil⟩

end Tensor

end PencilAux

end VolumeGap
