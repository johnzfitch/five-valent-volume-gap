/-
The blocks of the difference and of the vector product of two angular momenta between the spins of the pair
(`block_cases`): `J_I × J_K` changes the spin `l` of the pair by one, and between `l` and `l - 1` it is `∓ i l / 2`
times `J_I - J_K`. For equal spins the difference has no diagonal block (`block_diag`).
-/
import ConservedQuantity.PairSpec
import ConservedQuantity.Expand

namespace ConservedQuantity

open Matrix Finset VolumeGap Racah

set_option linter.unusedSectionVars false

variable {n : ℕ} (a : Fin n → ℕ) {I K : Fin n}

lemma spinAng (I : Fin n) : IsAng (spinOn a I) := spinOn_comm a I

lemma spinComm {I K : Fin n} (h : I ≠ K) : Comm (spinOn a I) (spinOn a K) := fun k l => spinOn_commute a h k l

lemma pairCas_eq_dot (I K : Fin n) : pairCas a I K = dot (spinOn a I + spinOn a K) (spinOn a I + spinOn a K) := rfl

lemma spin_casimir_dot (I : Fin n) : dot (spinOn a I) (spinOn a I) = cas (a I) • (1 : Op a) := spinOn_casimir a I

lemma pairCas_eq (hIK : I ≠ K) :
    pairCas a I K = (cas (a I) + cas (a K)) • (1 : Op a) + (2 : ℂ) • dot (spinOn a I) (spinOn a K) := by
  rw [pairCas_eq_dot, dot_add_self (spinComm a hIK), spin_casimir_dot, spin_casimir_dot]; module

lemma pair_isVec_add (hIK : I ≠ K) : IsVec (spinOn a I + spinOn a K) (spinOn a I + spinOn a K) :=
  ((spinAng a I).isVec.add_left (spinComm a hIK.symm)).add
    (by rw [add_comm (spinOn a I)]; exact (spinAng a K).isVec.add_left (spinComm a hIK))

lemma pair_isVec_sub (hIK : I ≠ K) : IsVec (spinOn a I + spinOn a K) (spinOn a I - spinOn a K) :=
  ((spinAng a I).isVec.add_left (spinComm a hIK.symm)).sub
    (by rw [add_comm (spinOn a I)]; exact (spinAng a K).isVec.add_left (spinComm a hIK))

/-- The sum of the pair commutes with `(J_I + J_K)²`. -/
lemma pairCas_comm_add (hIK : I ≠ K) (k : Fin 3) :
    pairCas a I K * (spinOn a I + spinOn a K) k = (spinOn a I + spinOn a K) k * pairCas a I K :=
  (dot_comm_of_isVec (pair_isVec_add a hIK) (pair_isVec_add a hIK) k).symm

/-- The unit vector `k` as a vector operator. -/
lemma single_dot {A : Type*} [Ring A] (k : Fin 3) (y : Fin 3 → A) : dot (Pi.single k 1) y = y k := by
  rw [dot, Finset.sum_eq_single k]
  · simp
  · intro l _ hl; simp [hl]
  · simp

lemma single_comm {A : Type*} [Ring A] (k : Fin 3) (y : Fin 3 → A) : Comm (Pi.single k 1) y := by
  intro p q
  by_cases h : p = k
  · subst h; simp
  · simp [h]

/-- `[(J_I + J_K)², J_I - J_K] = 4 i J_I × J_K`. -/
lemma pairCas_comm_sub (hIK : I ≠ K) (k : Fin 3) :
    pairCas a I K * (spinOn a I - spinOn a K) k - (spinOn a I - spinOn a K) k * pairCas a I K =
      (4 * Complex.I) • cross (spinOn a I) (spinOn a K) k := by
  have h := comm_pair (spinAng a I) (spinAng a K) (spinComm a hIK) (single_comm k (spinOn a I)) (single_comm k (spinOn a K))
  rw [single_dot, single_dot] at h
  rw [pairCas_eq a hIK, show (4 * Complex.I : ℂ) = 2 * (2 * Complex.I) by ring, mul_smul, ← h]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

lemma pairCas_double (hIK : I ≠ K) (k : Fin 3) :
    (4 * Complex.I) • (pairCas a I K * cross (spinOn a I) (spinOn a K) k - cross (spinOn a I) (spinOn a K) k * pairCas a I K) =
      (2 : ℂ) • (pairCas a I K * (spinOn a I - spinOn a K) k + (spinOn a I - spinOn a K) k * pairCas a I K) -
        (4 * (cas (a I) - cas (a K))) • (spinOn a I + spinOn a K) k := by
  have h := comm_double (spinAng a I) (spinAng a K) (spinComm a hIK) (single_comm k (spinOn a I)) (single_comm k (spinOn a K))
    (spin_casimir_dot a I) (spin_casimir_dot a K)
  rw [single_dot, single_dot, single_dot] at h
  have e : (4 * Complex.I) • (pairCas a I K * cross (spinOn a I) (spinOn a K) k - cross (spinOn a I) (spinOn a K) k * pairCas a I K) =
      (4 : ℂ) • ((2 * Complex.I) • (dot (spinOn a I) (spinOn a K) * cross (spinOn a I) (spinOn a K) k -
        cross (spinOn a I) (spinOn a K) k * dot (spinOn a I) (spinOn a K))) := by
    rw [pairCas_eq a hIK]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [e, h, pairCas_eq a hIK]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- The spin of the pair on an eigenvector. -/
noncomputable def lam (I K : Fin n) (i : SpinIndex a) : ℝ := spinOf ((pairCas_isHermitian a I K).eigenvalues i)

lemma lam_spec (hIK : I ≠ K) (i : SpinIndex a) :
    ∃ x : ℕ, lam a I K i = (x : ℝ) / 2 ∧
      (pairCas_isHermitian a I K).eigenvalues i = lam a I K i * (lam a I K i + 1) := by
  obtain ⟨x, -, -, -, h1, h2⟩ := spin_eigenvalue a hIK i
  exact ⟨x, h2, by rw [lam, h2, h1]⟩

/-- **The blocks** between the spins of the pair. -/
theorem block_cases (hIK : I ≠ K) (k : Fin 3) (i j : SpinIndex a) :
    let D := eig (pairCas_isHermitian a I K) ((spinOn a I - spinOn a K) k) i j
    let X := eig (pairCas_isHermitian a I K) (cross (spinOn a I) (spinOn a K) k) i j
    (lam a I K i = lam a I K j ∧ X = 0) ∨
      (lam a I K i = lam a I K j + 1 ∧ X = -(Complex.I / 2) * lam a I K i * D) ∨
      (lam a I K j = lam a I K i + 1 ∧ X = Complex.I / 2 * lam a I K j * D) ∨ (D = 0 ∧ X = 0) := by
  intro D X
  have hA := pairCas_isHermitian a I K
  obtain ⟨x, hx, ex⟩ := lam_spec a hIK i
  obtain ⟨y, hy, ey⟩ := lam_spec a hIK j
  have h1 : ((hA.eigenvalues i : ℂ) - hA.eigenvalues j) * D = 4 * Complex.I * X := by
    have := congrArg (fun M => eig hA M i j) (pairCas_comm_sub a hIK k)
    simp only [eig_sub, eig_smul, Matrix.sub_apply, Matrix.smul_apply, eig_self_mul, eig_mul_self, smul_eq_mul] at this
    linear_combination this
  have hX : X = -(Complex.I / 4) * (((hA.eigenvalues i : ℂ) - hA.eigenvalues j) * D) := by
    rw [h1]; linear_combination X * Complex.I_mul_I
  rw [ex, ey] at hX
  by_cases hl : lam a I K i = lam a I K j
  · left; refine ⟨hl, ?_⟩; rw [hX, hl]; ring
  right
  have hne : hA.eigenvalues i ≠ hA.eigenvalues j := fun h => hl (by rw [lam, lam, h])
  have hP := eig_eq_zero_of_commute hA (pairCas_comm_add a hIK k) hne
  have h2 : 4 * Complex.I * (((hA.eigenvalues i : ℂ) - hA.eigenvalues j) * X) =
      2 * (((hA.eigenvalues i : ℂ) + hA.eigenvalues j) * D) := by
    have := congrArg (fun M => eig hA M i j) (pairCas_double a hIK k)
    simp only [eig_sub, eig_add, eig_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, eig_self_mul, eig_mul_self,
      smul_eq_mul, hP] at this
    linear_combination this
  by_cases hD : D = 0
  · right; right; exact ⟨hD, by rw [hX, hD]; ring⟩
  have h3 : (((hA.eigenvalues i : ℂ) - hA.eigenvalues j) ^ 2 - 2 * ((hA.eigenvalues i : ℂ) + hA.eigenvalues j)) * D = 0 := by
    linear_combination h2 + ((hA.eigenvalues i : ℂ) - hA.eigenvalues j) * h1
  have h4 := (mul_eq_zero.1 h3).resolve_right hD
  rw [ex, ey, hx, hy] at h4
  have h5 : ((x : ℤ) - y - 2) * (x - y + 2) * ((x + y) * (x + y + 4)) = 0 := by
    have : (((x : ℂ) - y - 2) * (x - y + 2) * ((x + y) * (x + y + 4))) = 0 := by
      push_cast at h4; linear_combination 16 * h4
    exact_mod_cast this
  have hxy : (x : ℤ) ≠ y := by
    intro h; apply hl; rw [hx, hy]; have : x = y := by exact_mod_cast h
    rw [this]
  have h6 : (x : ℤ) = y + 2 ∨ (y : ℤ) = x + 2 := by
    rcases mul_eq_zero.1 h5 with h | h
    · rcases mul_eq_zero.1 h with h | h <;> omega
    · rcases mul_eq_zero.1 h with h | h <;> omega
  rcases h6 with h | h
  · left
    have h7 : lam a I K i = lam a I K j + 1 := by
      have : (x : ℝ) = y + 2 := by exact_mod_cast h
      rw [hx, hy, this]; ring
    refine ⟨h7, ?_⟩
    rw [hX, h7]; push_cast; ring
  · right; left
    have h7 : lam a I K j = lam a I K i + 1 := by
      have : (y : ℝ) = x + 2 := by exact_mod_cast h
      rw [hx, hy, this]; ring
    refine ⟨h7, ?_⟩
    rw [hX, h7]; push_cast; ring

lemma eig_add_star (k : Fin 3) (i m : SpinIndex a) :
    eig (pairCas_isHermitian a I K) ((spinOn a I + spinOn a K) k) m i =
      star (eig (pairCas_isHermitian a I K) ((spinOn a I + spinOn a K) k) i m) := by
  have h6 : ((spinOn a I + spinOn a K) k)ᴴ = (spinOn a I + spinOn a K) k :=
    (spinOn_isHermitian a I k).add (spinOn_isHermitian a K k)
  have h7 := congrFun (congrFun (eig_conjTranspose (pairCas_isHermitian a I K) ((spinOn a I + spinOn a K) k)) m) i
  rwa [h6, conjTranspose_apply] at h7

/-- The sum annihilates the states in which the pair has the spin zero. -/
lemma add_zero_row {i : SpinIndex a} (h0 : (pairCas_isHermitian a I K).eigenvalues i = 0) (k : Fin 3) (m : SpinIndex a) :
    eig (pairCas_isHermitian a I K) ((spinOn a I + spinOn a K) k) i m = 0 := by
  have hA := pairCas_isHermitian a I K
  have h1 : ∑ k, ∑ m, Complex.normSq (eig hA ((spinOn a I + spinOn a K) k) i m) = 0 := by
    have h2 := eig_self hA
    have h3 : eig hA (pairCas a I K) i i = ∑ k, ∑ m, (Complex.normSq (eig hA ((spinOn a I + spinOn a K) k) i m) : ℂ) := by
      have h4 : pairCas a I K = (spinOn a I + spinOn a K) 0 * (spinOn a I + spinOn a K) 0 +
        (spinOn a I + spinOn a K) 1 * (spinOn a I + spinOn a K) 1 +
        (spinOn a I + spinOn a K) 2 * (spinOn a I + spinOn a K) 2 := by rw [pairCas_eq_dot, dot_eq]
      refine (congrArg (fun M => eig hA M i i) h4).trans ?_
      rw [eig_add, eig_add, Matrix.add_apply, Matrix.add_apply, eig_mul, eig_mul, eig_mul, Fin.sum_univ_three]
      have h5 : ∀ k, (eig hA ((spinOn a I + spinOn a K) k) * eig hA ((spinOn a I + spinOn a K) k)) i i =
          ∑ m, (Complex.normSq (eig hA ((spinOn a I + spinOn a K) k) i m) : ℂ) := by
        intro k
        rw [Matrix.mul_apply]
        refine sum_congr rfl fun m _ => ?_
        rw [eig_add_star a k i m, Complex.star_def, Complex.mul_conj]
      rw [h5, h5, h5]
    rw [h2, diagonal_apply_eq, h0] at h3
    exact_mod_cast h3.symm
  have h2 := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun m _ => Complex.normSq_nonneg _).1 h1 k (mem_univ _)
  exact Complex.normSq_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun m _ => Complex.normSq_nonneg _).1 h2 m (mem_univ _))

/-- For equal spins the difference has no block from `l` to `l`. -/
theorem block_diag (hIK : I ≠ K) (hs : a I = a K) (k : Fin 3) {i j : SpinIndex a} (hl : lam a I K i = lam a I K j) :
    eig (pairCas_isHermitian a I K) ((spinOn a I - spinOn a K) k) i j = 0 := by
  have hA := pairCas_isHermitian a I K
  obtain ⟨x, hx, ex⟩ := lam_spec a hIK i
  obtain ⟨y, hy, ey⟩ := lam_spec a hIK j
  have hμ : hA.eigenvalues i = hA.eigenvalues j := by rw [ex, ey, hl]
  by_cases h0 : hA.eigenvalues i = 0
  · -- the spin zero
    have hP : ∀ k m, eig hA ((spinOn a I + spinOn a K) k) i m = 0 := fun k m => add_zero_row a h0 k m
    have hP' : ∀ k m, eig hA ((spinOn a I + spinOn a K) k) m j = 0 := fun k m => by
      have h1 := eig_add_star a (I := I) (K := K) k j m
      rw [add_zero_row a (hμ ▸ h0) k m, star_zero] at h1
      exact h1
    have h1 := (pair_isVec_sub a hIK (k + 1)).2.1
    rw [show k + 1 + 2 = k by fin_cases k <;> rfl] at h1
    have h2 := congrArg (fun M => eig hA M i j) h1
    simp only [eig_sub, eig_smul, eig_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, hP, hP', zero_mul, mul_zero,
      sum_const_zero, sub_zero, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left Complex.I_ne_zero
  · have := congrArg (fun M => eig hA M i j) (pairCas_double a hIK k)
    simp only [eig_sub, eig_add, eig_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, eig_self_mul, eig_mul_self,
      smul_eq_mul, hs, ← hμ] at this
    have h2 : (hA.eigenvalues i : ℂ) * eig hA ((spinOn a I - spinOn a K) k) i j = 0 := by
      linear_combination (-1 / 4 : ℂ) * this
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast h0)

end ConservedQuantity
