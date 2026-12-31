/-
Lemma 2.1 of "The Three-Spin Limit of the Five-Valent Volume Operator", the symmetries: the spectrum
of `U_z` is symmetric, it is the same for `M` and `-M`, and it does not depend on the order of the
three spins (`isUz_neg`, `isUz_weight_neg`, `isUz_perm`).
-/
import ThreeSpin.GridSpace

namespace ThreeSpin

open Matrix Finset VolumeGap VolumeGap.Racah
open scoped Kronecker

variable {a : Fin 3 → ℕ} {M : ℤ} {μ : ℝ}

/-! ### Complex conjugation -/

/-- The signs of the three components under complex conjugation. -/
def cs : Fin 3 → ℂ := ![1, -1, 1]

lemma spinMat_conj (n : ℕ) (k : Fin 3) (i j : Fin (n + 1)) :
    star (spinMat n k i j) = cs k * spinMat n k i j := by
  have h1 : star (spinPlus n i j) = spinPlus n i j := by
    rw [spinPlus_apply]; split_ifs <;> simp
  have h2 : star ((spinPlus n)ᴴ i j) = (spinPlus n)ᴴ i j := by
    rw [spinPlus_conjTranspose_apply]; split_ifs <;> simp
  fin_cases k
  · change star (spinMat n 0 i j) = 1 * spinMat n 0 i j
    rw [spinMat_zero, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_mul, star_add, h1, h2]
    simp [mul_comm]
  · change star (spinMat n 1 i j) = -1 * spinMat n 1 i j
    rw [spinMat_one, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_mul, star_sub, h1, h2]
    simp; ring
  · change star (spinMat n 2 i j) = 1 * spinMat n 2 i j
    rw [spinMat_two, diagonal_apply]
    split_ifs <;> simp [spinWeight]

lemma spinOn_conj (I k : Fin 3) (p q : SpinIndex a) :
    star (spinOn a I k p q) = cs k * spinOn a I k p q := by
  unfold spinOn
  split_ifs
  · exact spinMat_conj _ _ _ _
  · simp

lemma mul_conj {n : Type*} [Fintype n] {A B : Matrix n n ℂ} {s t : ℂ}
    (hA : ∀ p q, star (A p q) = s * A p q) (hB : ∀ p q, star (B p q) = t * B p q) (p q : n) :
    star ((A * B) p q) = s * t * (A * B) p q := by
  rw [mul_apply, star_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [star_mul, hA, hB]; ring

lemma crossZ_conj (I K : Fin 3) (p q : SpinIndex a) :
    star (crossZ a I K p q) = -crossZ a I K p q := by
  rw [crossZ, Matrix.sub_apply, star_sub, mul_conj (spinOn_conj I 0) (spinOn_conj K 1),
    mul_conj (spinOn_conj I 1) (spinOn_conj K 0)]
  simp [cs]; ring

lemma star_mulVec_conj {n : Type*} [Fintype n] {A : Matrix n n ℂ} {s : ℂ}
    (hA : ∀ p q, star (A p q) = s * A p q) (ψ : n → ℂ) : s • (A *ᵥ star ψ) = star (A *ᵥ ψ) := by
  ext p
  simp only [mulVec, dotProduct, Pi.smul_apply, Pi.star_apply, star_sum, smul_eq_mul, mul_sum, star_mul,
    hA]
  exact sum_congr rfl fun r _ => by ring

lemma isUz_neg_imp (h : IsUzEigenvalue a M μ) : IsUzEigenvalue a M (-μ) := by
  rw [isUzEigenvalue_iff_mulVec] at h ⊢
  obtain ⟨ψ, h1, h2, h3⟩ := h
  refine ⟨star ψ, ?_, star_ne_zero.2 h2, ?_⟩
  · have := star_mulVec_conj (A := totZ a) (s := 1) (fun p q => by
      rw [totZ, Matrix.sum_apply, star_sum, mul_sum]
      exact sum_congr rfl fun I _ => spinOn_conj I 2 p q) ψ
    rw [one_smul, h1, star_smul] at this
    rw [this]; congr 1; simp
  · have := star_mulVec_conj (A := uz a) (s := -1) (fun p q => by
      rw [uz, Matrix.add_apply, Matrix.add_apply, star_add, star_add, crossZ_conj, crossZ_conj,
        crossZ_conj]; ring) ψ
    rw [h3, star_smul, neg_one_smul, neg_eq_iff_eq_neg] at this
    rw [this, ← neg_smul]; congr 1; simp

lemma isUz_neg : IsUzEigenvalue a M (-μ) ↔ IsUzEigenvalue a M μ :=
  ⟨fun h => by simpa using isUz_neg_imp h, isUz_neg_imp⟩

/-! ### The rotation by `π` about the first axis -/

/-- The signs of the three components under the rotation. -/
def rs : Fin 3 → ℂ := ![1, -1, -1]

lemma spinPlus_rev (n : ℕ) (i j : Fin (n + 1)) :
    spinPlus n i.rev j.rev = (spinPlus n)ᴴ i j := by
  rw [spinPlus_apply, spinPlus_conjTranspose_apply]
  have hi := i.2; have hj := j.2
  rw [Fin.val_rev, Fin.val_rev]
  by_cases h : (j : ℕ) + 1 = i
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    congr 2
    have e1 : ((n + 1 - ((j : ℕ) + 1) : ℕ) : ℝ) = n - j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : ((i : ℕ) : ℝ) = j + 1 := by rw [← h]; push_cast; ring
    rw [e1, e2]; ring
  · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma spinMat_rev (n : ℕ) (k : Fin 3) (i j : Fin (n + 1)) :
    spinMat n k i.rev j.rev = rs k * spinMat n k i j := by
  have h1 := spinPlus_rev n i j
  have h2 : (spinPlus n)ᴴ i.rev j.rev = spinPlus n i j := by
    rw [← spinPlus_rev, Fin.rev_rev, Fin.rev_rev]
  fin_cases k
  · change spinMat n 0 i.rev j.rev = 1 * spinMat n 0 i j
    rw [spinMat_zero, Matrix.smul_apply, Matrix.add_apply, h1, h2, Matrix.smul_apply, Matrix.add_apply]
    simp only [smul_eq_mul]; ring
  · change spinMat n 1 i.rev j.rev = -1 * spinMat n 1 i j
    rw [spinMat_one, Matrix.smul_apply, Matrix.sub_apply, h1, h2, Matrix.smul_apply, Matrix.sub_apply]
    simp only [smul_eq_mul]; ring
  · change spinMat n 2 i.rev j.rev = -1 * spinMat n 2 i j
    rw [spinMat_two, diagonal_apply, diagonal_apply]
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, spinWeight, spinWeight, Fin.val_rev,
        Nat.cast_sub (by have := i.2; omega)]
      push_cast; ring
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Fin.rev_injective h'), mul_zero]

/-- The reversal of all weights. -/
def revAll (a : Fin 3 → ℕ) : SpinIndex a ≃ SpinIndex a := Equiv.piCongrRight fun _ => Fin.revPerm

lemma revAll_apply (p : SpinIndex a) (I : Fin 3) : revAll a p I = (p I).rev := rfl

lemma spinOn_rev (I k : Fin 3) :
    (spinOn a I k).submatrix (revAll a) (revAll a) = rs k • spinOn a I k := by
  ext p q
  simp only [submatrix_apply, Matrix.smul_apply, spinOn, revAll_apply, Fin.rev_inj, smul_eq_mul]
  split_ifs
  · exact spinMat_rev _ _ _ _
  · simp

lemma crossZ_rev (I K : Fin 3) :
    (crossZ a I K).submatrix (revAll a) (revAll a) = -crossZ a I K := by
  have e : (crossZ a I K).submatrix (revAll a) (revAll a) =
      (spinOn a I 0).submatrix (revAll a) (revAll a) * (spinOn a K 1).submatrix (revAll a) (revAll a) -
      (spinOn a I 1).submatrix (revAll a) (revAll a) *
        (spinOn a K 0).submatrix (revAll a) (revAll a) := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv]; rfl
  rw [e, spinOn_rev, spinOn_rev, spinOn_rev, spinOn_rev, crossZ]
  simp [rs]
  abel

lemma equiv_mulVec {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix n n ℂ) (ψ : n → ℂ) :
    A.submatrix e e *ᵥ (ψ ∘ e) = (A *ᵥ ψ) ∘ e := by
  rw [submatrix_mulVec_equiv]
  congr 2
  ext x; simp

lemma isUz_weight_neg_imp (h : IsUzEigenvalue a M μ) : IsUzEigenvalue a (-M) μ := by
  rw [← isUz_neg]
  rw [isUzEigenvalue_iff_mulVec] at h ⊢
  obtain ⟨ψ, h1, h2, h3⟩ := h
  refine ⟨ψ ∘ revAll a, ?_, fun h => h2 ((revAll a).surjective.injective_comp_right h), ?_⟩
  · have : totZ a = -(totZ a).submatrix (revAll a) (revAll a) := by
      have : (totZ a).submatrix (revAll a) (revAll a) =
          ∑ I, (spinOn a I 2).submatrix (revAll a) (revAll a) := by
        ext p q; simp only [totZ, submatrix_apply, Matrix.sum_apply]
      rw [this]
      simp only [spinOn_rev, ← smul_sum]
      simp [rs, totZ]
    rw [this, neg_mulVec, equiv_mulVec, h1]
    ext x; simp; ring
  · have : uz a = -(uz a).submatrix (revAll a) (revAll a) := by
      have : (uz a).submatrix (revAll a) (revAll a) = (crossZ a 0 1).submatrix (revAll a) (revAll a) +
          (crossZ a 0 2).submatrix (revAll a) (revAll a) +
          (crossZ a 1 2).submatrix (revAll a) (revAll a) := rfl
      rw [this, crossZ_rev, crossZ_rev, crossZ_rev, uz]; abel
    rw [this, neg_mulVec, equiv_mulVec, h3]
    ext x; simp

lemma isUz_weight_neg : IsUzEigenvalue a (-M) μ ↔ IsUzEigenvalue a M μ :=
  ⟨fun h => by simpa using isUz_weight_neg_imp h, isUz_weight_neg_imp⟩

/-! ### The order of the spins -/

/-- The states of the relabelled spins. -/
def relabel3 (a : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) : SpinIndex (a ∘ σ) ≃ SpinIndex a :=
  Equiv.piCongrLeft (fun I => Fin (a I + 1)) σ

lemma relabel3_apply (σ : Equiv.Perm (Fin 3)) (p : SpinIndex (a ∘ σ)) (I : Fin 3) :
    relabel3 a σ p (σ I) = p I :=
  Equiv.piCongrLeft_apply_apply (fun I => Fin (a I + 1)) σ p I

lemma spinOn_relabel3 (σ : Equiv.Perm (Fin 3)) (I k : Fin 3) :
    spinOn (a ∘ σ) I k = (spinOn a (σ I) k).submatrix (relabel3 a σ) (relabel3 a σ) := by
  ext p q
  simp only [spinOn, submatrix_apply, relabel3_apply]
  have : (∀ L, L ≠ σ I → relabel3 a σ p L = relabel3 a σ q L) ↔ ∀ L, L ≠ I → p L = q L := by
    rw [← σ.forall_congr_right]
    simp only [relabel3_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  simp only [this]
  rfl

lemma crossZ_relabel3 (σ : Equiv.Perm (Fin 3)) (I K : Fin 3) :
    crossZ (a ∘ σ) I K = (crossZ a (σ I) (σ K)).submatrix (relabel3 a σ) (relabel3 a σ) := by
  simp only [crossZ, spinOn_relabel3, submatrix_mul_equiv]
  rfl

lemma totZ_relabel3 (σ : Equiv.Perm (Fin 3)) :
    totZ (a ∘ σ) = (totZ a).submatrix (relabel3 a σ) (relabel3 a σ) := by
  have : totZ a = ∑ I, spinOn a (σ I) 2 := (Equiv.sum_comp σ fun I => spinOn a I 2).symm
  rw [this, totZ]
  ext p q
  simp only [spinOn_relabel3, Matrix.sum_apply, submatrix_apply]

/-- The operator of the relabelled spins on the space of the spins `a`. -/
lemma isUz_relabel (σ : Equiv.Perm (Fin 3)) : IsUzEigenvalue (a ∘ σ) M μ ↔
    ∃ ψ : SpinIndex a → ℂ, totZ a *ᵥ ψ = ((M : ℂ) / 2) • ψ ∧ ψ ≠ 0 ∧
      (crossZ a (σ 0) (σ 1) + crossZ a (σ 0) (σ 2) + crossZ a (σ 1) (σ 2)) *ᵥ ψ = (μ : ℂ) • ψ := by
  rw [isUzEigenvalue_iff_mulVec]
  have hu : uz (a ∘ σ) = (crossZ a (σ 0) (σ 1) + crossZ a (σ 0) (σ 2) +
      crossZ a (σ 1) (σ 2)).submatrix (relabel3 a σ) (relabel3 a σ) := by
    simp only [uz, crossZ_relabel3]; rfl
  have hinj : Function.Injective fun φ : SpinIndex a → ℂ => φ ∘ relabel3 a σ :=
    (relabel3 a σ).surjective.injective_comp_right
  constructor
  · rintro ⟨ψ, h1, h2, h3⟩
    obtain ⟨φ, rfl⟩ : ∃ φ, ψ = φ ∘ relabel3 a σ := ⟨ψ ∘ (relabel3 a σ).symm, by ext x; simp⟩
    refine ⟨φ, hinj ?_, fun h => h2 (by rw [h]; rfl), hinj ?_⟩
    · rw [totZ_relabel3, equiv_mulVec] at h1; exact h1
    · rw [hu, equiv_mulVec] at h3; exact h3
  · rintro ⟨φ, h1, h2, h3⟩
    refine ⟨φ ∘ relabel3 a σ, ?_, fun h => h2 (hinj h), ?_⟩
    · rw [totZ_relabel3, equiv_mulVec, h1]; rfl
    · rw [hu, equiv_mulVec, h3]; rfl

lemma crossZ_symm {I K : Fin 3} (h : I ≠ K) : crossZ a K I = -crossZ a I K := by
  rw [crossZ, crossZ, spinOn_commute a h.symm, spinOn_commute a h.symm]; abel

/-- The sign operator of the pair: `(-1)^(B + C - ℓ)`. -/
lemma exists_sign (b c : ℕ) : ∃ R : Matrix (Fin (b + 1) × Fin (c + 1)) (Fin (b + 1) × Fin (c + 1)) ℂ,
    R * R = 1 ∧ R * pairJ b c 2 = pairJ b c 2 * R ∧
      R * jPlus (pairJ b c) = jPlus (pairJ b c) * R ∧
      R * (jPlus (pairJ b c))ᴴ = (jPlus (pairJ b c))ᴴ * R ∧
      R * ((2 : ℂ) • cross (jB b c) (jC b c) 2) = -(((2 : ℂ) • cross (jB b c) (jC b c) 2) * R) := by
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := exists_pair_frame b c
  let s : ℤ → ℂ := fun x => if ((b : ℤ) + c - x) / 2 % 2 = 0 then 1 else -1
  have hs : ∀ x, s x * s x = 1 := fun x => by simp only [s]; split_ifs <;> norm_num
  obtain ⟨D, hD⟩ : ∃ D : Matrix (pairSite b c) (pairSite b c) ℂ, D = diagonal fun p => s p.1.1 :=
    ⟨_, rfl⟩
  have hDD : D * D = 1 := by
    rw [hD, diagonal_mul_diagonal, ← diagonal_one]; exact congrArg diagonal (funext fun p => hs _)
  have hDH : Dᴴ = D := by
    rw [hD, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun p => ?_)
    simp only [Pi.star_apply, s]; split_ifs <;> simp
  have hB : ∀ {B : Matrix (Fin (b + 1) × Fin (c + 1)) (Fin (b + 1) × Fin (c + 1)) ℂ}
      {N : Matrix (pairSite b c) (pairSite b c) ℂ}, B * F = F * N → B = F * N * Fᴴ := by
    intro B N h
    rw [← h, Matrix.mul_assoc, f2, Matrix.mul_one]
  have hl : ∀ N : Matrix (pairSite b c) (pairSite b c) ℂ,
      (F * D * Fᴴ) * (F * N * Fᴴ) = F * (D * N) * Fᴴ := by
    intro N
    rw [Matrix.mul_assoc (F * D), ← Matrix.mul_assoc Fᴴ, ← Matrix.mul_assoc Fᴴ, f1, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hr : ∀ N : Matrix (pairSite b c) (pairSite b c) ℂ,
      (F * N * Fᴴ) * (F * D * Fᴴ) = F * (N * D) * Fᴴ := by
    intro N
    rw [Matrix.mul_assoc (F * N), ← Matrix.mul_assoc Fᴴ, ← Matrix.mul_assoc Fᴴ, f1, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hRH : (F * D * Fᴴ)ᴴ = F * D * Fᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDH, Matrix.mul_assoc]
  have hP : F * D * Fᴴ * jPlus (pairJ b c) = jPlus (pairJ b c) * (F * D * Fᴴ) := by
    rw [hB f4, hl, hr]
    congr 2
    ext p q
    rw [hD, diagonal_mul, mul_diagonal, plusMat]
    split_ifs with h
    · rw [h.1, mul_comm]
    · ring
  refine ⟨F * D * Fᴴ, ?_, ?_, hP, ?_, ?_⟩
  · rw [hl, hDD, Matrix.mul_one, f2]
  · rw [hB f3, hl, hr]
    congr 2
    rw [hD, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun p => mul_comm _ _)
  · generalize F * D * Fᴴ = R at hRH hP ⊢
    have := congrArg conjTranspose hP
    rw [conjTranspose_mul, conjTranspose_mul, hRH] at this
    exact this.symm
  · rw [hB f5, hl, hr, ← Matrix.neg_mul, ← Matrix.mul_neg]
    congr 2
    ext p q
    rw [Matrix.neg_apply, hD, diagonal_mul, mul_diagonal, of_apply]
    by_cases h : p.1.1 = q.1.1 + 2 ∨ q.1.1 = p.1.1 + 2
    · have hp := mem_pairSite.1 p.2
      have hq := mem_pairSite.1 q.2
      have : s p.1.1 = -s q.1.1 := by
        simp only [s]
        rcases Int.emod_two_eq_zero_or_one (((b : ℤ) + c - q.1.1) / 2) with h1 | h1
        · rw [ite_eq_left h1, ite_eq_right (by omega)]
        · rw [ite_eq_right (c := _ = _) (by omega : ¬((b : ℤ) + c - q.1.1) / 2 % 2 = 0),
            ite_eq_left (by omega), neg_neg]
      rw [this]; ring
    · have : linkKernel (rayX b c) (fun _ => 0) p.1 q.1 = 0 := by
        unfold linkKernel
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        split_ifs <;> rfl
      rw [this]; simp

/-- Exchanging the first two spins. -/
lemma isUz_swap01 : IsUzEigenvalue (a ∘ Equiv.swap (0 : Fin 3) 1) M μ ↔ IsUzEigenvalue a M μ := by
  obtain ⟨R, r1, r2, r3, r4, r5⟩ := exists_sign (a 0) (a 1)
  rw [isUz_relabel, isUzEigenvalue_iff_mulVec]
  have hu' : crossZ a (Equiv.swap (0 : Fin 3) 1 0) (Equiv.swap (0 : Fin 3) 1 1) +
      crossZ a (Equiv.swap (0 : Fin 3) 1 0) (Equiv.swap (0 : Fin 3) 1 2) +
      crossZ a (Equiv.swap (0 : Fin 3) 1 1) (Equiv.swap (0 : Fin 3) 1 2) =
      crossZ a 1 0 + crossZ a 1 2 + crossZ a 0 2 := by
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  rw [hu', crossZ_symm (a := a) (I := 0) (K := 1) (by decide)]
  obtain ⟨U', hU'⟩ : ∃ U', U' = -crossZ a 0 1 + crossZ a 1 2 + crossZ a 0 2 := ⟨_, rfl⟩
  rw [← hU']
  let Q : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
    (R ⊗ₖ (1 : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ)).submatrix (threeEquiv a) (threeEquiv a)
  have hQQ : Q * Q = 1 := by
    simp only [Q]
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, r1, Matrix.one_mul, one_kronecker_one,
      submatrix_one_equiv]
  have hQZ : Q * totZ a = totZ a * Q := by
    simp only [Q]
    rw [totZ_eq, submatrix_mul_equiv, submatrix_mul_equiv, Matrix.mul_add, Matrix.add_mul]
    simp only [← mul_kronecker_mul, r2, Matrix.one_mul, Matrix.mul_one]
  have h01 : (2 : ℂ) • crossZ a 0 1 = (((2 : ℂ) • cross (jB (a 0) (a 1)) (jC (a 0) (a 1)) 2) ⊗ₖ
      (1 : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ)).submatrix (threeEquiv a) (threeEquiv a) := by
    simp only [crossZ, spinOn_zero_eq, spinOn_one_eq, submatrix_mul_equiv, ← mul_kronecker_mul,
      Matrix.one_mul]
    rw [cross_two]
    ext p q
    simp only [submatrix_apply, Matrix.smul_apply, Matrix.sub_apply, kroneckerMap_apply, smul_eq_mul]
    ring
  have hU2 : (2 : ℂ) • U' = (2 : ℂ) • uz a - (2 : ℂ) • ((2 : ℂ) • crossZ a 0 1) := by
    rw [hU', uz]; module
  have hQU : Q * uz a = U' * Q := by
    have : (2 : ℂ) • (Q * uz a) = (2 : ℂ) • (U' * Q) := by
      rw [← Matrix.mul_smul, ← Matrix.smul_mul, hU2, Matrix.sub_mul, h01, uz_eq, Matrix.smul_mul]
      simp only [Q]
      rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [← mul_kronecker_mul, r3, r4, r5, Matrix.one_mul, Matrix.mul_one]
      ext p q
      simp only [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        kroneckerMap_apply, Matrix.neg_apply, smul_eq_mul]
      ring
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) this
  have hUQ : Q * U' = uz a * Q := by
    calc Q * U' = Q * (U' * Q) * Q := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hQQ, Matrix.mul_one]
      _ = uz a * Q := by rw [← hQU, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  have hne : ∀ ψ, ψ ≠ 0 → Q *ᵥ ψ ≠ 0 := fun ψ h0 h => h0 (by
    rw [← one_mulVec ψ, ← hQQ, ← mulVec_mulVec, h, mulVec_zero])
  constructor
  · rintro ⟨ψ, h1, h2, h3⟩
    refine ⟨Q *ᵥ ψ, ?_, hne ψ h2, ?_⟩
    · rw [mulVec_mulVec, ← hQZ, ← mulVec_mulVec, h1, mulVec_smul]
    · rw [mulVec_mulVec, ← hUQ, ← mulVec_mulVec, h3, mulVec_smul]
  · rintro ⟨ψ, h1, h2, h3⟩
    refine ⟨Q *ᵥ ψ, ?_, hne ψ h2, ?_⟩
    · rw [mulVec_mulVec, ← hQZ, ← mulVec_mulVec, h1, mulVec_smul]
    · rw [mulVec_mulVec, ← hQU, ← mulVec_mulVec, h3, mulVec_smul]

/-- Reversing the order of the spins. -/
lemma isUz_swap02 : IsUzEigenvalue (a ∘ Equiv.swap (0 : Fin 3) 2) M μ ↔ IsUzEigenvalue a M μ := by
  rw [isUz_relabel, ← isUz_neg (μ := μ), isUzEigenvalue_iff_mulVec]
  have hu' : crossZ a (Equiv.swap (0 : Fin 3) 2 0) (Equiv.swap (0 : Fin 3) 2 1) +
      crossZ a (Equiv.swap (0 : Fin 3) 2 0) (Equiv.swap (0 : Fin 3) 2 2) +
      crossZ a (Equiv.swap (0 : Fin 3) 2 1) (Equiv.swap (0 : Fin 3) 2 2) = -uz a := by
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      crossZ_symm (a := a) (I := 1) (K := 2) (by decide),
      crossZ_symm (a := a) (I := 0) (K := 2) (by decide),
      crossZ_symm (a := a) (I := 0) (K := 1) (by decide), uz]
    abel
  rw [hu']
  refine exists_congr fun ψ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul]
  push_cast
  rfl

lemma isUz_perm (σ : Equiv.Perm (Fin 3)) : ∀ a : Fin 3 → ℕ,
    IsUzEigenvalue (a ∘ σ) M μ ↔ IsUzEigenvalue a M μ := by
  have hmul : ∀ σ τ : Equiv.Perm (Fin 3), (∀ a : Fin 3 → ℕ,
      IsUzEigenvalue (a ∘ σ) M μ ↔ IsUzEigenvalue a M μ) → (∀ a : Fin 3 → ℕ,
      IsUzEigenvalue (a ∘ τ) M μ ↔ IsUzEigenvalue a M μ) → ∀ a : Fin 3 → ℕ,
      IsUzEigenvalue (a ∘ (σ * τ : Equiv.Perm (Fin 3))) M μ ↔ IsUzEigenvalue a M μ :=
    fun σ τ h1 h2 a => (h2 (a ∘ σ)).trans (h1 a)
  have h : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 0 1 * Equiv.swap 0 2 ∨
      σ = Equiv.swap 0 2 * Equiv.swap 0 1 ∨
      σ = Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 0 1) := by
    revert σ; decide
  have s1 : ∀ a : Fin 3 → ℕ, IsUzEigenvalue (a ∘ Equiv.swap (0 : Fin 3) 1) M μ ↔
    IsUzEigenvalue a M μ := fun a => isUz_swap01
  have s2 : ∀ a : Fin 3 → ℕ, IsUzEigenvalue (a ∘ Equiv.swap (0 : Fin 3) 2) M μ ↔
    IsUzEigenvalue a M μ := fun a => isUz_swap02
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · intro a; rfl
  · exact s1
  · exact s2
  · exact hmul _ _ s1 s2
  · exact hmul _ _ s2 s1
  · exact hmul _ _ s1 (hmul _ _ s2 s1)

end ThreeSpin
