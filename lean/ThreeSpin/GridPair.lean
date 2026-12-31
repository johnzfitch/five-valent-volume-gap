/-
Lemma 2.1 of "The Three-Spin Limit of the Five-Valent Volume Operator": the frame of the pair `(B, C)`
in which `K = J_B + J_C` has its standard form and `2 (J_B × J_C)³` is the real nonnegative matrix of
the horizontal links (`exists_pair_frame`).
-/
import ThreeSpin.GridLinks

namespace ThreeSpin

open Matrix Finset VolumeGap VolumeGap.Racah
open scoped Kronecker

/-- The angular momentum of the first spin of the pair. -/
noncomputable def jB (b c : ℕ) (k : Fin 3) : Matrix (Fin (b + 1) × Fin (c + 1))
    (Fin (b + 1) × Fin (c + 1)) ℂ := spinMat b k ⊗ₖ 1
/-- The angular momentum of the second spin of the pair. -/
noncomputable def jC (b c : ℕ) (k : Fin 3) : Matrix (Fin (b + 1) × Fin (c + 1))
    (Fin (b + 1) × Fin (c + 1)) ℂ := 1 ⊗ₖ spinMat c k

lemma pairJ_eq (b c : ℕ) : pairJ b c = jB b c + jC b c := rfl

lemma jB_isAng (b c : ℕ) : IsAng (jB b c) := fun k => by
  simp only [jB, ← mul_kronecker_mul, Matrix.one_mul]
  rw [← smul_kronecker, ← spinMat_comm, sub_eq_add_neg, sub_eq_add_neg, add_kronecker,
    ← neg_one_smul ℂ (_ * _ : Matrix (Fin (b + 1)) _ ℂ), smul_kronecker, neg_one_smul]

lemma jC_isAng (b c : ℕ) : IsAng (jC b c) := fun k => by
  simp only [jC, ← mul_kronecker_mul, Matrix.one_mul]
  rw [← kronecker_smul, ← spinMat_comm, sub_eq_add_neg, sub_eq_add_neg, kronecker_add,
    ← neg_one_smul ℂ (_ * _ : Matrix (Fin (c + 1)) _ ℂ), kronecker_smul, neg_one_smul]

lemma jB_jC (b c : ℕ) : Comm (jB b c) (jC b c) := fun k l => by
  simp only [jB, jC, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

lemma jB_herm (b c : ℕ) (k : Fin 3) : (jB b c k)ᴴ = jB b c k := by
  rw [jB, conjTranspose_kronecker, (spinMat_isHermitian b k).eq, conjTranspose_one]
lemma jC_herm (b c : ℕ) (k : Fin 3) : (jC b c k)ᴴ = jC b c k := by
  rw [jC, conjTranspose_kronecker, (spinMat_isHermitian c k).eq, conjTranspose_one]

lemma jB_dot (b c : ℕ) : dot (jB b c) (jB b c) = cas b • 1 := by
  have h := spinMat_casimir b
  rw [Fin.sum_univ_three] at h
  simp only [dot_eq, jB, ← mul_kronecker_mul, Matrix.one_mul, ← add_kronecker]
  rw [h, smul_kronecker, one_kronecker_one]; rfl

lemma jC_dot (b c : ℕ) : dot (jC b c) (jC b c) = cas c • 1 := by
  have h := spinMat_casimir c
  rw [Fin.sum_univ_three] at h
  simp only [dot_eq, jC, ← mul_kronecker_mul, Matrix.one_mul, ← kronecker_add]
  rw [h, kronecker_smul, one_kronecker_one]; rfl

/-- The matrix of `(J_B × J_C)³` in the frame of the pair has the relations `PairRel`. -/
lemma exists_frame_rel (b c : ℕ) :
    ∃ (F : Matrix (Fin (b + 1) × Fin (c + 1)) (pairSite b c) ℂ)
      (X : Matrix (pairSite b c) (pairSite b c) ℂ), Fᴴ * F = 1 ∧ F * Fᴴ = 1 ∧
      pairJ b c 2 * F = F * diagonal (fun p : pairSite b c => (p.1.2 : ℂ) / 2) ∧
      jPlus (pairJ b c) * F = F * plusMat b c ∧ cross (jB b c) (jC b c) 2 * F = F * X ∧
      PairRel b c X := by
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := exists_frame b c
  let ρ : Matrix (Fin (b + 1) × Fin (c + 1)) (Fin (b + 1) × Fin (c + 1)) ℂ →
    Matrix (pairSite b c) (pairSite b c) ℂ := fun B => Fᴴ * B * F
  have ρmul : ∀ B C, ρ (B * C) = ρ B * ρ C := by
    intro B C
    simp only [ρ]
    rw [Matrix.mul_assoc _ F, ← Matrix.mul_assoc F, ← Matrix.mul_assoc F, f2, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have ρadd : ∀ B C, ρ (B + C) = ρ B + ρ C := fun B C => by
    simp only [ρ, Matrix.mul_add, Matrix.add_mul]
  have ρsub : ∀ B C, ρ (B - C) = ρ B - ρ C := fun B C => by
    simp only [ρ, Matrix.mul_sub, Matrix.sub_mul]
  have ρsmul : ∀ (c : ℂ) B, ρ (c • B) = c • ρ B := fun c B => by
    simp only [ρ, Matrix.mul_smul, Matrix.smul_mul]
  have ρone : ρ 1 = 1 := by simp only [ρ, Matrix.mul_one, f1]
  have ρH : ∀ B, ρ Bᴴ = (ρ B)ᴴ := fun B => by
    simp only [ρ, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have back : ∀ B, B * F = F * ρ B := fun B => by
    simp only [ρ]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, f2, Matrix.one_mul]
  have aB := jB_isAng b c
  have aC := jC_isAng b c
  have cc := jB_jC b c
  have hrep : IsRep (pairJ b c) := (spinMat_isRep b).tens (spinMat_isRep c)
  obtain ⟨K, hK⟩ : ∃ K, K = pairJ b c := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = cross (jB b c) (jC b c) := ⟨_, rfl⟩
  have hv := isVec_cross aB aC cc
  have h0 := dot_cross_add aB aC cc
  have hl := cross_length' aB aC cc (jB_dot b c) (jC_dot b c) (hK.trans (pairJ_eq b c)) hV rfl rfl
  have hCt : dot K K = (cas b + cas c) • 1 + (2 : ℂ) • dot (jB b c) (jC b c) := by
    rw [hK, pairJ_eq, dot_add_self cc, jB_dot, jC_dot]; module
  rw [← pairJ_eq, ← hK, ← hV] at hv h0
  have hKang : IsAng K := hK ▸ hrep.ang
  have hdbl := vec_double hKang hv h0
  have hlad := vec_ladder hKang hv h0
  rw [← hK] at f3 f4 f5
  have hP : jPlus K = K 0 + Complex.I • K 1 := rfl
  have hM : jMinus K = K 0 - Complex.I • K 1 := rfl
  have hPM : (jPlus K)ᴴ = jMinus K := by rw [hK]; exact hrep.plus_conj
  rw [← hP, ← hM] at hlad hl
  have g3 : ρ (K 2) = diagonal (fun p => (p.1.2 : ℂ) / 2) := f3
  have g4 : ρ (jPlus K) = plusMat b c := f4
  have g5 : ρ (dot K K) = diagonal (fun p => casZ p.1.1) := f5
  have g6 : ρ (jMinus K) = (plusMat b c)ᴴ := by rw [← hPM, ρH, g4]
  have hVH : (V 2)ᴴ = V 2 := by
    rw [hV, cross_two, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, jB_herm, jB_herm,
      jC_herm, jC_herm, cc, cc]
  have g7 : ρ (dot (jB b c) (jC b c)) =
      diagonal (fun p => (casZ p.1.1 - cas b - cas c) / 2) := by
    have h := congrArg ρ hCt
    rw [g5, ρadd, ρsmul, ρsmul, ρone] at h
    have : ρ (dot (jB b c) (jC b c)) = (1 / 2 : ℂ) • ((diagonal fun p : pairSite b c => casZ p.1.1) -
        (cas b + cas c) • 1) := by rw [h]; module
    rw [this]
    ext p q
    simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_apply, one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hrel : PairRel b c (ρ (V 2)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (ρ (V 2))ᴴ = _
      rw [← ρH, hVH]
    · rw [← g3, ← ρmul, ← ρmul, (hv 2).1]
    · have := congrArg ρ hdbl
      simpa only [ρsub, ρadd, ρsmul, ρmul, g5] using this
    · have := congrArg ρ hlad
      simpa only [ρsub, ρadd, ρsmul, ρmul, g3, g4, g6] using this
    · -- the singlet
      intro p q hp hq
      have hp' := mem_pairSite.1 p.2
      have hq' := mem_pairSite.1 q.2
      have h1 : V 2 = (-Complex.I) • (K 0 * V 1 - V 1 * K 0) := by
        have := (hv 0).2.1
        rw [zero_add, zero_add] at this
        rw [this, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      have h2 : ρ (K 0) = (1 / 2 : ℂ) • (plusMat b c + (plusMat b c)ᴴ) := by
        rw [(eq_of_plus_minus K).1, ρsmul, ρadd, g4, g6]
      have h3 : ∀ r, ρ (K 0) p r = 0 := fun r => by
        have hr' := mem_pairSite.1 r.2
        rw [h2, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, plusMat, plusMat,
          ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      have h4 : ∀ r, ρ (K 0) r q = 0 := fun r => by
        have hr' := mem_pairSite.1 r.2
        rw [h2, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, plusMat, plusMat,
          ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      rw [h1, ρsmul, ρsub, ρmul, ρmul, Matrix.smul_apply, Matrix.sub_apply, mul_apply, mul_apply]
      simp only [h3, h4, zero_mul, mul_zero, sum_const_zero, sub_zero, smul_zero]
    · have := congrArg ρ hl
      simp only [ρsub, ρadd, ρsmul, ρmul, ρone, g3, g4, g6, g7] at this
      have hH : (ρ (V 2))ᴴ = ρ (V 2) := by rw [← ρH, hVH]
      generalize ρ (V 2) = R at this hH ⊢
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH, this]
      ext p q
      simp only [diagonal_mul_diagonal, Matrix.sub_apply, Matrix.smul_apply, one_apply, diagonal_apply,
        smul_eq_mul]
      split_ifs <;> ring
  refine ⟨F, ρ (V 2), f1, f2, ?_, ?_, ?_, hrel⟩
  · rw [← hK, back, g3]
  · rw [← hK, back, g4]
  · rw [← hV, back]

/-- **The frame of the pair.** -/
theorem exists_pair_frame (b c : ℕ) :
    ∃ F : Matrix (Fin (b + 1) × Fin (c + 1)) (pairSite b c) ℂ, Fᴴ * F = 1 ∧ F * Fᴴ = 1 ∧
      pairJ b c 2 * F = F * diagonal (fun p : pairSite b c => (p.1.2 : ℂ) / 2) ∧
      jPlus (pairJ b c) * F = F * plusMat b c ∧
      ((2 : ℂ) • cross (jB b c) (jC b c) 2) * F = F * of (fun p q : pairSite b c =>
        ((linkKernel (rayX b c) (fun _ => 0) p.1 q.1 : ℝ) : ℂ)) := by
  obtain ⟨F, X, f1, f2, f3, f4, f5, hrel⟩ := exists_frame_rel b c
  obtain ⟨θ, hθ, hθ'⟩ := exists_pair_phases hrel
  obtain ⟨D, hDe⟩ : ∃ D : Matrix (pairSite b c) (pairSite b c) ℂ,
    D = diagonal fun p => θ p.1.1 := ⟨_, rfl⟩
  have hD : Dᴴ * D = 1 := by
    rw [hDe, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun p => hθ _)
  have hD' : D * Dᴴ = 1 := mul_eq_one_comm.1 hD
  have c1 : diagonal (fun p : pairSite b c => (p.1.2 : ℂ) / 2) * D =
      D * diagonal (fun p : pairSite b c => (p.1.2 : ℂ) / 2) := by
    rw [hDe, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun p => mul_comm _ _)
  have c2 : plusMat b c * D = D * plusMat b c := by
    ext p q
    rw [hDe, diagonal_mul, mul_diagonal, plusMat]
    split_ifs with h
    · rw [h.1, mul_comm]
    · ring
  have c3 : of (fun p q : pairSite b c => ((linkKernel (rayX b c) (fun _ => 0) p.1 q.1 : ℝ) : ℂ)) =
      Dᴴ * ((2 : ℂ) • X) * D := by
    ext p q
    rw [of_apply, ← hθ' p q, hDe, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
      Matrix.smul_apply, smul_eq_mul]
    rfl
  obtain ⟨F', hF'⟩ : ∃ F' : Matrix (Fin (b + 1) × Fin (c + 1)) (pairSite b c) ℂ, F' = F * D :=
    ⟨_, rfl⟩
  have hF'H : F'ᴴ = Dᴴ * Fᴴ := by rw [hF', conjTranspose_mul]
  refine ⟨F', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF'H, hF', Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, f1, Matrix.one_mul, hD]
  · rw [hF'H, hF', Matrix.mul_assoc, ← Matrix.mul_assoc D, hD', Matrix.one_mul, f2]
  · rw [hF', ← Matrix.mul_assoc, f3, Matrix.mul_assoc, c1, Matrix.mul_assoc]
  · rw [hF', ← Matrix.mul_assoc, f4, Matrix.mul_assoc, c2, Matrix.mul_assoc]
  · rw [c3, hF', ← Matrix.mul_assoc, Matrix.smul_mul, f5, Matrix.mul_assoc F D,
      ← Matrix.mul_assoc D, ← Matrix.mul_assoc D, hD', Matrix.one_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

end ThreeSpin
