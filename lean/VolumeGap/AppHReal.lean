/-
Appendix H: the real recoupling basis `𝔅₂`, in which `X = i X_r` and `Y = i Y_r` with real antisymmetric matrices.
-/
import VolumeGap.AppHDefs

namespace VolumeGap.AppH

open Matrix Finset

/-- A basis `𝔅₂` of real vectors. -/
def IsRealSixBasis (n : ℕ) (e : SixSite → SpinIndex (sixSp n) → ℂ) : Prop :=
  IsSixBasis n e ∧ ∀ p k, star (e p k) = e p k

/-- The sign of a component of the angular momentum under complex conjugation. -/
def sg (k : Fin 3) : ℂ := if k = 1 then -1 else 1

lemma sg_sq (k : Fin 3) : sg k * sg k = 1 := by unfold sg; split_ifs <;> norm_num

lemma star_spinPlus (a : ℕ) (i j : Fin (a + 1)) : star (spinPlus a i j) = spinPlus a i j := by
  unfold spinPlus
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

lemma star_spinMat (a : ℕ) (k : Fin 3) (i j : Fin (a + 1)) : star (spinMat a k i j) = sg k * spinMat a k i j := by
  fin_cases k
  · simp only [spinMat, sg, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, smul_eq_mul, star_mul', star_add,
      star_spinPlus]
    simp
  · simp only [spinMat, sg, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul, star_mul', star_sub,
      star_spinPlus]
    simp
  · simp only [spinMat, sg, diagonal_apply]
    split_ifs <;> simp_all

/-- Entrywise complex conjugation. -/
noncomputable def cj {ι : Type*} (M : Matrix ι ι ℂ) : Matrix ι ι ℂ := M.map (starRingEnd ℂ)

section Conj

variable {ι : Type*} [Fintype ι]

lemma cj_mul (M N : Matrix ι ι ℂ) : cj (M * N) = cj M * cj N := Matrix.map_mul
omit [Fintype ι] in
lemma cj_add (M N : Matrix ι ι ℂ) : cj (M + N) = cj M + cj N := by ext; simp [cj]
omit [Fintype ι] in
lemma cj_sub (M N : Matrix ι ι ℂ) : cj (M - N) = cj M - cj N := by ext; simp [cj]

lemma star_mulVec' (M : Matrix ι ι ℂ) (v : ι → ℂ) : star (M *ᵥ v) = cj M *ᵥ star v := by
  ext i
  simp [mulVec, dotProduct, cj]

/-- The Casimir operator of an angular momentum with the conjugation signs is real. -/
lemma cj_casimir {J : Fin 3 → Matrix ι ι ℂ} (h : ∀ k, cj (J k) = sg k • J k) : cj (casimir J) = casimir J := by
  have : cj (casimir J) = ∑ k, cj (J k * J k) := by ext i j; simp only [cj, casimir, map_apply, Matrix.sum_apply, map_sum]
  rw [this, casimir]
  exact sum_congr rfl fun k _ => by rw [cj_mul, h, smul_mul_smul_comm, sg_sq, one_smul]

lemma casimir_herm {J : Fin 3 → Matrix ι ι ℂ} (h : ∀ k, (J k)ᴴ = J k) : (casimir J)ᴴ = casimir J := by
  rw [casimir, conjTranspose_sum]
  exact sum_congr rfl fun k _ => by rw [conjTranspose_mul, h]

end Conj

variable {n : ℕ}

lemma cj_spinOn {m : ℕ} (a : Fin m → ℕ) (I : Fin m) (k : Fin 3) : cj (spinOn a I k) = sg k • spinOn a I k := by
  ext p q
  simp only [cj, map_apply, spinOn, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · exact star_spinMat _ _ _ _
  · simp

/-- The triple products are imaginary in the weight basis. -/
lemma cj_triple {m : ℕ} (a : Fin m → ℕ) (I K L : Fin m) : cj (tripleProduct a I K L) = -tripleProduct a I K L := by
  have h1 : cj (tripleProduct a I K L) = ∑ k : Fin 3, cj (spinOn a I k * (spinOn a K (k + 1) * spinOn a L (k + 2) -
      spinOn a K (k + 2) * spinOn a L (k + 1))) := by
    ext i j; simp only [tripleProduct, cj, map_apply, Matrix.sum_apply, map_sum]
  have h2 : ∀ k : Fin 3, sg k * (sg (k + 1) * sg (k + 2)) = -1 := by
    intro k; fin_cases k <;> simp [sg]
  rw [h1, tripleProduct, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [cj_mul, cj_sub, cj_mul, cj_mul]
  simp only [cj_spinOn, smul_mul_smul_comm]
  rw [mul_comm (sg (k + 2)), ← smul_sub, smul_mul_smul_comm, h2, neg_one_smul]

lemma cj_two {J J' : Fin 3 → Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ} (h : ∀ k, cj (J k) = sg k • J k)
    (h' : ∀ k, cj (J' k) = sg k • J' k) (k : Fin 3) : cj ((J + J') k) = sg k • (J + J') k := by
  rw [Pi.add_apply, cj_add, h, h', smul_add]

lemma star_cas (a : ℕ) : star (cas a) = cas a := by simp [cas]

/-- The conjugate of an eigenvector of a real Casimir operator. -/
lemma cas_star {J : Fin 3 → Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ} (h : ∀ k, cj (J k) = sg k • J k)
    {v : SpinIndex (sixSp n) → ℂ} {a : ℕ} (hv : casimir J *ᵥ v = cas a • v) :
    casimir J *ᵥ star v = cas a • star v := by
  have := congrArg star hv
  rw [star_mulVec', cj_casimir h, star_smul, star_cas] at this
  exact this

/-- Eigenvectors of a Casimir operator that are not orthogonal have the same spin. -/
lemma cas_orth {J : Fin 3 → Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ} (h : ∀ k, (J k)ᴴ = J k)
    {v w : SpinIndex (sixSp n) → ℂ} {a b : ℕ} (hv : casimir J *ᵥ v = cas a • v) (hw : casimir J *ᵥ w = cas b • w)
    (hne : star v ⬝ᵥ w ≠ 0) : a = b := by
  have h1 : star v ⬝ᵥ (casimir J *ᵥ w) = star (casimir J *ᵥ v) ⬝ᵥ w := by
    rw [star_mulVec, casimir_herm h, ← dotProduct_mulVec]
  rw [hv, hw, dotProduct_smul, star_smul, star_cas, smul_dotProduct] at h1
  exact (cas_inj (mul_right_cancel₀ hne h1)).symm

/-- The conjugate of a basis vector is a multiple of it. -/
lemma star_basis {e : SixSite → SpinIndex (sixSp n) → ℂ} (h : IsSixBasis n e) (hn : 1 ≤ n) (p : SixSite) :
    star (e p) = (star (e p) ⬝ᵥ star (e p)) • e p := by
  have c := cj_spinOn (sixSp n)
  have her : ∀ I k, (spinOn (sixSp n) I k)ᴴ = spinOn (sixSp n) I k := fun I k => (spinOn_isHermitian _ I k).eq
  have her2 : ∀ {J J' : Fin 3 → Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ}, (∀ k, (J k)ᴴ = J k) →
      (∀ k, (J' k)ᴴ = J' k) → ∀ k, ((J + J') k)ᴴ = (J + J') k := fun h h' k => by
    rw [Pi.add_apply, conjTranspose_add, h, h']
  have inv : ∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ star (e p) = 0 := by
    intro k
    have h1 := congrArg star (h.inv p k)
    have h2 : cj (∑ I, spinOn (sixSp n) I k) = sg k • ∑ I, spinOn (sixSp n) I k := by
      have : cj (∑ I, spinOn (sixSp n) I k) = ∑ I, cj (spinOn (sixSp n) I k) := by
        ext i j; simp only [cj, map_apply, Matrix.sum_apply, map_sum]
      rw [this, smul_sum]; exact sum_congr rfl fun I _ => c I k
    rw [star_mulVec', h2, star_zero, smul_mulVec] at h1
    exact (smul_eq_zero.1 h1).resolve_left fun h0 => by have := sg_sq k; rw [h0] at this; simp at this
  by_cases hv : SixValid n p
  · refine (h.complete _ inv).trans (sum_eq_single p (fun q _ hq => ?_) fun h' => absurd (IsSixBasis.mem_box hv) h')
    by_contra hne
    have hne : star (e q) ⬝ᵥ star (e p) ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
    have a1 := cas_orth (her2 (her 0) (her 2)) (h.cas13 q) (cas_star (cj_two (c 0) (c 2)) (h.cas13 p)) hne
    have a2 := cas_orth (her2 (her 3) (her 4)) (h.cas45 q) (cas_star (cj_two (c 3) (c 4)) (h.cas45 p)) hne
    have a3 := cas_orth (her2 (her2 (her 1) (her 3)) (her 4)) (h.cas245 q)
      (cas_star (cj_two (cj_two (c 1) (c 3)) (c 4)) (h.cas245 p)) hne
    apply hq
    obtain ⟨ρ, i, σ⟩ := p
    obtain ⟨ρ', i', σ'⟩ := q
    have hi : i' = i := by simp only at a2; omega
    subst hi
    cases ρ <;> cases ρ' <;> cases σ <;> cases σ' <;> simp [sixC, sixH] at a1 a3 ⊢ <;> omega
  · rw [h.invalid p hv]; simp

/-- **A real recoupling basis exists.** -/
theorem exists_real_basis (hn : 1 ≤ n) : ∃ e, IsRealSixBasis n e := by
  obtain ⟨e, b1, b2, b3, b4, b5, b6, b7⟩ := exists_six_sites hn
  have h : IsSixBasis n e := ⟨b1, b2, b3, b4, b5, b6, b7⟩
  -- a square root of the phase
  have hw : ∀ p, ∃ w : ℂ, star w * w = 1 ∧ star (w • e p) = w • e p := by
    intro p
    by_cases hv : SixValid n p
    · set z := star (e p) ⬝ᵥ star (e p) with hz
      have h1 := star_basis h hn p
      rw [← hz] at h1
      have hz1 : star z * z = 1 := by
        have h2 := h.orth p p
        simp only [hv, and_self, ite_true] at h2
        have h3 : star (star (e p)) = star z • star (e p) := by conv_lhs => rw [h1, star_smul]
        rw [star_star] at h3
        have h4 : star (e p) ⬝ᵥ e p = star z * z := by
          refine (congrArg (star (e p) ⬝ᵥ ·) h3).trans ?_
          rw [dotProduct_smul, smul_eq_mul]
        rw [← h4, h2]
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
      have hw1 : star w * w = 1 := by
        have h2 : (star w * w) ^ 2 = 1 := by rw [mul_pow, ← star_pow, hw, hz1]
        have h3 : star w * w = ((Complex.normSq w : ℝ) : ℂ) := by
          rw [mul_comm]; exact Complex.mul_conj w
        rw [h3] at h2 ⊢
        have h4 : Complex.normSq w ^ 2 = 1 := by exact_mod_cast h2
        have h5 : Complex.normSq w = 1 := by nlinarith [Complex.normSq_nonneg w]
        rw [h5]; simp
      refine ⟨w, hw1, ?_⟩
      rw [star_smul, h1, smul_smul, ← hw, pow_two, ← mul_assoc, hw1, one_mul]
    · exact ⟨1, by simp, by rw [h.invalid p hv]; simp⟩
  choose w w1 w2 using hw
  refine ⟨fun p => w p • e p, ⟨fun p hp => ?_, fun p k => ?_, fun p q => ?_, fun φ hφ => ?_, fun p => ?_, fun p => ?_,
    fun p => ?_⟩, fun p k => congrFun (w2 p) k⟩
  · rw [h.invalid p hp, smul_zero]
  · rw [mulVec_smul, h.inv, smul_zero]
  · rw [star_smul, smul_dotProduct, dotProduct_smul, h.orth]
    split_ifs with hpq
    · obtain ⟨rfl, -⟩ := hpq
      rw [smul_eq_mul, smul_eq_mul, mul_one, w1]
    · simp
  · refine (h.complete φ hφ).trans (sum_congr rfl fun p _ => ?_)
    rw [star_smul, smul_dotProduct, smul_smul, smul_eq_mul, mul_right_comm, w1, one_mul]
  · rw [mulVec_smul, h.cas13, smul_comm]
  · rw [mulVec_smul, h.cas45, smul_comm]
  · rw [mulVec_smul, h.cas245, smul_comm]

/-- The entries of an imaginary operator between real vectors are imaginary. -/
lemma br_imag {e : SixSite → SpinIndex (sixSp n) → ℂ} (h : IsRealSixBasis n e)
    {M : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ} (hM : cj M = -M) (p q : SixSite) :
    sixBr e M p q = Complex.I * ((sixBr e M p q).im : ℂ) := by
  have hr : ∀ p, star (e p) = e p := fun p => funext fun k => h.2 p k
  have h1 : star (sixBr e M p q) = -sixBr e M p q := by
    rw [sixBr, hr]
    have : star (e p ⬝ᵥ (M *ᵥ e q)) = star (e p) ⬝ᵥ star (M *ᵥ e q) := by simp [dotProduct]
    rw [this, star_mulVec', hr, hr, hM, neg_mulVec, dotProduct_neg]
  have h2 : (sixBr e M p q).re = 0 := by
    have := congrArg Complex.re h1
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
    linarith
  apply Complex.ext <;> simp [h2]

end VolumeGap.AppH
