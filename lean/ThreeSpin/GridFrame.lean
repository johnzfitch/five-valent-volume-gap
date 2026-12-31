/-
Lemma 2.1 of "The Three-Spin Limit of the Five-Valent Volume Operator", the pair `(B, C)`: a unitary
matrix whose columns `|ℓ, k⟩` are numbered by the labels `(2ℓ, 2k)`, in which `K = J_B + J_C` has its
standard form (`exists_frame`).
-/
import ThreeSpin.GridAlg
import VolumeGap.SpinDecomp
import ThreeSpin.Defs

namespace ThreeSpin

open Matrix Finset VolumeGap
open scoped Kronecker

/-- The labels `(2ℓ, 2k)` of the states of the pair. -/
def pairSite (b c : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (0 : ℤ) (b + c)) ×ˢ Icc (-((b : ℤ) + c)) (b + c)).filter fun p =>
    (b : ℤ) - c ≤ p.1 ∧ (c : ℤ) - b ≤ p.1 ∧ (p.1 - b - c) % 2 = 0 ∧ (p.1 - p.2) % 2 = 0 ∧
      p.2 ≤ p.1 ∧ -p.2 ≤ p.1

lemma mem_pairSite {b c : ℕ} {p : ℤ × ℤ} : p ∈ pairSite b c ↔
    (0 ≤ p.1 ∧ p.1 ≤ b + c) ∧ (b : ℤ) - c ≤ p.1 ∧ (c : ℤ) - b ≤ p.1 ∧ (p.1 - b - c) % 2 = 0 ∧
      (p.1 - p.2) % 2 = 0 ∧ p.2 ≤ p.1 ∧ -p.2 ≤ p.1 := by
  simp only [pairSite, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩

/-- The angular momentum of the pair. -/
noncomputable abbrev pairJ (b c : ℕ) : Fin 3 → Matrix (Fin (b + 1) × Fin (c + 1))
    (Fin (b + 1) × Fin (c + 1)) ℂ := tens (spinMat b) (spinMat c)

/-- The factor of `J₊` from `(2ℓ, 2k - 2)` to `(2ℓ, 2k)`. -/
noncomputable def lam (P : ℤ × ℤ) : ℝ := √(((P.1 : ℝ) + P.2) / 2 * (((P.1 : ℝ) - P.2) / 2 + 1))

/-- The matrix of `J₊` in the labels. -/
noncomputable def plusMat (b c : ℕ) : Matrix (pairSite b c) (pairSite b c) ℂ := fun p q =>
  if p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 + 2 then ((lam p.1 : ℝ) : ℂ) else 0

/-- The states of the pair as they come from the decomposition. -/
abbrev PIdx (b c : ℕ) : Type := Σ r : Fin (min b c + 1), Fin (b + c - 2 * (r : ℕ) + 1)

/-- The label of a state. -/
def pLab (b c : ℕ) (t : PIdx b c) : ℤ × ℤ :=
  (((b + c - 2 * (t.1 : ℕ) : ℕ) : ℤ), ((b + c - 2 * (t.1 : ℕ) : ℕ) : ℤ) - 2 * (t.2 : ℕ))

lemma pLab_mem {b c : ℕ} (t : PIdx b c) : pLab b c t ∈ pairSite b c := by
  obtain ⟨⟨r, hr⟩, ⟨i, hi⟩⟩ := t
  rw [mem_pairSite, pLab]
  dsimp only at hi ⊢
  omega

lemma pLab_bij (b c : ℕ) :
    Function.Bijective (fun t : PIdx b c => (⟨pLab b c t, pLab_mem t⟩ : pairSite b c)) := by
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩ ⟨⟨r', hr'⟩, ⟨i', hi'⟩⟩ h
    have h := congrArg Subtype.val h
    simp only [pLab, Prod.mk.injEq] at h
    dsimp only at hi hi'
    obtain rfl : r = r' := by omega
    obtain rfl : i = i' := by omega
    rfl
  · rintro ⟨⟨x, k⟩, h⟩
    rw [mem_pairSite] at h
    dsimp only at h
    refine ⟨⟨⟨((b + c - x) / 2).toNat, by omega⟩, ⟨((x - k) / 2).toNat, by dsimp only; omega⟩⟩, ?_⟩
    refine Subtype.ext (Prod.ext ?_ ?_) <;> simp only [pLab] <;> omega

/-- **The frame of a pair of spins.** -/
theorem exists_frame (b c : ℕ) :
    ∃ F : Matrix (Fin (b + 1) × Fin (c + 1)) (pairSite b c) ℂ, Fᴴ * F = 1 ∧ F * Fᴴ = 1 ∧
      Fᴴ * pairJ b c 2 * F = diagonal (fun p => (p.1.2 : ℂ) / 2) ∧
      Fᴴ * jPlus (pairJ b c) * F = plusMat b c ∧
      Fᴴ * casimir (pairJ b c) * F = diagonal (fun p => casZ p.1.1) := by
  obtain ⟨W, h1, h2, h3, h4⟩ := exists_pair b c
  let G : Matrix (Fin (b + 1) × Fin (c + 1)) (PIdx b c) ℂ := of fun p t => W t.1 p t.2
  let e : pairSite b c ≃ PIdx b c := (Equiv.ofBijective _ (pLab_bij b c)).symm
  have he : ∀ p, pLab b c (e p) = p.1 := fun p =>
    congrArg Subtype.val ((Equiv.ofBijective _ (pLab_bij b c)).apply_symm_apply p)
  have hmul : ∀ (B : Matrix (Fin (b + 1) × Fin (c + 1)) (Fin (b + 1) × Fin (c + 1)) ℂ) (s t : PIdx b c), (Gᴴ * B * G) s t =
      ((W s.1)ᴴ * (B * W t.1)) s.2 t.2 := by
    intro B s t
    rw [← Matrix.mul_assoc]; rfl
  have hoff : ∀ {B : Matrix (Fin (b + 1) × Fin (c + 1)) (Fin (b + 1) × Fin (c + 1)) ℂ} {D : ∀ r : Fin (min b c + 1),
      Matrix (Fin (b + c - 2 * (r : ℕ) + 1)) (Fin (b + c - 2 * (r : ℕ) + 1)) ℂ},
      (∀ r, B * W r = W r * D r) → (∀ s t : PIdx b c, s.1 ≠ t.1 → (Gᴴ * B * G) s t = 0) ∧
        ∀ r i j, (Gᴴ * B * G) ⟨r, i⟩ ⟨r, j⟩ = D r i j := by
    intro B D hB
    refine ⟨fun s t hst => ?_, fun r i j => ?_⟩
    · rw [hmul, hB, ← Matrix.mul_assoc, h2 _ _ hst, Matrix.zero_mul]; rfl
    · rw [hmul]; dsimp only; rw [hB, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hsub : ∀ B : Matrix (Fin (b + 1) × Fin (c + 1)) (Fin (b + 1) × Fin (c + 1)) ℂ, (G.submatrix id e)ᴴ * B * G.submatrix id e =
      (Gᴴ * B * G).submatrix e e := fun B => rfl
  refine ⟨G.submatrix id e, ?_, ?_, ?_, ?_, ?_⟩
  · have := hsub 1
    rw [Matrix.mul_one, Matrix.mul_one] at this
    rw [this]
    have hG : Gᴴ * G = 1 := by
      have h5 := hoff (B := 1) (D := fun r => 1) fun r => by rw [Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_one] at h5
      ext ⟨r, i⟩ ⟨s, j⟩
      by_cases hrs : r = s
      · subst hrs
        rw [h5.2, one_apply, one_apply]
        simp
      · rw [h5.1 _ _ hrs, one_apply_ne]
        intro h; exact hrs (congrArg Sigma.fst h)
    rw [hG, submatrix_one_equiv]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv]
    have : G * Gᴴ = 1 := by
      rw [← h3]
      ext p q
      rw [mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
      rfl
    rw [this]; simp
  · rw [hsub]
    obtain ⟨h5, h6⟩ := hoff fun r => h4 r 2
    ext p q
    rw [submatrix_apply, diagonal_apply, ← he p]
    have hpq : p = q ↔ e p = e q := e.injective.eq_iff.symm
    simp only [hpq]
    generalize e p = s
    generalize e q = t
    obtain ⟨r, i⟩ := s
    obtain ⟨r', j⟩ := t
    by_cases hr : r = r'
    · subst hr
      rw [h6, spinMat_two, diagonal_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, pLab, spinWeight]
        push_cast; ring
      · rw [ite_eq_right hij, ite_eq_right]
        intro h; exact hij (by simpa using h)
    · rw [h5 _ _ hr, ite_eq_right]
      intro h; exact hr (congrArg Sigma.fst h)
  · rw [hsub]
    obtain ⟨h5, h6⟩ := hoff fun r => (intertwine_plus (h4 r)).trans (by rw [jPlus_spinMat])
    ext p q
    rw [submatrix_apply, plusMat, ← he p, ← he q]
    generalize e p = s
    generalize e q = t
    obtain ⟨r, i⟩ := s
    obtain ⟨r', j⟩ := t
    by_cases hr : r = r'
    · subst hr
      rw [h6, spinPlus_apply]
      by_cases hij : (i : ℕ) + 1 = j
      · rw [ite_eq_left hij, ite_eq_left ⟨rfl, by simp only [pLab]; rw [← hij]; push_cast; ring⟩, pLab, lam,
          ← hij]
        congr 2
        push_cast; ring
      · rw [ite_eq_right hij, ite_eq_right (by simp only [pLab]; omega)]
    · rw [h5 _ _ hr, ite_eq_right]
      have := r.2; have := r'.2
      have : (r : ℕ) ≠ r' := fun h => hr (Fin.ext h)
      simp only [pLab]; omega
  · rw [hsub]
    obtain ⟨h5, h6⟩ := hoff (B := casimir (pairJ b c)) (D := fun r => cas (b + c - 2 * (r : ℕ)) • 1)
      fun r => by rw [casimir_mul (h4 r), Matrix.mul_smul, Matrix.mul_one]
    ext p q
    rw [submatrix_apply, diagonal_apply, ← he p]
    have hpq : p = q ↔ e p = e q := e.injective.eq_iff.symm
    simp only [hpq]
    generalize e p = s
    generalize e q = t
    obtain ⟨r, i⟩ := s
    obtain ⟨r', j⟩ := t
    by_cases hr : r = r'
    · subst hr
      rw [h6, Matrix.smul_apply, one_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, pLab, cas, casZ, smul_eq_mul, mul_one]
        push_cast; ring
      · rw [ite_eq_right hij, ite_eq_right, smul_zero]
        intro h; exact hij (by simpa using h)
    · rw [h5 _ _ hr, ite_eq_right]
      intro h; exact hr (congrArg Sigma.fst h)

end ThreeSpin
