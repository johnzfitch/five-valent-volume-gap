/-
One sector as a tridiagonal problem: an orthonormal basis of the sector in which one pair Casimir is diagonal and the other one is the real tridiagonal matrix `tri`.
-/
import PairingMeasurements.SectorTri

namespace PairingMeasurements.SectorRow

open Matrix Finset VolumeGap Radial SectorDat ConservedQuantity

/-- An orthonormal basis `e i`, `i < n`, of the invariant vectors with the spin `y` of the pair `(0, 4)`, in which `X` is diagonal and `Y` tridiagonal. -/
structure Frame (a : Fin 5 → ℕ) (y : ℕ) (X Y : Op a) (D : Dat) (e : ℕ → SpinIndex a → ℂ) : Prop where
  orth : ∀ i < D.n, ∀ j < D.n, star (e i) ⬝ᵥ e j = if i = j then 1 else 0
  inv : ∀ i < D.n, ∀ k, tot a k *ᵥ e i = 0
  sec : ∀ i < D.n, pairCas a 0 4 *ᵥ e i = ((rcas y : ℝ) : ℂ) • e i
  span : ∀ φ, (∀ k, tot a k *ᵥ φ = 0) → pairCas a 0 4 *ᵥ φ = ((rcas y : ℝ) : ℂ) • φ → φ = ∑ i ∈ range D.n, (star (e i) ⬝ᵥ φ) • e i
  diag : ∀ i < D.n, X *ᵥ e i = ((D.ell i * (D.ell i + 1) : ℝ) : ℂ) • e i
  trid : ∀ i < D.n, ∀ v, star (e i) ⬝ᵥ (Y *ᵥ v) = ∑ j ∈ range D.n, (tri D i j : ℂ) * (star (e j) ⬝ᵥ v)

lemma eigen_ortho {ι : Type*} [Fintype ι] {X : Matrix ι ι ℂ} (hX : X.IsHermitian) {v w : ι → ℂ} {x y : ℝ} (hv : X *ᵥ v = (x : ℂ) • v) (hw : X *ᵥ w = (y : ℂ) • w) (h : x ≠ y) :
    star v ⬝ᵥ w = 0 := by
  have h1 : star v ⬝ᵥ (X *ᵥ w) = star (X *ᵥ v) ⬝ᵥ w := by rw [star_mulVec, hX.eq, dotProduct_mulVec]
  rw [hv, hw, dotProduct_smul, star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ((y : ℂ) - x) * (star v ⬝ᵥ w) = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (by exact_mod_cast h.symm))

theorem exists_frame (a : Fin 5 → ℕ) (ρ : Equiv.Perm (Fin 5)) (h3 : ρ 3 = 0) (h4 : ρ 4 = 4) {y : ℕ} (F : Fits (a (ρ 0)) (a (ρ 1)) (a (ρ 2)) y) (O : Other y (a 0) (a 4)) :
    ∃ e, Frame a y (pairCas a (ρ 1) (ρ 2)) (pairCas a (ρ 0) (ρ 2)) (dat (a (ρ 0)) (a (ρ 1)) (a (ρ 2)) y F) e := by
  obtain ⟨E, m, i1, i2, i3, hm, i5, i6, i7⟩ := SectorBasis.exists_basis a ρ
  rw [h3, h4] at i6
  have O' : Other y (a (ρ 3)) (a (ρ 4)) := by rw [h3, h4]; exact O
  obtain ⟨s, θ, t1, t2, t3, t4⟩ := exists_row (c := (a ∘ ρ) 0) (b₁ := (a ∘ ρ) 1) (b₂ := (a ∘ ρ) 2) (b₃ := (a ∘ ρ) 3) (b₄ := (a ∘ ρ) 4) hm F O'
  set D := dat (a (ρ 0)) (a (ρ 1)) (a (ρ 2)) y F with hD
  have col : ∀ (B : Op a) (d : Site (a ∘ ρ) → ℂ), B * E = E * diagonal d → ∀ p, B *ᵥ (fun x => E x p) = d p • fun x => E x p := fun B d h p => by
    ext x
    have := congrFun (congrFun h x) p
    rw [mul_diagonal] at this
    exact this.trans (mul_comm _ _)
  have hgram : ∀ p q, star (fun x => E x p) ⬝ᵥ (fun x => E x q) = if p = q then 1 else 0 := fun p q => by
    have := congrFun (congrFun i1 p) q
    rwa [one_apply] at this
  have hinj : ∀ i < D.n, ∀ j < D.n, s i = s j → i = j := fun i hi j hj h => by
    have := congrArg (fun p => p.1.1) h
    simp only [t2 i hi, t2 j hj] at this
    omega
  have hcoef : ∀ j v, star (fun x => θ j * E x (s j)) ⬝ᵥ v = star (θ j) * (Eᴴ *ᵥ v) (s j) := fun j v => by
    simp only [dotProduct, mulVec, conjTranspose_apply, Pi.star_apply, star_mul', mul_sum, mul_assoc]
  have hsmul : ∀ j, (fun x => θ j * E x (s j)) = θ j • fun x => E x (s j) := fun j => rfl
  have hsec : ∀ i < D.n, pairCas a 0 4 *ᵥ (fun x => θ i * E x (s i)) = ((rcas y : ℝ) : ℂ) • fun x => θ i * E x (s i) := fun i hi => by
    rw [hsmul, mulVec_smul, col _ _ i6, t2 i hi, casZ_real, smul_comm]; push_cast; rfl
  refine ⟨fun i x => θ i * E x (s i), ⟨fun i hi j hj => ?_, fun i hi k => ?_, hsec, fun φ h5 h6 => ?_, fun i hi => ?_, fun i hi v => ?_⟩⟩
  · rw [hsmul, hsmul, star_smul, smul_dotProduct, dotProduct_smul, hgram]
    by_cases h : i = j
    · subst h; simpa using t1 i
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hinj i hi j hj h')]; simp
  · rw [hsmul, mulVec_smul]
    have : tot a k *ᵥ (fun x => E x (s i)) = 0 := by ext x; exact congrFun (congrFun (i2 k) x) (s i)
    rw [this, smul_zero]
  · have h7 : ∀ p : Site (a ∘ ρ), p.1.2 ≠ y → (Eᴴ *ᵥ φ) p = 0 := fun p hp => by
      have h8 := col _ _ i6 p
      rw [casZ_real] at h8
      refine eigen_ortho (pairCas_isHermitian a 0 4) h8 h6 fun h => hp ?_
      have h9 := casZ_inj (site_nonneg p).2 (Int.natCast_nonneg y) (by rw [casZ_real, casZ_real, h]; push_cast; rfl)
      exact h9
    conv_lhs => rw [i3 φ h5]
    have h8 : E *ᵥ (Eᴴ *ᵥ φ) = ∑ p, (Eᴴ *ᵥ φ) p • fun x => E x p := by
      ext x; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact sum_congr rfl fun p _ => mul_comm _ _
    have h9 : ∑ p, (Eᴴ *ᵥ φ) p • (fun x => E x p) = ∑ p ∈ (range D.n).image s, (Eᴴ *ᵥ φ) p • fun x => E x p := by
      symm
      refine sum_subset (subset_univ _) fun q _ hq => ?_
      have h10 : (Eᴴ *ᵥ φ) q = 0 := h7 q fun h => by
        obtain ⟨j, hj, rfl⟩ := t3 q h
        exact hq (mem_image_of_mem _ (mem_range.2 hj))
      rw [h10, zero_smul]
    rw [h8, h9, sum_image fun x hx z hz h => hinj x (mem_range.1 hx) z (mem_range.1 hz) h]
    refine sum_congr rfl fun j _ => ?_
    rw [hcoef, hsmul, smul_smul]
    congr 1
    linear_combination -(Eᴴ *ᵥ φ) (s j) * t1 j
  · have h7 : casZ (s i).1.1 = ((D.ell i * (D.ell i + 1) : ℝ) : ℂ) := by
      rw [casZ_real, t2 i hi, hD, ell_eq]; rfl
    rw [hsmul, mulVec_smul, col _ _ i5, h7, smul_comm]
  · obtain ⟨B, hB⟩ : ∃ B : Matrix (Site (a ∘ ρ)) (Site (a ∘ ρ)) ℂ, B = big ((a ∘ ρ) 0) ((a ∘ ρ) 1) ((a ∘ ρ) 2) ((a ∘ ρ) 3) ((a ∘ ρ) 4) m := ⟨_, rfl⟩
    rw [← hB] at t4
    have h7 : Eᴴ *ᵥ (pairCas a (ρ 0) (ρ 2) *ᵥ v) = B *ᵥ (Eᴴ *ᵥ v) := by
      have h8 : pairCas a (ρ 0) (ρ 2) * E = E * B := hB ▸ i7
      have h9 : (pairCas a (ρ 0) (ρ 2) * E)ᴴ = Eᴴ * pairCas a (ρ 0) (ρ 2) := by rw [conjTranspose_mul, (pairCas_isHermitian a _ _).eq]
      have h10 : B = Eᴴ * (pairCas a (ρ 0) (ρ 2) * E) := by rw [h8, ← Matrix.mul_assoc, i1, Matrix.one_mul]
      have h11 : Bᴴ = B := by
        rw [h10, conjTranspose_mul, h9, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [mulVec_mulVec, ← h9, h8, conjTranspose_mul, h11, mulVec_mulVec]
    rw [hcoef, h7]
    simp only [hcoef]
    exact t4 i hi (Eᴴ *ᵥ v)

end PairingMeasurements.SectorRow
