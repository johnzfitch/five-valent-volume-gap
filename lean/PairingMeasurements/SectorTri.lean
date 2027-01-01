/-
One row of the sites: the matrix of the second Casimir is the real tridiagonal matrix `tri` after a change of the phases.
-/
import PairingMeasurements.SectorRow

namespace PairingMeasurements.SectorRow

open Matrix Finset VolumeGap Radial SectorDat

variable {c b₁ b₂ b₃ b₄ y : ℕ} {m : Matrix (gridSite c b₁ b₂ b₃ b₄) (gridSite c b₁ b₂ b₃ b₄) ℂ}

/-- `y` is a possible spin of the other pair. -/
structure Other (y b₃ b₄ : ℕ) : Prop where
  even : ((y : ℤ) - b₃ - b₄) % 2 = 0
  h1 : (b₃ : ℤ) - b₄ ≤ y
  h2 : (b₄ : ℤ) - b₃ ≤ y
  h3 : (y : ℤ) ≤ b₃ + b₄

lemma exists_phases (z : ℕ → ℂ) : ∃ θ : ℕ → ℂ, (∀ i, star (θ i) * θ i = 1) ∧ ∀ i, z i = θ i * (-(‖z i‖ : ℂ)) * star (θ (i + 1)) := by
  let f : ℕ → ℂ := fun i => if z i = 0 then 1 else -(star (z i)) / ‖z i‖
  have hf : ∀ i, star (f i) * f i = 1 := fun i => by
    simp only [f]
    split_ifs with h
    · simp
    · have h1 : ((‖z i‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h)
      have h2 : z i * star (z i) = (‖z i‖ : ℂ) ^ 2 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      simp only [star_div₀, star_neg, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal] at h2 ⊢
      field_simp
      linear_combination h2
  have hp : ∀ i, star (∏ j ∈ range i, f j) * ∏ j ∈ range i, f j = 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [prod_range_succ, star_mul']; linear_combination star (f i) * f i * ih + hf i
  refine ⟨fun i => ∏ j ∈ range i, f j, hp, fun i => ?_⟩
  · have hi := hp i
    dsimp only
    rw [prod_range_succ, star_mul']
    by_cases h : z i = 0
    · simp [h]
    · have h1 : ((‖z i‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h)
      have h2 : (‖z i‖ : ℂ) * star (f i) = -z i := by
        simp only [f, ite_eq_right h, star_div₀, star_neg, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
        field_simp
      linear_combination -z i * hi + (star (∏ j ∈ range i, f j) * ∏ j ∈ range i, f j) * h2

lemma big_diag (hm : LinkRel (cas b₁) (cas b₂) (gK c b₁ b₂ b₃ b₄) (gL c b₁ b₂ b₃ b₄) (gG c b₁ b₂ b₃ b₄) m) (F : Fits c b₁ b₂ y) (p : gridSite c b₁ b₂ b₃ b₄) (hp : p.1.2 = y) :
    big c b₁ b₂ b₃ b₄ m p p = (((dat c b₁ b₂ y F).vd ((p.1.1 : ℝ) / 2) : ℝ) : ℂ) := by
  have hc : ∀ n : ℕ, cas n = ((rcas n : ℝ) : ℂ) := fun n => by unfold cas rcas; push_cast; ring
  unfold big
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, gK, gG, diagonal_apply_eq, diagonal_apply_eq, diag_entry hm, casZ_real, casZ_real, hc, hc, hp, smul_eq_mul,
    mul_one, vd_eq, show (p.1.1 : ℝ) / 2 * ((p.1.1 : ℝ) / 2 + 1) = rcas p.1.1 from rfl]
  norm_cast
  by_cases h : rcas p.1.1 = 0
  · have h0 := (site_nonneg p).1
    have h1 : p.1.1 = 0 := by
      by_contra h2
      have : (0 : ℝ) < p.1.1 := by exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h2)
      have : 0 < rcas p.1.1 := by unfold rcas; positivity
      exact this.ne' h
    have h2 := mem_gridSite.1 p.2
    have h3 : b₁ = b₂ := by omega
    rw [h, h3]; simp; ring
  · field_simp; ring

/-- The sites of the row. -/
theorem exists_row (hm : LinkRel (cas b₁) (cas b₂) (gK c b₁ b₂ b₃ b₄) (gL c b₁ b₂ b₃ b₄) (gG c b₁ b₂ b₃ b₄) m) (F : Fits c b₁ b₂ y) (O : Other y b₃ b₄) :
    ∃ (s : ℕ → gridSite c b₁ b₂ b₃ b₄) (θ : ℕ → ℂ), (∀ i, star (θ i) * θ i = 1) ∧ (∀ i < (dat c b₁ b₂ y F).n, (s i).1 = (low c b₁ b₂ y + 2 * i, (y : ℤ))) ∧
      (∀ p : gridSite c b₁ b₂ b₃ b₄, p.1.2 = y → ∃ i < (dat c b₁ b₂ y F).n, p = s i) ∧
      ∀ i < (dat c b₁ b₂ y F).n, ∀ w : gridSite c b₁ b₂ b₃ b₄ → ℂ,
        star (θ i) * ∑ q, big c b₁ b₂ b₃ b₄ m (s i) q * w q = ∑ j ∈ range (dat c b₁ b₂ y F).n, (tri (dat c b₁ b₂ y F) i j : ℂ) * (star (θ j) * w (s j)) := by
  set D := dat c b₁ b₂ y F with hD
  have hn : D.n = num c b₁ b₂ y := rfl
  have hmem : ∀ i < D.n, (low c b₁ b₂ y + 2 * (i : ℤ), (y : ℤ)) ∈ gridSite c b₁ b₂ b₃ b₄ := fun i hi => (mem_row F O.even O.h1 O.h2 O.h3).2 ⟨i, hi, rfl⟩
  let s : ℕ → gridSite c b₁ b₂ b₃ b₄ := fun i => if h : i < D.n then ⟨_, hmem i h⟩ else ⟨_, hmem 0 D.hn⟩
  have hs : ∀ i < D.n, (s i).1 = (low c b₁ b₂ y + 2 * i, (y : ℤ)) := fun i hi => by simp only [s, dite_eq_left hi]
  have hall : ∀ p : gridSite c b₁ b₂ b₃ b₄, p.1.2 = y → ∃ i < D.n, p = s i := fun p hp => by
    obtain ⟨i, hi, hx⟩ := (mem_row F (x := p.1.1) O.even O.h1 O.h2 O.h3).1 (by rw [← hp]; exact p.2)
    exact ⟨i, hi, Subtype.ext (by rw [hs i hi]; exact Prod.ext hx hp)⟩
  obtain ⟨θ, h1, h2⟩ := exists_phases fun i => m (s i) (s (i + 1))
  have hinj : ∀ i < D.n, ∀ j < D.n, s i = s j → i = j := fun i hi j hj h => by
    have := congrArg (fun p => p.1.1) h
    simp only [hs i hi, hs j hj] at this
    omega
  have hell : ∀ i < D.n, (((s i).1.1 : ℤ) : ℝ) / 2 = D.ell i := fun i hi => by rw [hs i hi, hD, ell_eq]
  have hnorm : ∀ i, i + 1 < D.n → ‖m (s i) (s (i + 1))‖ = √(D.cb (D.ell i) * D.ca (D.ell (i + 1))) := fun i hi => by
    have a1 := hs i (by omega)
    have a2 := hs (i + 1) hi
    have h3 := link_modulus hm (p := s i) (q := s (i + 1)) (by rw [a1, a2]; push_cast; ring) (by rw [a1, a2])
    have hx : 1 < (s (i + 1)).1.1 := by
      have := (site_nonneg (s i)).1
      rw [a1] at this; rw [a2]; push_cast; dsimp only at *; omega
    have h4 := cacb_eq F hx
    rw [← hD, hell _ hi, show D.ell (i + 1) - 1 = D.ell i by rw [show D.ell (i + 1) = D.ell i + 1 by unfold Dat.ell; push_cast; ring]; ring] at h4
    have hg := mem_gridSite.1 (s (i + 1)).2
    have hf := gridX_factors_nonneg (S := c) (a₂ := b₁) (a₃ := b₂) (p := (s (i + 1)).1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hx' : (1 : ℝ) < (s (i + 1)).1.1 := by exact_mod_cast hx
    have h5 : ‖m (s i) (s (i + 1))‖ ^ 2 = lf c b₁ b₂ (s (i + 1)).1.1 y := by
      have h6 : ‖(((s (i + 1)).1.1 : ℤ) : ℂ) * m (s i) (s (i + 1))‖ ^ 2 = gridX c b₁ b₂ (s (i + 1)).1 ^ 2 := by rw [h3]
      unfold gridX at h6
      rw [norm_mul, mul_pow, mul_pow, Real.sq_sqrt hf.1, Real.sq_sqrt (mul_nonneg hf.2.1 hf.2.2), Complex.norm_intCast, sq_abs] at h6
      unfold lf
      rw [eq_div_iff (by positivity), mul_comm, h6, a2]
    rw [h4, ← h5, Real.sqrt_sq (norm_nonneg _)]
  have key : ∀ i < D.n, ∀ j < D.n, big c b₁ b₂ b₃ b₄ m (s i) (s j) = θ i * (tri D i j : ℂ) * star (θ j) := fun i hi j hj => by
    have off : ∀ p q, p ≠ q → big c b₁ b₂ b₃ b₄ m p q = m p q := fun p q h => by
      unfold big gK gG
      rw [Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne h, diagonal_apply_ne _ h, diagonal_apply_ne _ h]; simp
    unfold tri
    split_ifs with e1 e2 e3
    · subst e1
      rw [big_diag hm F _ (by rw [hs i hi]), hell i hi, ← hD]
      linear_combination -((D.vd (D.ell i) : ℝ) : ℂ) * h1 i
    · subst e2
      rw [off _ _ fun h => by have := hinj _ hi _ hj h; omega, h2 i, hnorm i hj]; push_cast; ring
    · subst e3
      rw [off _ _ fun h => by have := hinj _ hi _ hj h; omega]
      have : m (s (j + 1)) (s j) = star (m (s j) (s (j + 1))) := (congrFun (congrFun hm.herm _) _).symm
      rw [this, h2 j, hnorm j hi]
      simp only [star_mul', star_neg, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    · rw [off _ _ fun h => e1 (hinj _ hi _ hj h)]
      by_contra h
      have := (link_support hm (p := s i) (q := s j) (fun h' => h (by rw [h']; simp))).2
      rw [hs i hi, hs j hj] at this
      dsimp only at this
      omega
  refine ⟨s, θ, h1, hs, hall, fun i hi w => ?_⟩
  have e1 : ∑ q, big c b₁ b₂ b₃ b₄ m (s i) q * w q = ∑ j ∈ range D.n, big c b₁ b₂ b₃ b₄ m (s i) (s j) * w (s j) := by
    symm
    rw [← sum_image (f := fun q => big c b₁ b₂ b₃ b₄ m (s i) q * w q) fun x hx z hz h => hinj x (mem_range.1 hx) z (mem_range.1 hz) h]
    refine sum_subset (subset_univ _) fun q _ hq => ?_
    have hy : q.1.2 ≠ y := fun h => by
      obtain ⟨j, hj, rfl⟩ := hall q h
      exact hq (mem_image_of_mem _ (mem_range.2 hj))
    have hne : s i ≠ q := fun h => hy (by rw [← h, hs i hi])
    have h0 : m (s i) q = 0 := by
      by_contra h
      exact hy (by rw [← (link_support hm h).1, hs i hi])
    unfold big gK gG
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hne, diagonal_apply_ne _ hne, diagonal_apply_ne _ hne, h0]; simp
  rw [e1, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [key i hi j (mem_range.1 hj)]
  linear_combination ((tri D i j : ℝ) : ℂ) * star (θ j) * w (s j) * h1 i

end PairingMeasurements.SectorRow
