/-
Lemma 2.1 of "The Three-Spin Limit of the Five-Valent Volume Operator": the matrix whose columns are the
basis of the weight space numbered by the sites (`exists_ray_matrix`).
-/
import ThreeSpin.GridSpace

namespace ThreeSpin

open Matrix Finset VolumeGap VolumeGap.Racah
open scoped Kronecker

lemma mem_raySite' {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} : p ∈ raySite b c a M ↔
    ((0 ≤ p.1 ∧ p.1 ≤ b + c) ∧ -(a : ℤ) - M ≤ p.2 ∧ p.2 ≤ a - M) ∧
    (b : ℤ) - c ≤ p.1 ∧ (c : ℤ) - b ≤ p.1 ∧ (p.1 - b - c) % 2 = 0 ∧ (p.2 - a - M) % 2 = 0 ∧
      p.2 ≤ p.1 ∧ -p.2 ≤ p.1 ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 0 := by
  simp only [raySite, mem_filter, mem_product, mem_Icc]

lemma plusMat_apply (b c : ℕ) (p q : pairSite b c) : plusMat b c p q =
    if p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 + 2 then ((lam p.1 : ℝ) : ℂ) else 0 := rfl

lemma plusMatH_apply (b c : ℕ) (p q : pairSite b c) : (plusMat b c)ᴴ p q =
    star (if q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 + 2 then ((lam q.1 : ℝ) : ℂ) else 0) := rfl

variable (b c a : ℕ) (M : ℤ)

/-- The state of the pair and of the third spin at a site: `k = -g` and `m = M + g`. -/
def siteIdx (p : raySite b c a M) : pairSite b c × Fin (a + 1) :=
  (⟨(p.1.1, -p.1.2), by
    have := mem_raySite'.1 p.2; rw [mem_pairSite]; dsimp only; omega⟩,
   ⟨((a - M - p.1.2) / 2).toNat, by have := mem_raySite'.1 p.2; omega⟩)

lemma siteIdx_val (p : raySite b c a M) :
    ((siteIdx b c a M p).2 : ℤ) * 2 = a - M - p.1.2 := by
  have := mem_raySite'.1 p.2
  change (((a - M - p.1.2) / 2).toNat : ℤ) * 2 = _
  omega

lemma siteIdx_inj : Function.Injective (siteIdx b c a M) := by
  intro p q h
  have h1 := congrArg (fun t => t.1.1) h
  simp only [siteIdx, Prod.mk.injEq] at h1
  exact Subtype.ext (Prod.ext h1.1 (neg_injective h1.2))

/-- The states of weight `M / 2` are those of the sites. -/
lemma siteIdx_surj (hbc : (b + c) % 2 = 0) (t : pairSite b c × Fin (a + 1))
    (ht : t.1.1.2 + a - 2 * (t.2 : ℕ) = M) : ∃ p, siteIdx b c a M p = t := by
  obtain ⟨⟨⟨x, k⟩, h⟩, ⟨i, hi⟩⟩ := t
  have h' := mem_pairSite.1 h
  dsimp only at ht h'
  refine ⟨⟨(x, -k), ?_⟩, ?_⟩
  · rw [mem_raySite']; dsimp only; omega
  · refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (Fin.ext ?_)
    · change - -k = k; omega
    · change ((a - M - -k) / 2).toNat = i; omega

/-- The matrix of `2U` in the frame. -/
noncomputable def frameU : Matrix (pairSite b c × Fin (a + 1)) (pairSite b c × Fin (a + 1)) ℂ :=
  of (fun p q : pairSite b c => ((linkKernel (rayX b c) (fun _ => 0) p.1 q.1 : ℝ) : ℂ)) ⊗ₖ 1 +
    Complex.I • (plusMat b c ⊗ₖ (spinPlus a)ᴴ - (plusMat b c)ᴴ ⊗ₖ spinPlus a)

/-- The phases of the vertical links. -/
noncomputable def zeta (g : ℤ) : ℂ := (-Complex.I) ^ (g / 2)

lemma zeta_norm (g : ℤ) : star (zeta g) * zeta g = 1 := by
  rw [zeta, Complex.star_def, map_zpow₀, map_neg, Complex.conj_I, neg_neg, ← mul_zpow]
  simp

lemma zeta_succ (g : ℤ) : zeta (g + 2) = -Complex.I * zeta g := by
  rw [zeta, zeta, show (g + 2) / 2 = g / 2 + 1 by omega,
    zpow_add_one₀ (neg_ne_zero.2 Complex.I_ne_zero), mul_comm]

lemma rayY_eq {p q : raySite b c a M} (h1 : q.1.1 = p.1.1) (h2 : q.1.2 = p.1.2 + 2) :
    lam (p.1.1, -p.1.2) * √((((siteIdx b c a M p).2 : ℕ) : ℝ) *
      ((a : ℝ) + 1 - ((siteIdx b c a M p).2 : ℕ))) = rayY a M q.1 := by
  have h3 : (((siteIdx b c a M p).2 : ℕ) : ℝ) * 2 = a - M - p.1.2 := by
    exact_mod_cast siteIdx_val b c a M p
  have h4 : (((siteIdx b c a M p).2 : ℕ) : ℝ) = (a - M - p.1.2) / 2 := by linarith
  rw [h4, rayY, lam, mul_comm, h1, h2]
  congr 2
  · push_cast; ring
  · push_cast; ring

/-- The matrix of `2U` at two sites. -/
lemma frameU_site (p q : raySite b c a M) :
    star (zeta p.1.2) * frameU b c a (siteIdx b c a M p) (siteIdx b c a M q) * zeta q.1.2 =
      ((rayMatrix b c a M p q : ℝ) : ℂ) := by
  have hp := siteIdx_val b c a M p
  have hq := siteIdx_val b c a M q
  have z1 := zeta_norm p.1.2
  have z2 := zeta_norm q.1.2
  have e1 : (siteIdx b c a M p).1.1 = (p.1.1, -p.1.2) := rfl
  have e2 : (siteIdx b c a M q).1.1 = (q.1.1, -q.1.2) := rfl
  have hX : linkKernel (rayX b c) (fun _ => 0) (p.1.1, -p.1.2) (q.1.1, -q.1.2) *
      (if (siteIdx b c a M p).2 = (siteIdx b c a M q).2 then 1 else 0) =
      linkKernel (rayX b c) (fun _ => 0) p.1 q.1 := by
    have hR : ∀ P : ℤ × ℤ, rayX b c (P.1, -P.2) = rayX b c P := fun P => by
      unfold rayX; push_cast; congr 2; ring
    unfold linkKernel
    dsimp only
    simp only [hR, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  rw [frameU, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, kroneckerMap_apply,
    kroneckerMap_apply, kroneckerMap_apply, of_apply, one_apply, plusMat_apply, plusMatH_apply,
    spinPlus_apply, spinPlus_conjTranspose_apply, e1, e2, rayMatrix]
  have hX' : ((linkKernel (rayX b c) (fun _ => 0) (p.1.1, -p.1.2) (q.1.1, -q.1.2) : ℝ) : ℂ) *
      (if (siteIdx b c a M p).2 = (siteIdx b c a M q).2 then 1 else 0) =
      ((linkKernel (rayX b c) (fun _ => 0) p.1 q.1 : ℝ) : ℂ) := by
    rw [← hX]; push_cast; split_ifs <;> simp
  rw [hX']
  dsimp only
  by_cases c1 : q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 + 2
  · have hY := rayY_eq b c a M c1.1 c1.2
    have k1 : linkKernel (rayX b c) (fun _ => 0) p.1 q.1 = 0 := by
      unfold linkKernel; split_ifs <;> first | omega | rfl
    have k2 : linkKernel (rayX b c) (rayY a M) p.1 q.1 = rayY a M q.1 := by
      unfold linkKernel; split_ifs <;> first | omega | rfl
    rw [k1, k2, ← hY, ite_eq_left ⟨c1.1.symm, by omega⟩, ite_eq_left (by omega),
      ite_eq_right (c := q.1.1 = p.1.1 ∧ _) (by omega), c1.2, zeta_succ]
    simp only [smul_eq_mul, star_zero, zero_mul, sub_zero, Complex.ofReal_zero, zero_add,
      Complex.ofReal_mul]
    linear_combination (-(Complex.I * Complex.I)) * (lam (p.1.1, -p.1.2) : ℂ) *
      ((√((((siteIdx b c a M p).2 : ℕ) : ℝ) * ((a : ℝ) + 1 - ((siteIdx b c a M p).2 : ℕ))) : ℝ) : ℂ) *
        z1 - (lam (p.1.1, -p.1.2) : ℂ) *
      ((√((((siteIdx b c a M p).2 : ℕ) : ℝ) * ((a : ℝ) + 1 - ((siteIdx b c a M p).2 : ℕ))) : ℝ) : ℂ) *
        Complex.I_mul_I
  by_cases c2 : p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 + 2
  · have hY := rayY_eq b c a M c2.1 c2.2
    have k1 : linkKernel (rayX b c) (fun _ => 0) p.1 q.1 = 0 := by
      unfold linkKernel; split_ifs <;> first | omega | rfl
    have k2 : linkKernel (rayX b c) (rayY a M) p.1 q.1 = rayY a M p.1 := by
      unfold linkKernel; split_ifs <;> first | omega | rfl
    rw [k1, k2, ← hY, ite_eq_right (c := p.1.1 = q.1.1 ∧ _) (by omega),
      ite_eq_left (c := q.1.1 = p.1.1 ∧ _) ⟨c2.1.symm, by omega⟩,
      ite_eq_left (c := ((siteIdx b c a M p).2 : ℕ) + 1 = _) (by omega), c2.2, zeta_succ]
    simp only [smul_eq_mul, zero_mul, zero_sub, Complex.ofReal_zero, zero_add,
      Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal, map_mul, map_neg, Complex.conj_I]
    rw [Complex.star_def] at z2
    linear_combination (-(Complex.I * Complex.I)) * (lam (q.1.1, -q.1.2) : ℂ) *
      ((√((((siteIdx b c a M q).2 : ℕ) : ℝ) * ((a : ℝ) + 1 - ((siteIdx b c a M q).2 : ℕ))) : ℝ) : ℂ) *
        z2 - (lam (q.1.1, -q.1.2) : ℂ) *
      ((√((((siteIdx b c a M q).2 : ℕ) : ℝ) * ((a : ℝ) + 1 - ((siteIdx b c a M q).2 : ℕ))) : ℝ) : ℂ) *
        Complex.I_mul_I
  · have k2 : linkKernel (rayX b c) (rayY a M) p.1 q.1 =
        linkKernel (rayX b c) (fun _ => 0) p.1 q.1 := by
      unfold linkKernel; split_ifs <;> first | omega | rfl
    rw [k2, ite_eq_right (c := p.1.1 = q.1.1 ∧ _) (by omega),
      ite_eq_right (c := q.1.1 = p.1.1 ∧ _) (by omega)]
    simp only [zero_mul, star_zero, sub_zero, smul_zero, add_zero]
    by_cases h : p.1.2 = q.1.2
    · rw [← h]
      linear_combination ((linkKernel (rayX b c) (fun _ => 0) p.1 q.1 : ℝ) : ℂ) * z1
    · have : linkKernel (rayX b c) (fun _ => 0) p.1 q.1 = 0 := by
        unfold linkKernel; split_ifs <;> first | omega | rfl
      rw [this]; simp

/-- `2U` preserves the weight. -/
lemma frameU_weight (s t : pairSite b c × Fin (a + 1)) (h : frameU b c a s t ≠ 0) :
    s.1.1.2 - 2 * (s.2 : ℕ) = t.1.1.2 - 2 * (t.2 : ℕ) := by
  by_contra hne
  refine h ?_
  rw [frameU, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, kroneckerMap_apply,
    kroneckerMap_apply, kroneckerMap_apply, of_apply, one_apply, plusMat_apply, plusMatH_apply,
    spinPlus_apply, spinPlus_conjTranspose_apply]
  have h1 : ((linkKernel (rayX b c) (fun _ => 0) s.1.1 t.1.1 : ℝ) : ℂ) *
      (if s.2 = t.2 then 1 else 0) = 0 := by
    by_cases h2 : s.2 = t.2
    · have : linkKernel (rayX b c) (fun _ => 0) s.1.1 t.1.1 = 0 := by
        rw [h2] at hne
        unfold linkKernel; split_ifs <;> first | omega | rfl
      rw [this]; simp
    · rw [ite_eq_right h2, mul_zero]
  rw [h1]
  have h2 : ∀ x y : ℂ, (if s.1.1.1 = t.1.1.1 ∧ s.1.1.2 = t.1.1.2 + 2 then x else 0) *
      (if (t.2 : ℕ) + 1 = s.2 then y else 0) = 0 := fun x y => by
    split_ifs <;> first | omega | simp
  have h3 : ∀ x y : ℂ, star (if t.1.1.1 = s.1.1.1 ∧ t.1.1.2 = s.1.1.2 + 2 then x else 0) *
      (if (s.2 : ℕ) + 1 = t.2 then y else 0) = 0 := fun x y => by
    split_ifs <;> first | omega | simp
  rw [h2, h3]; simp

/-- **The basis as a matrix.** -/
theorem exists_ray_matrix (a : Fin 3 → ℕ) (M : ℤ) (hbc : (a 0 + a 1) % 2 = 0) :
    ∃ E : Matrix (SpinIndex a) (raySite (a 0) (a 1) (a 2) M) ℂ, Eᴴ * E = 1 ∧
      totZ a * E = ((M : ℂ) / 2) • E ∧
      (∀ φ, totZ a *ᵥ φ = ((M : ℂ) / 2) • φ → ∃ w, φ = E *ᵥ w) ∧
      ((2 : ℂ) • uz a) * E = E * (rayMatrix (a 0) (a 1) (a 2) M).map (fun x : ℝ => (x : ℂ)) := by
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := exists_pair_frame (a 0) (a 1)
  -- the frame on the full space
  let G₀ := F ⊗ₖ (1 : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ)
  obtain ⟨G, hG⟩ : ∃ G : Matrix (SpinIndex a) (pairSite (a 0) (a 1) × Fin (a 2 + 1)) ℂ,
    G = G₀.submatrix (threeEquiv a) id := ⟨_, rfl⟩
  have hsub : ∀ B : Matrix ((Fin (a 0 + 1) × Fin (a 1 + 1)) × Fin (a 2 + 1)) _ ℂ,
      B.submatrix (threeEquiv a) (threeEquiv a) * G = (B * G₀).submatrix (threeEquiv a) id := by
    intro B; rw [hG]; exact submatrix_mul_equiv _ _ _ _ _
  have g1 : Gᴴ * G = 1 := by
    have : Gᴴ * G = (G₀ᴴ * G₀).submatrix id id := by
      rw [hG, conjTranspose_submatrix]; exact submatrix_mul_equiv _ _ _ _ _
    rw [this]
    simp only [G₀]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, f1, conjTranspose_one, Matrix.one_mul,
      one_kronecker_one]
    rfl
  have g2 : G * Gᴴ = 1 := by
    have : G * Gᴴ = (G₀ * G₀ᴴ).submatrix (threeEquiv a) (threeEquiv a) := by
      rw [hG, conjTranspose_submatrix]; exact submatrix_mul_equiv _ _ _ (Equiv.refl _) _
    rw [this]
    simp only [G₀]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, f2, conjTranspose_one, Matrix.one_mul,
      one_kronecker_one, submatrix_one_equiv]
  have f4' : (jPlus (pairJ (a 0) (a 1)))ᴴ * F = F * (plusMat (a 0) (a 1))ᴴ := by
    have h := congrArg (fun X => Fᴴ * X * Fᴴ) f4
    rw [Matrix.mul_assoc Fᴴ (_ * F), Matrix.mul_assoc _ F, f2, Matrix.mul_one, ← Matrix.mul_assoc Fᴴ F,
      f1, Matrix.one_mul] at h
    have h := congrArg conjTranspose h
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h
    exact h
  let wtOf : pairSite (a 0) (a 1) × Fin (a 2 + 1) → ℂ :=
    fun t => (t.1.1.2 : ℂ) / 2 + spinWeight (a 2) t.2
  have gZ : totZ a * G = G * diagonal wtOf := by
    have e1 : (diagonal wtOf : Matrix _ _ ℂ) =
        diagonal (fun p : pairSite (a 0) (a 1) => (p.1.2 : ℂ) / 2) ⊗ₖ 1 + 1 ⊗ₖ spinMat (a 2) 2 := by
      ext s t
      rw [Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply, spinMat_two, one_apply, one_apply,
        diagonal_apply, diagonal_apply, diagonal_apply]
      by_cases h1 : s.1 = t.1 <;> by_cases h2 : s.2 = t.2 <;> simp [h1, h2, Prod.ext_iff, wtOf]
    have e2 : G * diagonal wtOf = (G₀ * diagonal wtOf).submatrix (threeEquiv a) id := by
      rw [hG]; rfl
    rw [totZ_eq, hsub, e2, e1]
    simp only [G₀]
    rw [Matrix.add_mul, Matrix.mul_add]
    simp only [← mul_kronecker_mul, f3, Matrix.one_mul, Matrix.mul_one]
  have gU : ((2 : ℂ) • uz a) * G = G * frameU (a 0) (a 1) (a 2) := by
    have e2 : G * frameU (a 0) (a 1) (a 2) =
        (G₀ * frameU (a 0) (a 1) (a 2)).submatrix (threeEquiv a) id := by rw [hG]; rfl
    rw [uz_eq, hsub, e2, frameU]
    simp only [G₀]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_sub]
    simp only [← mul_kronecker_mul, f4, f4', f5, Matrix.one_mul, Matrix.mul_one]
  have hwt : ∀ t, wtOf t = (M : ℂ) / 2 ↔ t.1.1.2 + a 2 - 2 * (t.2 : ℕ) = M := by
    intro t
    constructor
    · intro h
      have : ((t.1.1.2 : ℂ) + a 2 - 2 * (t.2 : ℕ)) = M := by
        simp only [wtOf, spinWeight] at h; linear_combination 2 * h
      exact_mod_cast this
    · intro h
      simp only [wtOf, spinWeight]
      rw [← h]; push_cast; ring
  let ι := siteIdx (a 0) (a 1) (a 2) M
  have hι : ∀ p, (ι p).1.1.2 + a 2 - 2 * ((ι p).2 : ℕ) = M := by
    intro p
    have := siteIdx_val _ _ _ M p
    change -p.1.2 + (a 2 : ℤ) - 2 * ((siteIdx (a 0) (a 1) (a 2) M p).2 : ℕ) = M
    omega
  -- a sum over the states of weight `M / 2`
  have hsum : ∀ f : pairSite (a 0) (a 1) × Fin (a 2 + 1) → ℂ,
      (∀ t, t.1.1.2 + a 2 - 2 * (t.2 : ℕ) ≠ M → f t = 0) → ∑ t, f t = ∑ p, f (ι p) := by
    intro f hf
    refine (Fintype.sum_of_injective ι (siteIdx_inj _ _ _ M) (fun p => f (ι p)) f (fun t ht => ?_)
      fun _ => rfl).symm
    refine hf t fun h => ht ?_
    exact siteIdx_surj _ _ _ M hbc t h
  let E : Matrix (SpinIndex a) (raySite (a 0) (a 1) (a 2) M) ℂ := of fun x p =>
    G x (ι p) * zeta p.1.2
  have hEmul : ∀ (B : Matrix (SpinIndex a) (SpinIndex a) ℂ) x p,
      (B * E) x p = (B * G) x (ι p) * zeta p.1.2 := by
    intro B x p
    rw [mul_apply, mul_apply, sum_mul]
    exact sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
  refine ⟨E, ?_, ?_, fun φ hφ => ?_, ?_⟩
  · ext p q
    have h1 : (Eᴴ * E) p q = star (zeta p.1.2) * (Gᴴ * G) (ι p) (ι q) * zeta q.1.2 := by
      rw [mul_apply, mul_apply, mul_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [conjTranspose_apply, conjTranspose_apply]
      simp only [E, of_apply, star_mul]
      ring
    rw [h1, g1, one_apply, one_apply]
    by_cases h : p = q
    · subst h; simpa using zeta_norm p.1.2
    · rw [ite_eq_right h, ite_eq_right fun h' => h (siteIdx_inj _ _ _ M h')]; simp
  · ext x p
    rw [hEmul, gZ, mul_diagonal, (hwt _).2 (hι p), Matrix.smul_apply, smul_eq_mul]
    simp only [E, of_apply]; ring
  · obtain ⟨u, hu⟩ : ∃ u, u = Gᴴ *ᵥ φ := ⟨_, rfl⟩
    have hφu : φ = G *ᵥ u := by rw [hu, mulVec_mulVec, g2, one_mulVec]
    have h0 : ∀ t, t.1.1.2 + a 2 - 2 * (t.2 : ℕ) ≠ M → u t = 0 := by
      intro t ht
      have h1 : diagonal wtOf *ᵥ u = ((M : ℂ) / 2) • u := by
        have : Gᴴ *ᵥ (totZ a *ᵥ φ) = diagonal wtOf *ᵥ u := by
          have h3 : totZ a *ᵥ (G *ᵥ u) = G *ᵥ (diagonal wtOf *ᵥ u) := by
            rw [mulVec_mulVec, gZ, ← mulVec_mulVec]
          rw [hφu, h3, mulVec_mulVec, g1, one_mulVec]
        rw [← this, hφ, mulVec_smul, hu]
      have h2 := congrFun h1 t
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_left fun h => ht ((hwt t).1 (sub_eq_zero.1 h))
    refine ⟨fun p => star (zeta p.1.2) * u (ι p), ?_⟩
    ext x
    conv_lhs => rw [hφu]
    change ∑ t, G x t * u t = ∑ p, G x (ι p) * zeta p.1.2 * (star (zeta p.1.2) * u (ι p))
    rw [hsum _ fun t ht => by rw [h0 t ht, mul_zero]]
    refine sum_congr rfl fun p _ => ?_
    linear_combination (-(G x (ι p) * u (ι p))) * zeta_norm p.1.2
  · ext x p
    rw [hEmul, gU, mul_apply, sum_mul, mul_apply, hsum _ fun t ht => ?_]
    · refine sum_congr rfl fun q _ => ?_
      rw [map_apply, ← frameU_site]
      simp only [E, of_apply]
      linear_combination (-(G x (ι q) * frameU (a 0) (a 1) (a 2) (ι q) (ι p) * zeta p.1.2)) *
        zeta_norm q.1.2
    · have : frameU (a 0) (a 1) (a 2) t (ι p) = 0 := by
        by_contra h
        have h1 := frameU_weight _ _ _ _ _ h
        have h2 := hι p
        omega
      rw [this]; simp

/-- The same with the three spins as variables. -/
theorem exists_ray_matrix' (b c a : ℕ) (M : ℤ) (hbc : (b + c) % 2 = 0) :
    ∃ E : Matrix (SpinIndex ![b, c, a]) (raySite b c a M) ℂ, Eᴴ * E = 1 ∧
      totZ ![b, c, a] * E = ((M : ℂ) / 2) • E ∧
      (∀ φ, totZ ![b, c, a] *ᵥ φ = ((M : ℂ) / 2) • φ → ∃ w, φ = E *ᵥ w) ∧
      ((2 : ℂ) • uz ![b, c, a]) * E = E * (rayMatrix b c a M).map (fun x : ℝ => (x : ℂ)) :=
  exists_ray_matrix ![b, c, a] M hbc

end ThreeSpin
