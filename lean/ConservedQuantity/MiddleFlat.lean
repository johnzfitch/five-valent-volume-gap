/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.3: in the basis of Proposition 4.1 the explicit wave of a level is the wave of `MiddlePair.lean`
(`flat_wave`), and the operators of the grid act on vectors as before.
-/
import ConservedQuantity.MiddleRead
import ConservedQuantity.LinksGauge

namespace ConservedQuantity.Middle

open Set VolumeGap HalfStrip TwoReflections.Mode Finset

/-- The coefficient of the incoming wave. -/
noncomputable def alphaW (S R₁ : ℕ) (lam : ℤ) (p M : ℝ) : ℂ := TwoReflections.Right.reflRight S lam R₁ p * ph (-p) (Real.log M)

/-- The coefficient of the outgoing wave. -/
noncomputable def betaW (p M : ℝ) : ℂ := -ph p (Real.log M)

theorem cpow_ph {N M : ℝ} (hN : 0 < N) (hM : 0 < M) (p : ℝ) : ((N / M : ℝ) : ℂ) ^ (-(p * Complex.I)) = ph p (Real.log N) * ph (-p) (Real.log M) ∧
    ((N / M : ℝ) : ℂ) ^ (p * Complex.I) = ph (-p) (Real.log N) * ph p (Real.log M) := by
  have h : 0 < N / M := by positivity
  have h1 : ((N / M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
  constructor
  all_goals
    rw [Complex.cpow_def_of_ne_zero h1, ← Complex.ofReal_log h.le, Real.log_div hN.ne' hM.ne']
    unfold ph
    rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem flat_wave {S x y z w : ℕ} (hS : 0 < S) (R₁ : ℕ) (lam : ℤ) (p : ℝ) {M : ℝ} (hM : 0 < M) {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) :
    star (chi S q) * flat S R₁ lam p M q = wave S R₁ p (alphaW S R₁ lam p M) (betaW p M) q := by
  have hN : 0 < nu q := by linarith [site_pos hS hq]
  obtain ⟨h1, h2, -, -, -, -, h3, -⟩ := site_facts hS hq
  have e1 : flat S R₁ lam p M q = chi S q * ((wt S (dia S q) (row q) : ℂ) * midAmp S R₁ lam p M (dia S q) (row q)) := by
    unfold flat chi
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc]
  rw [e1, ← mul_assoc, chi_unit, one_mul]
  obtain ⟨c1, c2⟩ := cpow_ph hN hM p
  unfold midAmp wave alphaW betaW
  rw [← nu_row, c1, c2, site_col hS hq, site_col hS hq]
  have e2 : (wt S (dia S q) (nu q) : ℂ) = ((nu q ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * (((√(S.choose (dia S q)))⁻¹ : ℝ) : ℂ) := by
    unfold wt; rw [Real.rpow_neg hN.le, ← Real.sqrt_eq_rpow, Complex.ofReal_mul]
  rw [e2]
  unfold colN
  push_cast; ring

theorem wave_conj {S x y z w : ℕ} (hS : 0 < S) (R₁ : ℕ) (p : ℝ) (α β : ℂ) {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) :
    (starRingEnd ℂ) (wave S R₁ p α β q) = wave S R₁ (-p) ((starRingEnd ℂ) α) ((starRingEnd ℂ) β) q := by
  unfold wave
  rw [site_col hS hq, site_col hS hq]
  simp only [map_mul, map_add, Complex.conj_ofReal, ph_conj]

theorem act_conj {S x y z w : ℕ} (F : ℤ × ℤ → ℂ) (q : gridSite S x y z w) : act S x y z w (fun q => (starRingEnd ℂ) (F q)) q = (starRingEnd ℂ) (act S x y z w F q) := by
  unfold act; simp only [map_add, map_mul, map_sub, map_sum, Complex.conj_ofReal]

theorem norm_alphaW (S R₁ : ℕ) (lam : ℤ) {p : ℝ} (hp : 0 < p) (M : ℝ) : ‖alphaW S R₁ lam p M‖ = 1 := by
  unfold alphaW; rw [norm_mul, norm_ph, mul_one, norm_reflRight _ _ _ hp]

theorem norm_betaW (p M : ℝ) : ‖betaW p M‖ = 1 := by unfold betaW; rw [norm_neg, norm_ph]

end ConservedQuantity.Middle
