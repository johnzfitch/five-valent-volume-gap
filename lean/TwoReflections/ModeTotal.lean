/-
"Two Reflections at Fixed Common Spin", the quasi-mode: the residual of the joined vector on the whole grid.
-/
import TwoReflections.ModeSite

namespace TwoReflections.Mode

open Finset Real VolumeGap PhaseRule

section

variable {S a dn R x y z w : ℕ} {lam : ℤ} {g : Left.Fun}

lemma wt_sq_le {S n : ℕ} (hn : n ≤ S) {N : ℝ} (hN : 0 < N) : wt S n N ^ 2 ≤ 1 / N := by
  have h1 : (1 : ℝ) ≤ S.choose n := by exact_mod_cast Nat.choose_pos hn
  unfold wt
  rw [mul_pow, inv_pow, inv_pow, sq_sqrt hN.le, sq_sqrt (by linarith), one_div]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h1)

lemma wt_nonneg (S n : ℕ) (N : ℝ) : 0 ≤ wt S n N := by unfold wt; positivity

lemma wt_zero (S : ℕ) {N : ℝ} (hN : 0 < N) : wt S 0 N ^ 2 = 1 / N := by
  unfold wt
  rw [Nat.choose_zero_right, Nat.cast_one, sqrt_one, inv_one, mul_one, inv_pow, sq_sqrt hN.le, one_div]

lemma norm_I_zpow (n : ℤ) : ‖Complex.I ^ n‖ = 1 := by rw [norm_zpow, Complex.norm_I, one_zpow]

/-- The quasi-mode on the grid. -/
noncomputable def mode (S a dn R : ℕ) (lam : ℤ) (p M : ℝ) (g : Left.Fun) (b : ℕ → ℝ → ℂ) : ℤ × ℤ → ℂ := vec S (modeAmp S a dn R lam p M g b)

lemma mode_zero {F K p M : ℝ} {b b' b'' : ℕ → ℝ → ℂ} (E : Ends S a dn R lam p M F K g b b' b'') (N : ℝ) : modeAmp S a dn R lam p M g b 0 N = 0 := by
  unfold modeAmp mixAmp rightAmp
  rw [leftAmp_zero, (E.whole.zero _).1]; ring

lemma mode_top {F K p M : ℝ} {b b' b'' : ℕ → ℝ → ℂ} (E : Ends S a dn R lam p M F K g b b' b'') (N : ℝ) : modeAmp S a dn R lam p M g b (S + 2) N = 0 := by
  unfold modeAmp mixAmp rightAmp
  rw [leftAmp_top, (E.whole.top (S + 1) (by omega) _).1]; ring

/-- **The residual on the grid.** -/
theorem total_residual (hpar : dn % 2 = S % 2) (hS : 0 < S) (hRS : R ≤ S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M : ℕ} {D : ℝ}
    (P : Pat S lam x y z w M D) {p F K : ℝ} {b b' b'' : ℕ → ℝ → ℂ} (hp0 : p ∈ Set.Ioc (0 : ℝ) 1) (hM : 160 * D ^ 2 ≤ M)
    (hM2 : 8 * D + 2 * (a + dn + S + 3) ≤ √M) (E : Ends S a dn R lam p M F K g b b' b'') :
    ∑ q : gridSite S x y z w, ‖∑ q' : gridSite S x y z w, (gridMatrix 2 2 S x y z w q q' : ℂ) * mode S a dn R lam p M g b q' -
        ((2 * M * (R * p) : ℝ) : ℂ) * mode S a dn R lam p M g b q‖ ^ 2 ≤
      (2 * M) ^ 2 * (resC S D F K * ((S + 1) * (13 + 32 * zz)) * (1 / √M)) := by
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ P.one
  have hM0 : (0 : ℝ) < M := by linarith
  have hM1 : 1 ≤ M := by exact_mod_cast hM0
  have hK : 0 ≤ K := (norm_nonneg _).trans (E.whole.bound 0 0 le_rfl)
  have hres : 0 ≤ resC S D F K := by unfold resC; positivity
  have key : ∀ q : gridSite S x y z w, ‖∑ q' : gridSite S x y z w, (gridMatrix 2 2 S x y z w q q' : ℂ) * mode S a dn R lam p M g b q' -
        ((2 * M * (R * p) : ℝ) : ℂ) * mode S a dn R lam p M g b q‖ ^ 2 ≤
      (2 * M) ^ 2 * (resC S D F K * ((if row q ≤ 3 * √M then 1 / (M : ℝ) else 0) + 1 / √M * (1 / row q ^ 2 + 1 / (|(M : ℝ) - row q| + 1) ^ 2))) := fun q => by
    obtain ⟨-, hdS, -, -, -, -, -, hr⟩ := site_facts hS q.2
    have h1 := site_residual hpar hS hRS hp P hp0 hM hM2 E q.2
    unfold mode
    rw [grid_vec hS (mode_zero E) (mode_top E)]
    unfold vec
    set f := modeAmp S a dn R lam p M g b
    have e : Complex.I ^ ((q.1.1 + q.1.2 - S) / 2) * (wt S (dia S q) (row q) : ℂ) * (2 * row q : ℝ) * Complex.I * star S x y z w f q -
        ((2 * M * (R * p) : ℝ) : ℂ) * (Complex.I ^ ((q.1.1 + q.1.2 - S) / 2) * (wt S (dia S q) (row q) : ℂ) * f (dia S q + 1) (row q)) =
        Complex.I ^ ((q.1.1 + q.1.2 - S) / 2) * ((wt S (dia S q) (row q) * (2 * M) : ℝ) : ℂ) *
          (Complex.I * ((row q / M : ℝ) • star S x y z w f q) - (R * p : ℝ) * f (dia S q + 1) (row q)) := by
      have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
      rw [Complex.real_smul]
      push_cast
      field_simp
    rw [e, norm_mul, norm_mul, norm_I_zpow, one_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (wt_nonneg _ _ _) (by positivity)), mul_pow, mul_pow]
    have h2 := wt_sq_le hdS (N := row q) (by linarith)
    calc _ = (2 * M) ^ 2 * (wt S (dia S q) (row q) ^ 2 * ‖Complex.I * ((row q / M : ℝ) • star S x y z w f q) - (R * p : ℝ) * f (dia S q + 1) (row q)‖ ^ 2) := by ring
      _ ≤ (2 * M) ^ 2 * (1 / row q * ‖Complex.I * ((row q / M : ℝ) • star S x y z w f q) - (R * p : ℝ) * f (dia S q + 1) (row q)‖ ^ 2) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  refine (sum_le_sum fun q _ => key q).trans ?_
  rw [← mul_sum, ← mul_sum, mul_assoc (resC S D F K)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hres) (by positivity)
  rw [sum_coe_sort (gridSite S x y z w) fun q => ((if row q ≤ 3 * √M then 1 / (M : ℝ) else 0) + 1 / √M * (1 / row q ^ 2 + 1 / (|(M : ℝ) - row q| + 1) ^ 2))]
  exact sum_error hS hM1

end

end TwoReflections.Mode
