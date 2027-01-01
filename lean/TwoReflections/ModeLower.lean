/-
"Two Reflections at Fixed Common Spin", the quasi-mode: a lower bound of its norm from two blocks of rows on the diagonal `n = 0`.
-/
import TwoReflections.ModeTotal

namespace TwoReflections.Mode

open Finset Real VolumeGap PhaseRule

/-- Two rows whose phases differ by an angle: the waves are not both small. -/
lemma two_rows {p y₁ y₂ : ℝ} {ρ : ℂ} (h1 : 0 < y₁) (h2 : 0 < y₂) (ha : π / 10 ≤ p * Real.log (y₂ / y₁)) (hb : p * Real.log (y₂ / y₁) ≤ π / 2) :
    2 / 5 ≤ ‖ρ * (y₁ : ℂ) ^ (-(p * Complex.I)) - (y₁ : ℂ) ^ (p * Complex.I)‖ + ‖ρ * (y₂ : ℂ) ^ (-(p * Complex.I)) - (y₂ : ℂ) ^ (p * Complex.I)‖ := by
  have hn : ∀ y : ℝ, 0 < y → ‖ρ * (y : ℂ) ^ (-(p * Complex.I)) - (y : ℂ) ^ (p * Complex.I)‖ = ‖ρ - Complex.exp (2 * (p * Real.log y) * Complex.I)‖ := fun y hy => by
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have h3 : (y : ℂ) ^ (-(p * Complex.I)) * (y : ℂ) ^ (p * Complex.I) = 1 := by rw [← Complex.cpow_add _ _ hyC, neg_add_cancel, Complex.cpow_zero]
    have h4 : (y : ℂ) ^ (p * Complex.I) * (y : ℂ) ^ (p * Complex.I) = Complex.exp (2 * (p * Real.log y) * Complex.I) := by
      rw [← Complex.cpow_add _ _ hyC, Complex.cpow_def_of_ne_zero hyC, ← Complex.ofReal_log hy.le]
      congr 1; ring
    rw [← h4, ← mul_one ‖_ - (y : ℂ) ^ (p * Complex.I)‖, ← (norm_pow_I hy p).1, ← norm_mul, sub_mul, mul_assoc, h3, mul_one]
  rw [hn _ h1, hn _ h2, Real.log_div h2.ne' h1.ne'] at *
  have h5 : ‖Complex.exp (2 * (p * Real.log y₂) * Complex.I) - Complex.exp (2 * (p * Real.log y₁) * Complex.I)‖ = 2 * Real.sin (p * (Real.log y₂ - Real.log y₁)) := by
    have e : Complex.exp (2 * (p * Real.log y₂) * Complex.I) - Complex.exp (2 * (p * Real.log y₁) * Complex.I) =
        Complex.exp ((2 * (p * Real.log y₁) : ℝ) * Complex.I) * (Complex.exp (Complex.I * (2 * (p * (Real.log y₂ - Real.log y₁)) : ℝ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      push_cast
      congr 2; ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero, Real.norm_of_nonneg]
    exact mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have h6 := Real.mul_le_sin (by linarith [Real.pi_pos]) hb
  have h7 : 1 / 5 ≤ 2 / π * (p * (Real.log y₂ - Real.log y₁)) := by
    calc (1 : ℝ) / 5 = 2 / π * (π / 10) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
  have h8 := norm_sub_le (ρ - Complex.exp (2 * (p * Real.log y₁) * Complex.I)) (ρ - Complex.exp (2 * (p * Real.log y₂) * Complex.I))
  rw [sub_sub_sub_cancel_left, h5] at h8
  linarith

section

variable {S a dn R x y z w : ℕ} {lam : ℤ} {g : Left.Fun}

/-- The sites on the diagonal `n = 0`. -/
lemma site_zero (hpar : dn % 2 = S % 2) (hp : HalfStrip.HasPattern a dn lam x y z w) {M D : ℝ} (P : Pat S lam x y z w M D) {i : ℕ} (h1 : a + dn ≤ i)
    (h2 : (i : ℝ) + 3 * D ≤ M) : ((2 * i, 2 * i + S) : ℤ × ℤ) ∈ gridSite S x y z w ∧ dia S (2 * i, 2 * i + S) = 0 ∧ row (2 * i, 2 * i + S) = i + S / 4 + 1 / 2 := by
  have h3 := abs_le.1 P.left
  have h4 := abs_le.1 P.right
  have h5 := P.spin
  have h6 := P.one
  have h7 : 2 * i ≤ x + y := by
    have : (2 * i : ℝ) ≤ x + y := by linarith
    exact_mod_cast this
  have h8 : 2 * i + S ≤ z + w := by
    have : (2 * i + S : ℝ) ≤ z + w := by linarith
    exact_mod_cast this
  obtain ⟨p1, p2, -⟩ := hp
  rw [abs_eq (by omega)] at p1 p2
  refine ⟨?_, by unfold dia; dsimp only; omega, by unfold row; push_cast; ring⟩
  rw [mem_gridSite]
  dsimp only
  omega

/-- One block of rows. -/
lemma block (hpar : dn % 2 = S % 2) (hp : HalfStrip.HasPattern a dn lam x y z w) {M D : ℝ} (P : Pat S lam x y z w M D) {A : ℕ} (h1 : a + dn + S + 2 ≤ A)
    (h2 : 2 * (A : ℝ) + 3 * D ≤ M) {f : ℕ → ℝ → ℂ} (hf : ∀ N : ℝ, A ≤ N → N ≤ 3 * A → 1 / 10 ≤ ‖f 1 N‖) :
    1 / 300 ≤ ∑ q : gridSite S x y z w, ‖vec S f q‖ ^ 2 := by
  have hA : 0 < A := by omega
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hSA : (S : ℝ) + 2 ≤ A := by exact_mod_cast (by omega : S + 2 ≤ A)
  rw [sum_coe_sort (gridSite S x y z w) fun q => ‖vec S f q‖ ^ 2]
  have hs : ∀ i ∈ Ico A (2 * A), ((2 * i, 2 * i + S) : ℤ × ℤ) ∈ gridSite S x y z w ∧ dia S (2 * i, 2 * i + S) = 0 ∧ row (2 * i, 2 * i + S) = i + S / 4 + 1 / 2 :=
    fun i hi => site_zero hpar hp P (by have := (mem_Ico.1 hi).1; omega) (by
      have : (i : ℝ) ≤ 2 * A := by exact_mod_cast (mem_Ico.1 hi).2.le
      linarith)
  have hinj : Set.InjOn (fun i : ℕ => ((2 * i, 2 * i + S) : ℤ × ℤ)) (Ico A (2 * A) : Finset ℕ) := fun i _ j _ h => by
    simp only [Prod.mk.injEq] at h; omega
  calc (1 : ℝ) / 300 = ∑ i ∈ Ico A (2 * A), 1 / 300 * (1 / (A : ℝ)) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * A - A = A by omega]; field_simp
    _ ≤ ∑ i ∈ Ico A (2 * A), ‖vec S f (2 * i, 2 * i + S)‖ ^ 2 := sum_le_sum fun i hi => by
        obtain ⟨-, h4, h5⟩ := hs i hi
        have h6 : (A : ℝ) ≤ i := by exact_mod_cast (mem_Ico.1 hi).1
        have h7 : (i : ℝ) + 1 ≤ 2 * A := by exact_mod_cast (mem_Ico.1 hi).2
        have hSR : (0 : ℝ) ≤ S := Nat.cast_nonneg _
        unfold vec
        rw [h4, h5, norm_mul, norm_mul, norm_I_zpow, one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, wt_zero S (by positivity)]
        have h8 := hf (i + S / 4 + 1 / 2) (by linarith) (by linarith)
        have h9 := pow_le_pow_left₀ (by norm_num) h8 2
        have h10 : 1 / (3 * (A : ℝ)) ≤ 1 / (i + S / 4 + 1 / 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
        calc _ = 1 / (3 * (A : ℝ)) * (1 / 10) ^ 2 := by field_simp; norm_num
          _ ≤ _ := mul_le_mul h10 h9 (by positivity) (by positivity)
    _ = ∑ q ∈ (Ico A (2 * A)).image fun i : ℕ => ((2 * i, 2 * i + S) : ℤ × ℤ), ‖vec S f q‖ ^ 2 := by rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun q hq => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
        exact (hs i hi).1) fun _ _ _ => sq_nonneg _

lemma profile_zero (S R : ℕ) : Left.profile S R 0 = 1 := by
  simp [Left.profile, Polynomial.coeff_zero_eq_eval_zero]

/-- The amplitude on the diagonal `n = 0` from the row `2 √M`. -/
lemma amp_zero {F K p M N : ℝ} {b b' b'' : ℕ → ℝ → ℂ} (E : Ends S a dn R lam p M F K g b b' b'') (hM : 0 < M) (h1 : 2 * √M ≤ N) (h2 : N < M) :
    ‖Right.reflRight S lam R p * ((N / M : ℝ) : ℂ) ^ (-(p * Complex.I)) - ((N / M : ℝ) : ℂ) ^ (p * Complex.I)‖ - K * √(N / M) ≤ ‖modeAmp S a dn R lam p M g b 1 N‖ := by
  have hs : 0 < √M := sqrt_pos.2 hM
  have hN0 : 0 < N := by linarith
  have hy0 : 0 < N / M := by positivity
  have hy1 : N / M < 1 := (div_lt_one hM).2 h2
  have hK : 0 ≤ K := (norm_nonneg _).trans (E.whole.bound 0 0 le_rfl)
  have e : modeAmp S a dn R lam p M g b 1 N = b 1 (arc (N / M)) := by
    unfold modeAmp mixAmp rightAmp
    rw [chi_zero hs h1]; push_cast; ring
  have h3 := E.waveR 0 (Nat.zero_le _) _ (arc_pos hy0 hy1)
  rw [profile_zero, cosh_arc hy0 hy1.le, one_div_one_div] at h3
  have h4 := mul_le_mul_of_nonneg_left (exp_arc hy0 hy1.le) hK
  rw [e]
  set u := Right.reflRight S lam R p * ((N / M : ℝ) : ℂ) ^ (-(p * Complex.I)) - ((N / M : ℝ) : ℂ) ^ (p * Complex.I) with hu
  have h5 : b (0 + 1) (arc (N / M)) - ((1 : ℤ) : ℂ) * (Right.reflRight S lam R p * ((N / M : ℝ) : ℂ) ^ (-(p * Complex.I)) +
      (-1) ^ (0 + 1) * ((N / M : ℝ) : ℂ) ^ (p * Complex.I)) = b 1 (arc (N / M)) - u := by rw [hu]; push_cast; ring
  rw [h5] at h3
  have h6 := norm_sub_norm_le u (u - b 1 (arc (N / M)))
  rw [sub_sub_cancel, norm_sub_rev u (b 1 _)] at h6
  linarith

/-- **The norm of the quasi-mode is bounded below.** -/
theorem mode_lower (hpar : dn % 2 = S % 2) (hp : HalfStrip.HasPattern a dn lam x y z w) {M D : ℝ} (P : Pat S lam x y z w M D) {F K p : ℝ} {b b' b'' : ℕ → ℝ → ℂ}
    (E : Ends S a dn R lam p M F K g b b' b'') {A₁ A₂ : ℕ} (h1 : a + dn + S + 2 ≤ A₁) (h2 : a + dn + S + 2 ≤ A₂) (h3 : 2 * √M ≤ A₁) (h4 : 2 * √M ≤ A₂)
    (h5 : 3 * (A₁ : ℝ) + 3 * D ≤ M) (h6 : 3 * (A₂ : ℝ) + 3 * D ≤ M) (h7 : K * √(3 * A₁ / M) ≤ 1 / 10) (h8 : K * √(3 * A₂ / M) ≤ 1 / 10)
    (hang : ∀ N₁ N₂ : ℝ, A₁ ≤ N₁ → N₁ ≤ 3 * A₁ → A₂ ≤ N₂ → N₂ ≤ 3 * A₂ → π / 10 ≤ p * Real.log (N₂ / N₁) ∧ p * Real.log (N₂ / N₁) ≤ π / 2) :
    1 / 300 ≤ ∑ q : gridSite S x y z w, ‖mode S a dn R lam p M g b q‖ ^ 2 := by
  have hD := P.one
  have c1 : (2 : ℝ) ≤ A₁ := by exact_mod_cast (by omega : 2 ≤ A₁)
  have c2 : (2 : ℝ) ≤ A₂ := by exact_mod_cast (by omega : 2 ≤ A₂)
  have hM : 0 < M := by linarith
  have hK : 0 ≤ K := (norm_nonneg _).trans (E.whole.bound 0 0 le_rfl)
  by_cases h : ∀ N : ℝ, A₁ ≤ N → N ≤ 3 * A₁ → 1 / 10 ≤ ‖modeAmp S a dn R lam p M g b 1 N‖
  · exact block hpar hp P h1 (by linarith) h
  push Not at h
  obtain ⟨N₁, g1, g2, g3⟩ := h
  refine block hpar hp P h2 (by linarith) fun N₂ g4 g5 => ?_
  obtain ⟨a1, a2⟩ := hang N₁ N₂ g1 g2 g4 g5
  have b1 := amp_zero E hM (h3.trans g1) (by linarith)
  have b2 := amp_zero E hM (h4.trans g4) (by linarith)
  have b3 : K * √(N₁ / M) ≤ 1 / 10 := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (div_le_div_of_nonneg_right g2 hM.le)) hK).trans h7
  have b4 : K * √(N₂ / M) ≤ 1 / 10 := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (div_le_div_of_nonneg_right g5 hM.le)) hK).trans h8
  have n1 : 0 < N₁ := by linarith
  have n2 : 0 < N₂ := by linarith
  have e : N₂ / M / (N₁ / M) = N₂ / N₁ := by field_simp
  have b5 := two_rows (p := p) (y₁ := N₁ / M) (y₂ := N₂ / M) (ρ := Right.reflRight S lam R p) (by positivity) (by positivity) (by rw [e]; exact a1) (by rw [e]; exact a2)
  linarith

end

end TwoReflections.Mode
