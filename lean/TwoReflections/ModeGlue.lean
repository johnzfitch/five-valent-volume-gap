/-
"Two Reflections at Fixed Common Spin", the quasi-mode: the two solutions joined by a cutoff, and the residual of the vector on the grid.
-/
import TwoReflections.ModeMatch

namespace TwoReflections.Mode

open Set Real VolumeGap PhaseRule

/-- The cutoff: one up to the row `√M`, zero from the row `2 √M`. -/
noncomputable def chi (M N : ℝ) : ℝ := max 0 (min 1 (2 - N / √M))

lemma chi_mem (M N : ℝ) : 0 ≤ chi M N ∧ chi M N ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma chi_one {M N : ℝ} (hM : 0 < √M) (h : N ≤ √M) : chi M N = 1 := by
  have : N / √M ≤ 1 := (div_le_one hM).2 h
  rw [chi, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma chi_zero {M N : ℝ} (hM : 0 < √M) (h : 2 * √M ≤ N) : chi M N = 0 := by
  have : 2 ≤ N / √M := (le_div_iff₀ hM).2 h
  rw [chi, max_eq_left ((min_le_right _ _).trans (by linarith))]

lemma chi_sub (M N N' : ℝ) (hM : 0 < √M) : |chi M N' - chi M N| ≤ |N' - N| / √M := by
  unfold chi
  refine (abs_max_sub_max_le_max (0 : ℝ) (min 1 (2 - N' / √M)) 0 (min 1 (2 - N / √M))).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max (1 : ℝ) (2 - N' / √M) 1 (2 - N / √M)).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), show 2 - N' / √M - (2 - N / √M) = -((N' - N) / √M) by ring, abs_neg, abs_div, abs_of_pos hM]

/-- The joined amplitudes. -/
noncomputable def mixAmp (M : ℝ) (κ : ℂ) (f f' : ℕ → ℝ → ℂ) (j : ℕ) (N : ℝ) : ℂ :=
  ((chi M N : ℝ) : ℂ) * (κ * f j N) + ((1 - chi M N : ℝ) : ℂ) * f' j N

section

variable {S a dn R x y z w : ℕ} {lam : ℤ} {g : Left.Fun}

/-- One term of the commutator with the cutoff. -/
lemma cut_term {M N N' Δ s : ℝ} {d : ℂ} (hM : 16 ≤ M) (hN : 0 < N) (hNN : |N' - N| ≤ 1 / 2) (hs0 : 0 ≤ s) (hs : s ≤ 4 * M)
    (hd : √M / 2 ≤ N' → N' ≤ 3 * √M → ‖d‖ ≤ Δ) (hΔ : 0 ≤ Δ) :
    ‖(N / M : ℝ) • (s • (((chi M N' - chi M N : ℝ) : ℂ) * d))‖ ≤ if √M / 2 ≤ N ∧ N ≤ 3 * √M then 8 * Δ else 0 := by
  have hM0 : 0 < M := by linarith
  have hsM : 4 ≤ √M := le_sqrt_of_sq_le (by linarith)
  have hs1 : 0 < √M := by linarith
  have hss : √M * √M = M := mul_self_sqrt hM0.le
  obtain ⟨a1, a2⟩ := abs_le.1 hNN
  by_cases h1 : N < √M - 1 / 2
  · rw [chi_one hs1 (by linarith : N ≤ √M), chi_one hs1 (by linarith : N' ≤ √M)]
    simp only [sub_self, Complex.ofReal_zero, zero_mul, smul_zero, norm_zero]
    split_ifs <;> positivity
  by_cases h2 : 2 * √M + 1 / 2 < N
  · rw [chi_zero hs1 (by linarith : 2 * √M ≤ N), chi_zero hs1 (by linarith : 2 * √M ≤ N')]
    simp only [sub_self, Complex.ofReal_zero, zero_mul, smul_zero, norm_zero]
    split_ifs <;> positivity
  push Not at h1 h2
  rw [ite_eq_left ⟨by linarith, by linarith⟩, norm_smul, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hs0,
    Real.norm_eq_abs]
  have h3 : |chi M N' - chi M N| ≤ 1 / 2 / √M := (chi_sub M N N' hs1).trans (div_le_div_of_nonneg_right hNN hs1.le)
  have h4 : N ≤ 4 * √M := by linarith
  calc _ ≤ 4 * √M / M * (4 * M * (1 / 2 / √M * Δ)) := by
        refine mul_le_mul (div_le_div_of_nonneg_right h4 hM0.le) (mul_le_mul hs (mul_le_mul h3 (hd (by linarith) (by linarith)) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by field_simp; ring

/-- The equation of the joined amplitudes: the two residuals and the commutator. -/
lemma star_mix (M : ℝ) (κ : ℂ) (f f' : ℕ → ℝ → ℂ) (q : ℤ × ℤ) (c : ℝ) :
    Complex.I * ((c : ℝ) • star S x y z w (mixAmp M κ f f') q) =
      ((chi M (row q) : ℝ) : ℂ) * (κ * (Complex.I * (c • star S x y z w f q))) + ((1 - chi M (row q) : ℝ) : ℂ) * (Complex.I * (c • star S x y z w f' q)) +
      Complex.I * (((dia S q : ℂ) + 1) * (c • ((sd (((x : ℝ) + y) / 2 + 1) (q.1 / 2 + 1) * om (((x : ℝ) - y) / 2) (q.1 / 2 + 1) (S / 2) (2 * row q)) •
            (((chi M (row q + 1 / 2) - chi M (row q) : ℝ) : ℂ) * (κ * f (dia S q + 2) (row q + 1 / 2) - f' (dia S q + 2) (row q + 1 / 2)))) -
          c • ((sd (((z : ℝ) + w) / 2 + 1) (q.2 / 2) * om (((z : ℝ) - w) / 2) (q.2 / 2) (S / 2) (2 * row q - 1)) •
            (((chi M (row q - 1 / 2) - chi M (row q) : ℝ) : ℂ) * (κ * f (dia S q + 2) (row q - 1 / 2) - f' (dia S q + 2) (row q - 1 / 2))))) -
        ((S : ℂ) - dia S q + 1) * (c • ((sd (((x : ℝ) + y) / 2 + 1) (q.1 / 2) * om (((x : ℝ) - y) / 2) (q.1 / 2) (S / 2) (2 * row q - 1)) •
            (((chi M (row q - 1 / 2) - chi M (row q) : ℝ) : ℂ) * (κ * f (dia S q) (row q - 1 / 2) - f' (dia S q) (row q - 1 / 2)))) -
          c • ((sd (((z : ℝ) + w) / 2 + 1) (q.2 / 2 + 1) * om (((z : ℝ) - w) / 2) (q.2 / 2 + 1) (S / 2) (2 * row q)) •
            (((chi M (row q + 1 / 2) - chi M (row q) : ℝ) : ℂ) * (κ * f (dia S q) (row q + 1 / 2) - f' (dia S q) (row q + 1 / 2)))))) := by
  unfold star mixAmp
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The data of a record at a root of the phase rule: the two solutions with their waves. -/
structure Ends (S a dn R : ℕ) (lam : ℤ) (p M F K : ℝ) (g : Left.Fun) (b b' b'' : ℕ → ℝ → ℂ) : Prop where
  Fpos : 0 ≤ F
  whole : GlueNeeds.IsWhole S lam R p K b b' b''
  waveR : ∀ n ≤ S, ∀ t > 0, ‖b (n + 1) t - Left.profile S R n * (Right.reflRight S lam R p * ((1 / Real.cosh t : ℝ) : ℂ) ^ (-(p * Complex.I)) +
        (-1) ^ (n + 1) * ((1 / Real.cosh t : ℝ) : ℂ) ^ (p * Complex.I))‖ ≤ K * Real.exp (-t / 2)
  left : Left.IsLeft S (-a) dn R (p * Complex.I) g
  bound : ∀ i k, Left.OnGrid S (-a) dn i k → ‖lat S a dn g i k‖ ≤ F
  waveS : ∀ i k, Left.OnGrid S (-a) dn i k → ‖lat S a dn g i k - waveL S a dn R p (Left.diag S i k) (Left.rowN S i k)‖ ≤ F * Left.rowN S i k ^ (-(3 / 4) : ℝ)
  waveL : ∀ i k, Left.OnGrid S (-a) dn i k → ‖lat S a dn g i k - waveL S a dn R p (Left.diag S i k) (Left.rowN S i k)‖ ≤ F / √(Left.rowN S i k)
  rule : Left.reflLeft S a dn R p * Right.reflRight S lam R p * (M : ℂ) ^ (p * Complex.I) = (M : ℂ) ^ (-(p * Complex.I))

/-- The factor of the left solution. -/
noncomputable def kap (S R : ℕ) (lam : ℤ) (p M : ℝ) : ℂ := Right.reflRight S lam R p * (M : ℂ) ^ (p * Complex.I)

/-- The amplitudes of the quasi-mode. -/
noncomputable def modeAmp (S a dn R : ℕ) (lam : ℤ) (p M : ℝ) (g : Left.Fun) (b : ℕ → ℝ → ℂ) : ℕ → ℝ → ℂ :=
  mixAmp M (kap S R lam p M) (leftAmp S a dn g) (rightAmp M b)

/-- The constant of the residual. -/
noncomputable def resC (S : ℕ) (D F K : ℝ) : ℝ := 3 * (156 * D * F * (S + 2)) ^ 2 + 6 * (35000 * D ^ 4 * K * (S + 2)) ^ 2 + 6144 * (S + 2) ^ 2 * (F + K) ^ 2

/-- The three parts of the final estimate in real numbers. -/
lemma square_left {M N c e₁ A₁ : ℝ} (hM : 16 ≤ M) (hN0 : 0 < N) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : 0 ≤ e₁) (hc2 : 2 * √M ≤ N → c = 0) (g1 : 0 < c → e₁ ≤ A₁ * (N / M)) :
    1 / N * (c * e₁) ^ 2 ≤ A₁ ^ 2 * (if N ≤ 3 * √M then 1 / M else 0) := by
  have hM0 : 0 < M := by linarith
  have hsM : 4 ≤ √M := le_sqrt_of_sq_le (by linarith)
  have hss : √M * √M = M := mul_self_sqrt hM0.le
  rcases hc0.eq_or_lt with h | h
  · rw [← h]; simp only [zero_mul]; rw [zero_pow two_ne_zero, mul_zero]; split_ifs <;> positivity
  · have hN2 : N < 2 * √M := by by_contra! h4; exact h.ne' (hc2 h4)
    rw [ite_eq_left (by linarith)]
    have h5 : c * e₁ ≤ A₁ * (N / M) := (mul_le_of_le_one_left h1 hc1).trans (g1 h)
    have h6 := pow_le_pow_left₀ (mul_nonneg hc0 h1) h5 2
    have h7 : N ≤ M := by nlinarith
    calc _ ≤ 1 / N * (A₁ * (N / M)) ^ 2 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = A₁ ^ 2 * (N / M * (1 / M)) := by field_simp
      _ ≤ A₁ ^ 2 * (1 * (1 / M)) := by gcongr; exact (div_le_one hM0).2 h7
      _ = _ := by rw [one_mul]

lemma square_right {M N c e₂ A₂ : ℝ} (hM : 16 ≤ M) (hN0 : 0 < N) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h2 : 0 ≤ e₂) (hc3 : N ≤ √M → c = 1) (g2 : c < 1 → e₂ ≤ A₂ * er M N) :
    1 / N * ((1 - c) * e₂) ^ 2 ≤ 2 * A₂ ^ 2 * (1 / √M * (1 / N ^ 2 + 1 / (|M - N| + 1) ^ 2)) := by
  have hsM : 4 ≤ √M := le_sqrt_of_sq_le (by linarith)
  have hs1 : 0 < √M := by linarith
  rcases hc1.eq_or_lt with h | h
  · rw [h]; simp only [sub_self, zero_mul]; rw [zero_pow two_ne_zero, mul_zero]; positivity
  · have hN2 : √M < N := by by_contra! h4; exact h.ne (hc3 h4)
    have h5 : (1 - c) * e₂ ≤ A₂ * er M N := (mul_le_of_le_one_left h2 (by linarith)).trans (g2 h)
    have h6 := pow_le_pow_left₀ (mul_nonneg (by linarith) h2) h5 2
    have h7 : er M N ^ 2 ≤ 2 * (1 / N ^ 2 + 1 / (|M - N| + 1) ^ 2) := by
      unfold er
      rw [← one_div_pow, ← one_div_pow]
      linarith [sq_nonneg (1 / N - 1 / (|M - N| + 1)), show (1 / N + 1 / (|M - N| + 1)) ^ 2 + (1 / N - 1 / (|M - N| + 1)) ^ 2 =
        2 * ((1 / N) ^ 2 + (1 / (|M - N| + 1)) ^ 2) by ring]
    calc _ ≤ 1 / √M * (A₂ * er M N) ^ 2 := mul_le_mul (one_div_le_one_div_of_le hs1 hN2.le) h6 (sq_nonneg _) (by positivity)
      _ = 1 / √M * (A₂ ^ 2 * er M N ^ 2) := by ring
      _ ≤ 1 / √M * (A₂ ^ 2 * (2 * (1 / N ^ 2 + 1 / (|M - N| + 1) ^ 2))) := by gcongr
      _ = _ := by ring

lemma square_cut {M N e₃ s G : ℝ} (hM : 16 ≤ M) (hN0 : 0 < N) (h3 : 0 ≤ e₃) (g3 : e₃ ≤ if √M / 2 ≤ N ∧ N ≤ 3 * √M then s * (16 * (2 * G / √(√M))) else 0) :
    1 / N * e₃ ^ 2 ≤ 2048 * s ^ 2 * G ^ 2 * (if N ≤ 3 * √M then 1 / M else 0) := by
  have hM0 : 0 < M := by linarith
  have hs1 : 0 < √M := sqrt_pos.2 hM0
  have hq1 : 0 < √(√M) := sqrt_pos.2 hs1
  have hss : √M * √M = M := mul_self_sqrt hM0.le
  have hqq : √(√M) ^ 2 = √M := sq_sqrt hs1.le
  by_cases h : √M / 2 ≤ N ∧ N ≤ 3 * √M
  · rw [ite_eq_left h] at g3
    rw [ite_eq_left h.2]
    have h6 := pow_le_pow_left₀ h3 g3 2
    calc _ ≤ 1 / (√M / 2) * (s * (16 * (2 * G / √(√M)))) ^ 2 := mul_le_mul (one_div_le_one_div_of_le (by positivity) h.1) h6 (sq_nonneg _) (by positivity)
      _ = 2048 * s ^ 2 * G ^ 2 * (1 / (√M * √(√M) ^ 2)) := by field_simp; ring
      _ = _ := by rw [hqq, hss]
  · rw [ite_eq_right h] at g3
    rw [le_antisymm g3 h3, zero_pow two_ne_zero, mul_zero]; split_ifs <;> positivity

/-- The final estimate in real numbers. -/
lemma square_bound {M N c e₁ e₂ e₃ A₁ A₂ s G : ℝ} (hM : 16 ≤ M) (hN : 1 / 2 ≤ N) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : 0 ≤ e₁) (h2 : 0 ≤ e₂) (h3 : 0 ≤ e₃) (hc2 : 2 * √M ≤ N → c = 0) (hc3 : N ≤ √M → c = 1)
    (g1 : 0 < c → e₁ ≤ A₁ * (N / M)) (g2 : c < 1 → e₂ ≤ A₂ * er M N) (g3 : e₃ ≤ if √M / 2 ≤ N ∧ N ≤ 3 * √M then s * (16 * (2 * G / √(√M))) else 0) :
    1 / N * (c * e₁ + (1 - c) * e₂ + e₃) ^ 2 ≤
      (3 * A₁ ^ 2 + 6 * A₂ ^ 2 + 6144 * s ^ 2 * G ^ 2) * ((if N ≤ 3 * √M then 1 / M else 0) + 1 / √M * (1 / N ^ 2 + 1 / (|M - N| + 1) ^ 2)) := by
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have k1 := square_left hM hN0 hc0 hc1 h1 hc2 g1
  have k2 := square_right hM hN0 hc0 hc1 h2 hc3 g2
  have k3 := square_cut hM hN0 h3 g3
  have hX0 : 0 ≤ if N ≤ 3 * √M then 1 / M else 0 := by split_ifs <;> positivity
  have hY0 : 0 ≤ 1 / √M * (1 / N ^ 2 + 1 / (|M - N| + 1) ^ 2) := by positivity
  generalize (if N ≤ 3 * √M then 1 / M else 0) = X at *
  generalize 1 / √M * (1 / N ^ 2 + 1 / (|M - N| + 1) ^ 2) = Y at *
  generalize c * e₁ = E₁ at *
  generalize (1 - c) * e₂ = E₂ at *
  have k4 : (E₁ + E₂ + e₃) ^ 2 ≤ 3 * (E₁ ^ 2 + E₂ ^ 2 + e₃ ^ 2) := by
    linarith [sq_nonneg (E₁ - E₂), sq_nonneg (E₁ - e₃), sq_nonneg (E₂ - e₃),
      show (E₁ + E₂ + e₃) ^ 2 + (E₁ - E₂) ^ 2 + (E₁ - e₃) ^ 2 + (E₂ - e₃) ^ 2 = 3 * (E₁ ^ 2 + E₂ ^ 2 + e₃ ^ 2) by ring]
  have k5 := mul_le_mul_of_nonneg_left k4 (show 0 ≤ 1 / N by positivity)
  have z1 : 0 ≤ A₂ ^ 2 * X := by positivity
  have z2 : 0 ≤ A₁ ^ 2 * Y := by positivity
  have z3 : 0 ≤ s ^ 2 * G ^ 2 * Y := by positivity
  linarith

end

end TwoReflections.Mode
