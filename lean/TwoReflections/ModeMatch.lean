/-
"Two Reflections at Fixed Common Spin", the quasi-mode: at a root of the phase rule the two waves agree in the rows `N ≍ √M`.
-/
import TwoReflections.ModeLeftGrid
import TwoReflections.ModeSum

namespace TwoReflections.Mode

open Set Real VolumeGap PhaseRule

/-- The phase rule: the product of the two reflections is `M^{-2ip}`. -/
theorem rule_of_prediction {S m dn R : ℕ} {lam : ℤ} (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (hR0 : 0 < R)
    (hR : R % 2 = S % 2) {p M : ℝ} (hp : 0 < p) (hM : 0 < M) {j : ℕ}
    (h : p * Real.log M - 2 * gammaPhase (S / 2) p + phase (triple m dn lam) (R / 2) p = Real.pi * (j + 1 - delta m dn lam R / 2)) :
    Left.reflLeft S m dn R p * Right.reflRight S lam R p * (M : ℂ) ^ (p * Complex.I) = (M : ℂ) ^ (-(p * Complex.I)) := by
  rw [GlueId.glue_identity hn hpar hmn hR0 hR hp]
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Complex.cpow_def_of_ne_zero hMC, Complex.cpow_def_of_ne_zero hMC, ← Complex.ofReal_log hM.le]
  have e1 : phase (triple m dn lam) (R / 2) p - 2 * gammaPhase (S / 2) p = Real.pi * (j + 1 - delta m dn lam R / 2) - p * Real.log M := by linarith
  rw [e1]
  have e2 : 2 * Complex.I * ((Real.pi * (j + 1 - delta m dn lam R / 2) - p * Real.log M : ℝ) : ℂ) =
      ((j + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) + -((delta m dn lam R : ℕ) * (Real.pi * Complex.I)) + -(2 * (Real.log M * (p * Complex.I))) := by
    push_cast; ring
  rw [e2, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I, one_mul]
  have e3 : ((-1 : ℂ) ^ delta m dn lam R) * ((-1 : ℂ) ^ delta m dn lam R)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
  rw [← mul_assoc, e3, one_mul, ← Complex.exp_add]
  congr 1
  ring

section

variable {S a dn R x y z w : ℕ} {lam : ℤ} {g : Left.Fun}

lemma onGrid_of_real {i k : ℤ} (h1 : (a : ℝ) ≤ i) (h2 : (dn : ℝ) / 2 ≤ tv S k) (h3 : (S : ℝ) / 2 ≤ i + tv S k) (h4 : |(i : ℝ) - tv S k| ≤ S / 2) :
    Left.OnGrid S (-a) dn i k := by
  rw [abs_le] at h4
  unfold tv at h2 h3 h4
  have e : (S : ℤ) % 2 = ((S % 2 : ℕ) : ℤ) := by push_cast; rfl
  unfold Left.OnGrid
  rw [abs_neg, Nat.abs_cast, Nat.abs_cast, abs_le, e]
  generalize S % 2 = r at *
  refine ⟨by exact_mod_cast h1, ?_, ⟨?_, ?_⟩, ?_⟩ <;> (refine (Int.cast_le (R := ℝ)).1 ?_; push_cast; linarith)

/-- The two waves agree at a site. -/
lemma waves_match {p M N : ℝ} {n : ℕ} (hn : n ≤ S) (hN : 0 < N) (hM : 0 < M)
    (h : Left.reflLeft S a dn R p * Right.reflRight S lam R p * (M : ℂ) ^ (p * Complex.I) = (M : ℂ) ^ (-(p * Complex.I))) :
    Right.reflRight S lam R p * (M : ℂ) ^ (p * Complex.I) * waveL S a dn R p n N = Left.profile S R n * (Right.reflRight S lam R p * ((N / M : ℝ) : ℂ) ^ (-(p * Complex.I)) +
        (-1) ^ (n + 1) * ((N / M : ℝ) : ℂ) ^ (p * Complex.I)) := by
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : ∀ s : ℂ, ((N / M : ℝ) : ℂ) ^ s = (N : ℂ) ^ s * (M : ℂ) ^ (-s) := fun s => by
    rw [Complex.ofReal_div, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_cpow_ofReal_nonneg hN.le (by positivity), Complex.ofReal_inv,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hM.le]; exact Real.pi_pos.ne), Complex.cpow_neg]
  rw [e, e, neg_neg]
  have s : (-1 : ℂ) ^ (S + 1) * (-1) ^ (S - n) = (-1) ^ (n + 1) := by
    rw [← pow_add]
    refine (neg_one_pow_congr ?_)
    rw [Nat.even_iff, Nat.even_iff]; omega
  unfold waveL
  linear_combination (Left.profile S R n * (N : ℂ) ^ (p * Complex.I) * (-1) ^ (S + 1) * (-1) ^ (S - n)) * h +
    (Left.profile S R n * (N : ℂ) ^ (p * Complex.I) * (M : ℂ) ^ (-(p * Complex.I))) * s

/-- **The two solutions agree** up to `M^{-1/4}` in the rows between. -/
theorem match_bound {p M F K : ℝ} {b b' b'' : ℕ → ℝ → ℂ} (hp : 0 < p) (hM1 : 16 ≤ M) (hF : 0 ≤ F) (hw : GlueNeeds.IsWhole S lam R p K b b' b'')
    (hr : ∀ n ≤ S, ∀ t > 0, ‖b (n + 1) t - Left.profile S R n * (Right.reflRight S lam R p * ((1 / Real.cosh t : ℝ) : ℂ) ^ (-(p * Complex.I)) +
        (-1) ^ (n + 1) * ((1 / Real.cosh t : ℝ) : ℂ) ^ (p * Complex.I))‖ ≤ K * Real.exp (-t / 2))
    (hl : ∀ i k, Left.OnGrid S (-a) dn i k → ‖lat S a dn g i k - waveL S a dn R p (Left.diag S i k) (Left.rowN S i k)‖ ≤ F / √(Left.rowN S i k))
    (h : Left.reflLeft S a dn R p * Right.reflRight S lam R p * (M : ℂ) ^ (p * Complex.I) = (M : ℂ) ^ (-(p * Complex.I)))
    {j : ℕ} (hj : j ≤ S + 2) {N : ℝ} {i k : ℤ} (h1 : (i : ℝ) = N - 1 / 2 + ((j : ℝ) - 1 - S / 2) / 2) (h2 : tv S k = N - 1 / 2 - ((j : ℝ) - 1 - S / 2) / 2)
    (hbig : (a : ℝ) + dn + S + 2 ≤ N) (hN1 : √M / 2 ≤ N) (hN2 : N ≤ 3 * √M) :
    ‖Right.reflRight S lam R p * (M : ℂ) ^ (p * Complex.I) * leftAmp S a dn g j N - rightAmp M b j N‖ ≤ 2 * (F + K) / √(√M) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hw.bound 0 0 le_rfl)
  have hM0 : 0 < M := by linarith
  have hsM : 4 ≤ √M := le_sqrt_of_sq_le (by linarith)
  have hs0 : 0 < √M := by linarith
  have hss : √M * √M = M := mul_self_sqrt hM0.le
  have hN0 : 0 < N := by linarith
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have hSR : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hNM : N < M := by nlinarith
  have hrhs : 0 ≤ 2 * (F + K) / √(√M) := by positivity
  unfold rightAmp
  rcases j with _ | n
  · rw [leftAmp_zero, (hw.zero _).1, mul_zero, sub_zero, norm_zero]; exact hrhs
  rcases Nat.lt_or_ge S n with hn | hn
  · obtain rfl : n = S + 1 := by omega
    rw [leftAmp_top, (hw.top _ hn _).1, mul_zero, sub_zero, norm_zero]; exact hrhs
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  push_cast at h1 h2
  have hon : Left.OnGrid S (-a) dn i k := onGrid_of_real (by linarith) (by linarith) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hdiag : Left.diag S i k = n := by
    have := (diag_real hon).1
    have h3 : ((Left.diag S i k : ℕ) : ℝ) = n := by linarith
    exact_mod_cast h3
  have hrow : Left.rowN S i k = N := by
    have : Left.rowN S i k = (i + tv S k + 1) / 2 := by unfold Left.rowN tv; ring
    rw [this]; linarith
  have eL : leftAmp S a dn g (n + 1) N = lat S a dn g i k := leftAmp_eq (by push_cast; linarith) (by push_cast; linarith) (by omega)
  have hl' := hl i k hon
  rw [hdiag, hrow] at hl'
  have hy0 : 0 < N / M := by positivity
  have hy1 : N / M < 1 := (div_lt_one hM0).2 hNM
  have hr' := hr n hn _ (arc_pos hy0 hy1)
  rw [cosh_arc hy0 hy1.le, one_div_one_div] at hr'
  rw [eL]
  have hκ : ‖Right.reflRight S lam R p * (M : ℂ) ^ (p * Complex.I)‖ = 1 := by
    rw [norm_mul, norm_reflRight _ _ _ hp, (norm_pow_I hM0 p).1, one_mul]
  have wm := waves_match (n := n) hn hN0 hM0 h
  set κ := Right.reflRight S lam R p * (M : ℂ) ^ (p * Complex.I)
  set W := waveL S a dn R p n N
  have e : κ * lat S a dn g i k - b (n + 1) (arc (N / M)) = κ * (lat S a dn g i k - W) - (b (n + 1) (arc (N / M)) - κ * W) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, hκ, one_mul, wm]
  have hq0 : 0 < √(√M) := sqrt_pos.2 hs0
  have hq : √(√M) * √(√M) = √M := mul_self_sqrt hs0.le
  have b1 : F / √N ≤ 2 * F / √(√M) := by
    have : √(√M) / 2 ≤ √N := by
      refine le_sqrt_of_sq_le ?_
      rw [div_pow, sq, hq]; linarith
    rw [div_le_div_iff₀ (sqrt_pos.2 hN0) hq0]
    nlinarith
  have b2 : K * Real.exp (-arc (N / M) / 2) ≤ 2 * K / √(√M) := by
    have c1 : √(N / M) ≤ 2 / √(√M) := by
      refine (sqrt_le_sqrt (?_ : N / M ≤ (2 / √(√M)) ^ 2)).trans_eq (sqrt_sq (by positivity))
      rw [div_pow, sq (√(√M)), hq, div_le_div_iff₀ hM0 hs0]
      nlinarith
    calc _ ≤ K * (2 / √(√M)) := mul_le_mul_of_nonneg_left ((exp_arc hy0 hy1.le).trans c1) hK
      _ = _ := by ring
  calc _ ≤ 2 * F / √(√M) + 2 * K / √(√M) := add_le_add (hl'.trans b1) (hr'.trans b2)
    _ = _ := by ring

end

end TwoReflections.Mode
