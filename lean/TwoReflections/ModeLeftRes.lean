/-
"Two Reflections at Fixed Common Spin", the quasi-mode on the left: the size of the solution, and its residual on the finite grid.
-/
import TwoReflections.ModeLeft
import TwoReflections.ModeRight
import TwoReflections.GlueIdentity
import TwoReflections.Left
import HalfStrip.Defs

namespace TwoReflections.Mode

open Real

/-! ### The reflection coefficients have modulus one -/

lemma norm_Gamma_pair {z w : ℂ} (h : w = (starRingEnd ℂ) z) (h0 : Complex.Gamma z ≠ 0) : ‖Complex.Gamma w / Complex.Gamma z‖ = 1 := by
  rw [h, Complex.Gamma_conj, norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 h0)]

lemma norm_Gamma_pair' {z w : ℂ} (h : w = (starRingEnd ℂ) z) (h0 : Complex.Gamma w ≠ 0) : ‖Complex.Gamma w / Complex.Gamma z‖ = 1 := by
  rw [h, Complex.Gamma_conj] at h0
  exact norm_Gamma_pair h fun h1 => h0 (by rw [h1, map_zero])

lemma norm_gammaH (l : ℝ) {p : ℝ} (hp : 0 < p) : ‖Left.gammaH l p‖ = 1 := by
  refine norm_Gamma_pair ?_ (Complex.Gamma_ne_zero fun k hk => ?_)
  · simp only [map_div₀, map_sub, map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I]
    rw [show (starRingEnd ℂ) 2 = 2 from Complex.conj_eq_iff_real.2 ⟨2, by norm_num⟩]
    ring
  · have := congrArg Complex.im hk
    simp at this
    linarith

lemma norm_gammaWV (J r : ℝ) {p : ℝ} (hp : 0 < p) : ‖Left.gammaWV J r p‖ = 1 := by
  have h1 : ‖Complex.Gamma (J + 1 - p * Complex.I) / Complex.Gamma (J + 1 + p * Complex.I)‖ = 1 :=
    norm_Gamma_pair (by simp [sub_eq_add_neg]) (by simpa using GlueId.gne (a := J + 1) hp)
  have h2 : ‖Complex.Gamma (r + p * Complex.I) / Complex.Gamma (r - p * Complex.I)‖ = 1 :=
    norm_Gamma_pair' (by simp [sub_eq_add_neg]) (GlueId.gne hp)
  have h3 : ‖Complex.Gamma (1 + r + p * Complex.I) / Complex.Gamma (1 + r - p * Complex.I)‖ = 1 :=
    norm_Gamma_pair' (by simp [sub_eq_add_neg]) (by simpa using GlueId.gne (a := 1 + r) hp)
  unfold Left.gammaWV
  rw [mul_div_mul_comm, norm_mul, norm_mul, h1, h2, h3]
  norm_num

lemma norm_reflLeft (S a dn R : ℕ) {p : ℝ} (hp : 0 < p) : ‖Left.reflLeft S a dn R p‖ = 1 := by
  unfold Left.reflLeft
  simp only [norm_div, norm_neg, norm_mul, norm_gammaH _ hp, norm_gammaWV _ _ hp]
  norm_num

lemma norm_reflRight (S R : ℕ) (lam : ℤ) {p : ℝ} (hp : 0 < p) : ‖Right.reflRight S lam R p‖ = 1 := by
  unfold Right.reflRight
  simp only [norm_div, norm_neg, norm_mul, norm_gammaH _ hp, norm_gammaWV _ _ hp]
  norm_num

lemma norm_pow_I {N : ℝ} (hN : 0 < N) (p : ℝ) : ‖(N : ℂ) ^ (p * Complex.I)‖ = 1 ∧ ‖(N : ℂ) ^ (-(p * Complex.I))‖ = 1 := by
  constructor <;> rw [Complex.norm_cpow_eq_rpow_re_of_pos hN] <;> simp

/-! ### The size of the left solution -/

/-- The wave of the left solution on the diagonal `n`. -/
noncomputable def waveL (S a dn R : ℕ) (p : ℝ) (n : ℕ) (N : ℝ) : ℂ := Left.profile S R n *
  ((N : ℂ) ^ (-(p * Complex.I)) + (-1) ^ (S + 1) * Left.reflLeft S a dn R p * (-1) ^ (S - n) * (N : ℂ) ^ (p * Complex.I))

/-- A bound of the profile. -/
lemma exists_profile (S R : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B := by
  refine ⟨∑ n ∈ Finset.range (((1 + Polynomial.X : Polynomial ℤ) ^ ((S + R) / 2) * (1 - Polynomial.X) ^ ((S - R) / 2)).natDegree + 1),
    ‖((Left.profile S R n : ℤ) : ℂ)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun n => ?_⟩
  by_cases h : n ∈ Finset.range (((1 + Polynomial.X : Polynomial ℤ) ^ ((S + R) / 2) * (1 - Polynomial.X) ^ ((S - R) / 2)).natDegree + 1)
  · exact Finset.single_le_sum (f := fun n => ‖((Left.profile S R n : ℤ) : ℂ)‖) (fun _ _ => norm_nonneg _) h
  · have : Left.profile S R n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using h)
    rw [this]
    simp only [Int.cast_zero, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_waveL {S a dn R n : ℕ} {p N B : ℝ} (hp : 0 < p) (hN : 0 < N) (hB : ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B) : ‖waveL S a dn R p n N‖ ≤ B * 2 := by
  obtain ⟨h1, h2⟩ := norm_pow_I hN p
  unfold waveL
  rw [norm_mul]
  refine mul_le_mul (hB n) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hB n))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, h1, h2, norm_reflLeft _ _ _ _ hp, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow]
  norm_num

/-- **The left solution in the gauge of the grid**, with its wave and a bound. -/
theorem left_data {S R a dn : ℕ} (hpar : dn % 2 = S % 2) (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) : ∃ F : ℝ, 0 ≤ F ∧ ∀ p ∈ Set.Ioc (0 : ℝ) 1,
    ∃ g, Left.IsLeft S (-a) dn R (p * Complex.I) g ∧ ∀ i k, Left.OnGrid S (-a) dn i k → ‖lat S a dn g i k‖ ≤ F ∧
      ‖lat S a dn g i k - waveL S a dn R p (Left.diag S i k) (Left.rowN S i k)‖ ≤ F / √(Left.rowN S i k) ∧
      ‖lat S a dn g i k - waveL S a dn R p (Left.diag S i k) (Left.rowN S i k)‖ ≤ F * Left.rowN S i k ^ (-(3 / 4) : ℝ) := by
  obtain ⟨C₀, hC⟩ := Left.left_solution_strong (a := a) hpar hR0 hRS hR
  set C : ℝ := 2 * |C₀| with hCd
  have hC1 : |C₀| ≤ |C| := by linarith [le_abs_self C, abs_nonneg C₀]
  obtain ⟨E, hE, hG⟩ := gauge_size S a dn
  obtain ⟨B, hB0, hB⟩ := exists_profile S R
  have hκ : (0 : ℝ) < √2 ^ (S + 3) := by positivity
  set κ : ℝ := √2 ^ (S + 3)
  have hC0 : 0 ≤ |C| := abs_nonneg C
  refine ⟨2 * B * (1 + 2 * E) + 2 * |C| * (1 + 2 * E) + 2 * E * (2 * B), by positivity, fun p hp => ?_⟩
  obtain ⟨g, hg, -, hs⟩ := hC p hp
  have hw := fun i k hon => (hs i k hon).trans (Left.strong_weak hon C₀)
  refine ⟨fun i k => ((κ⁻¹ : ℝ) : ℂ) * g i k, ⟨fun i k h => by rw [hg.support i k h, mul_zero], fun i k h => ?_, fun i k h => ?_⟩, fun i k hon => ?_⟩
  · have := hg.eqM i k h
    unfold Left.opM at this ⊢
    linear_combination ((κ⁻¹ : ℝ) : ℂ) * this
  · have := hg.eqC i k h
    unfold Left.opC at this ⊢
    linear_combination ((κ⁻¹ : ℝ) : ℂ) * this
  obtain ⟨o1, o2, o3, o4⟩ := onGrid_real hon
  have hSr : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hNe : Left.rowN S i k = (i + tv S k + 1) / 2 := by unfold Left.rowN tv; ring
  have hN : 1 / 2 ≤ Left.rowN S i k := by rw [hNe]; linarith
  obtain ⟨ν, h1, h2⟩ := hG i (tv S k) o1 o2 o3 o4
  rw [← hNe] at h1 h2
  have h3 := hw i k hon
  have h3' := hs i k hon
  set N := Left.rowN S i k
  have hN0 : 0 < N := by linarith
  have hsN : 0 < √N := sqrt_pos.2 hN0
  have e1 : N ^ (-(1 / 2) : ℝ) = 1 / √N := by rw [rpow_neg hN0.le, ← sqrt_eq_rpow, one_div]
  rw [e1] at h3
  set W := waveL S a dn R p (Left.diag S i k) N with hW
  have h4 : ‖((N ^ ((S : ℝ) / 2 + 2 - a + dn / 2) : ℝ) : ℂ) * g i k - W‖ ≤ |C| * (1 / √N) :=
    h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hWn : ‖W‖ ≤ 2 * B := (norm_waveL hp.1 hN0 hB).trans_eq (by ring)
  have e2 : lat S a dn (fun i k => ((κ⁻¹ : ℝ) : ℂ) * g i k) i k = (ν : ℂ) * (((N ^ ((S : ℝ) / 2 + 2 - a + dn / 2) : ℝ) : ℂ) * g i k) := by
    unfold lat
    rw [h2]
    have : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    push_cast
    field_simp
  rw [e2]
  set Z := ((N ^ ((S : ℝ) / 2 + 2 - a + dn / 2) : ℝ) : ℂ) * g i k
  have hsN2 : 1 / √N ≤ 2 := by
    rw [div_le_iff₀ hsN]
    have : (1 / 2 : ℝ) ≤ √N := le_sqrt_of_sq_le (by linarith)
    linarith
  have hNs : 1 / N ≤ 2 * (1 / √N) := by
    have : 1 / N = 1 / √N * (1 / √N) := by rw [div_mul_div_comm, one_mul, mul_self_sqrt hN0.le]
    rw [this]; exact mul_le_mul_of_nonneg_right hsN2 (by positivity)
  have hν1 : |ν - 1| ≤ 2 * E * (1 / √N) := by
    refine h1.trans ?_
    rw [div_eq_mul_one_div]
    calc E * (1 / N) ≤ E * (2 * (1 / √N)) := mul_le_mul_of_nonneg_left hNs hE
      _ = _ := by ring
  have hν2 : |ν| ≤ 1 + 2 * E := by
    have c1 : 1 / N ≤ 2 := by rw [div_le_iff₀ hN0]; linarith
    have c2 : E / N ≤ 2 * E := by rw [div_eq_mul_one_div]; nlinarith
    have := abs_add_le (ν - 1) 1
    rw [sub_add_cancel, abs_one] at this
    linarith
  have hνC : ‖(ν : ℂ)‖ = |ν| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have e3 : (ν : ℂ) * Z - W = ν * (Z - W) + ((ν - 1 : ℝ) : ℂ) * W := by push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · have hZ : ‖Z‖ ≤ 2 * |C| + 2 * B := by
      have c1 := norm_le_insert' Z W
      have c2 := mul_le_mul_of_nonneg_left hsN2 hC0
      linarith
    rw [norm_mul, hνC]
    calc _ ≤ (1 + 2 * E) * (2 * |C| + 2 * B) := mul_le_mul hν2 hZ (norm_nonneg _) (by positivity)
      _ ≤ _ := by linarith [show 0 ≤ 2 * E * (2 * B) by positivity]
  · rw [e3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hνC, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (1 + 2 * E) * (|C| * (1 / √N)) + 2 * E * (1 / √N) * (2 * B) :=
          add_le_add (mul_le_mul hν2 h4 (norm_nonneg _) (by positivity)) (mul_le_mul hν1 hWn (norm_nonneg _) (by positivity))
      _ = (|C| * (1 + 2 * E) + 2 * E * (2 * B)) * (1 / √N) := by ring
      _ ≤ (2 * B * (1 + 2 * E) + 2 * |C| * (1 + 2 * E) + 2 * E * (2 * B)) * (1 / √N) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [show 0 ≤ 2 * B * (1 + 2 * E) by positivity, show 0 ≤ |C| * (1 + 2 * E) by positivity]
      _ = _ := by rw [mul_one_div]
  · have hσ : 0 < N ^ (-(3 / 4) : ℝ) := by positivity
    have q1 : 1 / N ≤ 2 * N ^ (-(3 / 4) : ℝ) := by
      have t1 : 1 / N = N ^ (-(1 / 4) : ℝ) * N ^ (-(3 / 4) : ℝ) := by rw [← rpow_add hN0]; norm_num; rw [rpow_neg_one]
      have t2 : N ^ (-(1 / 4) : ℝ) ≤ 2 := by
        refine (rpow_le_rpow_of_nonpos (by norm_num) hN (by norm_num)).trans ?_
        rw [one_div, inv_rpow (by norm_num), rpow_neg (by norm_num), inv_inv]
        exact (rpow_le_rpow_of_exponent_le (by norm_num) (show (1 / 4 : ℝ) ≤ 1 by norm_num)).trans_eq (rpow_one 2)
      rw [t1]; exact mul_le_mul_of_nonneg_right t2 hσ.le
    have q2 : |ν - 1| ≤ 2 * E * N ^ (-(3 / 4) : ℝ) := by
      refine h1.trans ?_
      rw [div_eq_mul_one_div]
      calc E * (1 / N) ≤ E * (2 * N ^ (-(3 / 4) : ℝ)) := mul_le_mul_of_nonneg_left q1 hE
        _ = _ := by ring
    have q3 : ‖Z - W‖ ≤ |C| * N ^ (-(3 / 4) : ℝ) := h3'.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC1) hσ.le)
    rw [e3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hνC, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (1 + 2 * E) * (|C| * N ^ (-(3 / 4) : ℝ)) + 2 * E * N ^ (-(3 / 4) : ℝ) * (2 * B) :=
          add_le_add (mul_le_mul hν2 q3 (norm_nonneg _) (by positivity)) (mul_le_mul q2 hWn (norm_nonneg _) (by positivity))
      _ = (|C| * (1 + 2 * E) + 2 * E * (2 * B)) * N ^ (-(3 / 4) : ℝ) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hσ.le
          linarith [show 0 ≤ 2 * B * (1 + 2 * E) by positivity, show 0 ≤ |C| * (1 + 2 * E) by positivity]

end TwoReflections.Mode
