/-
"Which Ends of the Strip Are Free?" (`uniform_gap/growth/strip/ends.tex`), Section 3: the dual of Lemma 3.1. For even `λ = 2D ≥ 0` the data of the
two families of `RightWaveCos.lean` are polynomials in `v = -cos t` and `K`. The coefficients of each power of `K` have one sign, so they do not
cancel, and the variation of `K` separates the powers of `v`.
-/
import FreeEnd.RightWaveCos
import FreeEnd.RightWaveSine

namespace FreeEnd.RightWave

open MeasureTheory Set intervalIntegral

/-! ### Polynomial identities -/

theorem sum_range_two_mul (f : ℕ → ℂ) (n : ℕ) :
    ∑ a ∈ Finset.range (2 * n), f a = ∑ b ∈ Finset.range n, f (2 * b) + ∑ b ∈ Finset.range n, f (2 * b + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      Finset.sum_range_succ]; ring

/-- The real and the imaginary part of a power. -/
theorem pow_split (D : ℕ) (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I) ^ D =
    ((∑ b ∈ Finset.range (D + 1), (D.choose (2 * b) : ℝ) * (-1) ^ b * x ^ (D - 2 * b) * (y ^ 2) ^ b : ℝ) : ℂ) +
      ((y * ∑ b ∈ Finset.range (D + 1), (D.choose (2 * b + 1) : ℝ) * (-1) ^ b * x ^ (D - 1 - 2 * b) * (y ^ 2) ^ b : ℝ) : ℂ) * Complex.I := by
  rw [add_comm, add_pow, Finset.sum_subset (s₂ := Finset.range (2 * (D + 1))) (Finset.range_mono (by omega)) fun a _ ha => by
    rw [Nat.choose_eq_zero_of_lt (by simpa using ha)]; simp, sum_range_two_mul]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
    ring
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq, show D - (2 * b + 1) = D - 1 - 2 * b by omega]
    ring

/-- The coefficient of `(-Q)^i`. -/
noncomputable def coef (w : ℕ → ℝ) (n N i : ℕ) : ℝ := ∑ b ∈ Finset.range n, w b * ((N + b).choose i : ℝ)

theorem coef_pos {w : ℕ → ℝ} (h0 : ∀ b, 0 ≤ w b) {n N i b : ℕ} (hb : b < n) (hw : 0 < w b) (hi : i ≤ N + b) : 0 < coef w n N i :=
  Finset.sum_pos' (fun c _ => mul_nonneg (h0 c) (Nat.cast_nonneg _))
    ⟨b, Finset.mem_range.2 hb, mul_pos hw (by exact_mod_cast Nat.choose_pos hi)⟩

theorem expand {w : ℕ → ℝ} {m : ℕ} (hw : ∀ b, m < 2 * b → w b = 0) (n N : ℕ) (v Q : ℝ) :
    ∑ b ∈ Finset.range n, w b * v ^ (m - 2 * b) * (v ^ 2 - Q) ^ (N + b) =
      ∑ i ∈ Finset.range (N + n), Q ^ i * ((-1) ^ i * coef w n N i * v ^ (m + 2 * N - 2 * i)) := by
  simp only [coef, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  rw [show v ^ 2 - Q = -Q + v ^ 2 by ring, add_pow, Finset.sum_subset (s₂ := Finset.range (N + n)) (Finset.range_mono (by omega)) fun a _ ha => by
    rw [Nat.choose_eq_zero_of_lt (by simpa using ha)]; simp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ≤ N + b
  · by_cases hm : m < 2 * b
    · simp [hw b hm]
    · rw [← pow_mul, neg_pow, show m + 2 * N - 2 * i = m - 2 * b + 2 * (N + b - i) by omega, pow_add]
      ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem re_integral {a b : ℝ} {f : ℝ → ℂ} (hf : Continuous f) : (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

/-! ### The powers of the parity of `D` -/

/-- The weights of the second family. -/
noncomputable def diskW (D M b : ℕ) : ℝ := D.choose (2 * b) * ∫ x in (-(Real.pi / 2))..(Real.pi / 2), (Real.sin x ^ 2) ^ b * Real.cos x ^ (2 * M + 2)

theorem diskW_int_pos (M b : ℕ) : 0 < ∫ x in (-(Real.pi / 2))..(Real.pi / 2), (Real.sin x ^ 2) ^ b * Real.cos x ^ (2 * M + 2) := by
  refine intervalIntegral.integral_pos (by linarith [Real.pi_pos]) (Continuous.continuousOn (by fun_prop)) (fun x _ => ?_)
    ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  · rw [show 2 * M + 2 = 2 * (M + 1) by ring, pow_mul (Real.cos x)]
    positivity
  · rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    positivity

theorem disk_data {K : ℝ} (hK : 1 < K) (D M : ℕ) (t : ℝ) : (∫ x in (-(Real.pi / 2))..(Real.pi / 2), diskAmp K D M t x).re =
    ∑ i ∈ Finset.range (M + 1 + (D + 1)), K ^ i * ((-1) ^ (M + 1) * (-1) ^ i * coef (diskW D M) (D + 1) (M + 1) i *
      (-Real.cos t) ^ (D + 2 * (M + 1) - 2 * i)) := by
  have hs : √(K - Real.cos t ^ 2) ^ 2 = K - Real.cos t ^ 2 := Real.sq_sqrt (sub_cos_pos hK t).le
  have e : ∀ x, (diskAmp K D M t x).re = ∑ b ∈ Finset.range (D + 1), (D.choose (2 * b) * (-1) ^ (M + 1) * (-Real.cos t) ^ (D - 2 * b) *
      ((-Real.cos t) ^ 2 - K) ^ (M + 1 + b)) * ((Real.sin x ^ 2) ^ b * Real.cos x ^ (2 * M + 2)) := by
    intro x
    have h1 : ((-Real.cos t : ℝ) : ℂ) - (√(K - Real.cos t ^ 2) * Real.sin x : ℝ) * Complex.I =
        ((-Real.cos t : ℝ) : ℂ) + (-(√(K - Real.cos t ^ 2) * Real.sin x) : ℝ) * Complex.I := by push_cast; ring
    rw [diskAmp, h1, pow_split, Complex.re_mul_ofReal, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 : (K - Real.cos t ^ 2) = -1 * ((-Real.cos t) ^ 2 - K) := by ring
    rw [neg_sq, mul_pow, hs, h2, mul_pow, mul_pow, mul_pow, pow_add _ (M + 1) b]
    have h3 : ((-1 : ℝ) ^ b) * (-1) ^ b = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((D.choose (2 * b) : ℝ) * (-Real.cos t) ^ (D - 2 * b) * ((-Real.cos t) ^ 2 - K) ^ b * (Real.sin x ^ 2) ^ b *
      (-1) ^ (M + 1) * ((-Real.cos t) ^ 2 - K) ^ (M + 1) * Real.cos x ^ (2 * M + 2)) * h3
  rw [re_integral ((diskAmp_contDiff (n := 0) hK D M (f := fun _ : ℝ => t) (g := fun x => x) contDiff_const contDiff_id).continuous), integral_congr fun x _ => e x,
    intervalIntegral.integral_finsetSum fun b _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  have h := expand (w := diskW D M) (m := D) (fun b hb => by rw [diskW, Nat.choose_eq_zero_of_lt hb]; simp) (D + 1) (M + 1) (-Real.cos t) K
  calc _ = (-1) ^ (M + 1) * ∑ b ∈ Finset.range (D + 1), diskW D M b * (-Real.cos t) ^ (D - 2 * b) * ((-Real.cos t) ^ 2 - K) ^ (M + 1 + b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [intervalIntegral.integral_const_mul, diskW]
        ring
    _ = _ := by
        rw [h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem pow_mem_disk (D : ℕ) {p : ℕ} (hp : p % 2 = D % 2) : (fun t => (-Real.cos t) ^ p) ∈ sol (2 * D) False False := by
  obtain ⟨M, i, b, hb, hi, he⟩ : ∃ M i b : ℕ, 2 * b ≤ D ∧ i ≤ M + 1 + b ∧ D + 2 * (M + 1) - 2 * i = p := by
    rcases le_total D p with h | h
    · exact ⟨(p - D) / 2, 1, 0, by omega, by omega, by omega⟩
    · exact ⟨0, 1 + (D - p) / 2, (D - p) / 2, by omega, by omega, by omega⟩
  have h := mem_of_poly (sol (2 * D) False False) (M + 1 + (D + 1)) (fun i => ((-1) ^ (M + 1) * (-1) ^ i * coef (diskW D M) (D + 1) (M + 1) i) •
    fun t => (-Real.cos t) ^ (D + 2 * (M + 1) - 2 * i)) 1 (fun K hK => by
      convert disk_mem hK D M using 1
      funext t
      rw [disk_data hK, Finset.sum_apply]
      rfl) (i := i) (by omega)
  have hc : 0 < coef (diskW D M) (D + 1) (M + 1) i := coef_pos (fun b => mul_nonneg (Nat.cast_nonneg _) (diskW_int_pos M b).le) (b := b)
    (by omega) (mul_pos (by exact_mod_cast Nat.choose_pos hb) (diskW_int_pos M b)) hi
  have h2 := (Submodule.smul_mem_iff _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) hc.ne')).1 h
  rwa [he] at h2

/-! ### The small powers of the other parity -/

/-- The weights of the first family. -/
def sideW (D b : ℕ) : ℝ := D.choose (2 * b + 1)

theorem integral_pow_shift (X : ℝ) (i : ℕ) : ∫ x in (0 : ℝ)..X, 2 * x * (2 + x ^ 2) ^ i = ((2 + X ^ 2) ^ (i + 1) - 2 ^ (i + 1)) / (i + 1) := by
  have h : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (2 + x ^ 2) ^ (i + 1) / (i + 1)) (2 * x * (2 + x ^ 2) ^ i) x := fun x => by
    refine ((((hasDerivAt_pow 2 x).const_add 2).pow (i + 1)).div_const ((i : ℝ) + 1)).congr_deriv ?_
    have : (i : ℝ) + 1 ≠ 0 := by positivity
    push_cast [Nat.add_sub_cancel]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num
  ring

theorem side_data (D : ℕ) (X t : ℝ) : (∫ x in (0 : ℝ)..X, sideAmp D t x).re =
    ∑ i ∈ Finset.range (D + 1), ((2 + X ^ 2) ^ (i + 1) - 2 ^ (i + 1)) / (i + 1) *
      ((-1) ^ i * coef (sideW D) (D + 1) 0 i * (-Real.cos t) ^ (D - 1 - 2 * i)) := by
  have e : ∀ x, (sideAmp D t x).re = ∑ i ∈ Finset.range (D + 1), ((-1) ^ i * coef (sideW D) (D + 1) 0 i * (-Real.cos t) ^ (D - 1 - 2 * i)) *
      (2 * x * (2 + x ^ 2) ^ i) := by
    intro x
    have h0 := (hgt_pos t x).ne'
    have hs : hgt t x ^ 2 = 2 + x ^ 2 - Real.cos t ^ 2 := Real.sq_sqrt (sub_cos_pos (by nlinarith [sq_nonneg x]) t).le
    have h := expand (w := sideW D) (m := D - 1) (fun b hb => by rw [sideW, Nat.choose_eq_zero_of_lt (by omega)]; simp) (D + 1) 0
      (-Real.cos t) (2 + x ^ 2)
    have h1 : ∑ b ∈ Finset.range (D + 1), (D.choose (2 * b + 1) : ℝ) * (-1) ^ b * (-Real.cos t) ^ (D - 1 - 2 * b) * (hgt t x ^ 2) ^ b =
        ∑ b ∈ Finset.range (D + 1), sideW D b * (-Real.cos t) ^ (D - 1 - 2 * b) * ((-Real.cos t) ^ 2 - (2 + x ^ 2)) ^ (0 + b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hs, show (-Real.cos t) ^ 2 - (2 + x ^ 2) = -1 * (2 + x ^ 2 - Real.cos t ^ 2) by ring, mul_pow, zero_add, sideW]
      ring
    rw [sideAmp, pow_split, h1, h, Complex.re_mul_ofReal]
    simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.add_im, Complex.ofReal_im, zero_add, neg_neg, Complex.im_ofReal_mul, Complex.I_im,
      mul_one]
    rw [mul_right_comm, mul_div_cancel₀ _ h0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [mul_zero, add_zero]; ring
  rw [re_integral ((sideAmp_contDiff (n := 0) D (f := fun _ : ℝ => t) (g := fun x => x) contDiff_const contDiff_id).continuous), integral_congr fun x _ => e x,
    intervalIntegral.integral_finsetSum fun b _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow_shift]
  ring

theorem pow_mem_side (D : ℕ) {p : ℕ} (hp : p % 2 ≠ D % 2) (hpD : p < D) : (fun t => (-Real.cos t) ^ p) ∈ sol (2 * D) False False := by
  let y : ℕ → ℝ → ℝ := fun i t => (-1) ^ i * coef (sideW D) (D + 1) 0 i * (-Real.cos t) ^ (D - 1 - 2 * i)
  let x : ℕ → ℝ → ℝ := fun i => match i with
    | 0 => fun t => -∑ i ∈ Finset.range (D + 1), 2 ^ (i + 1) / ((i : ℝ) + 1) * y i t
    | i + 1 => (1 / ((i : ℝ) + 1)) • y i
  set i := (D - 1 - p) / 2 with hi
  have h := mem_of_poly (sol (2 * D) False False) (D + 1 + 1) x 2 (fun K hK => by
    convert side_mem D (X := √(K - 2)) (Real.sqrt_nonneg _) using 1
    funext t
    rw [side_data, Real.sq_sqrt (by linarith), Finset.sum_range_succ', Pi.add_apply, Finset.sum_apply]
    simp only [x, Pi.smul_apply, smul_eq_mul, pow_zero, one_mul]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [y, add_sub_cancel]
    ring) (i := i + 1) (by omega)
  have hc : 0 < coef (sideW D) (D + 1) 0 i := coef_pos (fun b => Nat.cast_nonneg _) (b := i) (by omega)
    (Nat.cast_pos.2 (Nat.choose_pos (by omega))) (by omega)
  have h1 : x (i + 1) = (1 / ((i : ℝ) + 1) * ((-1) ^ i * coef (sideW D) (D + 1) 0 i)) • fun t => (-Real.cos t) ^ p := by
    funext t
    simp only [x, y, Pi.smul_apply, smul_eq_mul, show D - 1 - 2 * i = p by omega]
    ring
  rw [h1] at h
  exact (Submodule.smul_mem_iff _ (mul_ne_zero (by positivity) (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc.ne'))).1 h

/-! ### The cosines -/

theorem cos_mem_of_pow (S : Submodule ℝ (ℝ → ℝ)) (r : ℕ) : ∀ s : ℕ, (∀ m ≤ r, m % 2 = r % 2 → (fun t => Real.cos t ^ (s + m)) ∈ S) →
    (fun t => Real.cos t ^ s * Real.cos (r * t)) ∈ S := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro s h
    match r with
    | 0 => simpa using h 0 le_rfl rfl
    | 1 => simpa [pow_succ] using h 1 le_rfl rfl
    | r + 2 =>
      have h1 := ih (r + 1) (by omega) (s + 1) fun m hm hm2 => by
        have := h (m + 1) (by omega) (by omega)
        rwa [show s + 1 + m = s + (m + 1) by ring]
      have h2 := ih r (by omega) s fun m hm hm2 => h m (by omega) (by omega)
      convert S.sub_mem (S.smul_mem 2 h1) h2 using 1
      funext t
      have e1 : ((r + 2 : ℕ) : ℝ) * t = ((r + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
      have e2 : (r : ℝ) * t = ((r + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1, e2, Real.cos_add, Real.cos_sub]
      ring

theorem cos_mem_even {D r : ℕ} (h : r % 2 = D % 2 ∨ r < D) : (fun t => Real.cos (r * t)) ∈ sol (2 * D) False False := by
  have := cos_mem_of_pow (sol (2 * D) False False) r 0 fun m hm hm2 => by
    have h1 : (fun t => (-Real.cos t) ^ m) ∈ sol (2 * D) False False := by
      by_cases hD : m % 2 = D % 2
      · exact pow_mem_disk D hD
      · exact pow_mem_side D hD (by omega)
    convert (sol (2 * D) False False).smul_mem ((-1) ^ m) h1 using 1
    funext t
    rw [zero_add, Pi.smul_apply, smul_eq_mul, ← mul_pow]
    congr 1
    ring
  simpa using this

set_option linter.unusedVariables false in
/-- The dual of Lemma 3.1: for each frequency outside `ℬ` there is a decaying solution that starts with `cos rt`, with the zero trace at `t = π`
if that wall is free for the test functions. It excludes the frequency from the right traces. -/
theorem right_dual {lam : ℤ} {R : ℕ} (hR0 : 0 < R) (hpar : ((R : ℤ) - lam) % 2 = 0) (hR : ¬rightFree lam R) :
    ∃ A, IsRight lam A ∧ (Odd lam → ∀ U, 0 ≤ U → A (U, Real.pi) = 0) ∧
      (∀ t ∈ Icc 0 Real.pi, A (0, t) = Real.cos (R / 2 * t)) ∧
      ∃ C : ℝ, ∀ U, 0 ≤ U → ∀ t ∈ Icc 0 Real.pi, |A (U, t)| ≤ C / √(1 + U) := by
  rcases Int.emod_two_eq_zero_or_one lam with he | ho
  · have hR' := hR
    rw [rightFree, ite_eq_right (by omega)] at hR'
    push Not at hR'
    obtain ⟨r, hr⟩ : ∃ r : ℕ, R = 2 * r := ⟨R / 2, by omega⟩
    have hr' : (R : ℝ) / 2 = r := by rw [hr]; push_cast; ring
    have hfree := hR' ((r - lam.natAbs / 2 - 1) / 2)
    have hm := cos_mem_even (D := lam.natAbs / 2) (r := r) (by
      rcases abs_cases lam with h | h <;> rw [h.1] at hfree <;> omega)
    have key : (fun t => Real.cos (R / 2 * t)) ∈ sol lam False False := by
      rw [hr']
      rcases le_total 0 lam with h0 | h0
      · rwa [show (2 * ((lam.natAbs / 2 : ℕ) : ℤ)) = lam by omega] at hm
      · have h1 := sol_reflect hm
        rw [show -(2 * ((lam.natAbs / 2 : ℕ) : ℤ)) = lam by omega] at h1
        refine sol_congr ((sol lam False False).smul_mem ((-1) ^ r) h1) fun t _ => ?_
        have e : ((-1 : ℝ) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
        simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
        linear_combination Real.cos (r * t) * e
    obtain ⟨A, a1, -, -, a2⟩ := exists_of_sol key
    exact ⟨A, a1, fun h => absurd h (by rw [Int.odd_iff]; omega), a2⟩
  · obtain ⟨A, a1, -, a2, a3⟩ := exists_of_sol (cos_mem_odd ho hpar hR)
    exact ⟨A, a1, fun _ => a2 trivial, a3⟩

end FreeEnd.RightWave
