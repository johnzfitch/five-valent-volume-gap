/-
"Two Reflections at Fixed Common Spin", the wave: the two profiles are orthogonal, and sums over a diagonal are integrals up to a constant.
-/
import TwoReflections.ModeCap

namespace TwoReflections.Mode

open Finset Real MeasureTheory

/-- The square of the norm of the profile. -/
noncomputable def kappa (S R : ℕ) : ℝ := ∑ n ∈ range (S + 1), (Left.profile S R n : ℝ) ^ 2 / S.choose n

lemma profile_eigen {S R : ℕ} (hRS : R ≤ S) (hR : R % 2 = S % 2) (n : ℕ) :
    (n + 1 : ℝ) * Left.profile S R (n + 1) + (if n = 0 then 0 else (S - n + 1 : ℝ) * Left.profile S R (n - 1)) = R * Left.profile S R n := by
  obtain ⟨be, rfl⟩ : ∃ be, S = R + 2 * be := ⟨(S - R) / 2, by omega⟩
  have h := Right.Vec.xe_eigen (S := R + 2 * be) (al := R + be) (be := be) (by ring) n
  have h1 : ((n + 1 : ℝ) * Left.profile (R + 2 * be) R (n + 1) + (if n = 0 then 0 else (((R + 2 * be : ℕ) : ℝ) - n + 1) * Left.profile (R + 2 * be) R (n - 1)) : ℂ) =
      R * Left.profile (R + 2 * be) R n := by
    rw [ModeCap.profile_xe, ModeCap.profile_xe, ModeCap.profile_xe]
    rcases n with _ | n
    · simp only [Right.Sph.sR, Right.Sph.sh, Right.Sph.sU, Right.Sph.sV] at h
      simp only [↓reduceIte]
      push_cast at h ⊢; linear_combination (-1) ^ be * h
    · simp only [Right.Sph.sR, Right.Sph.sh, Right.Sph.sU, Right.Sph.sV] at h
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
      push_cast at h ⊢; linear_combination (-1) ^ be * h
  exact_mod_cast h1

/-- The two profiles are orthogonal. -/
theorem profile_orth {S R : ℕ} (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) :
    ∑ n ∈ range (S + 1), (-1 : ℝ) ^ n * ((Left.profile S R n : ℝ) ^ 2 / S.choose n) = 0 := by
  let T : ℕ → ℝ := fun n => (-1) ^ n * ((n : ℝ) + 1) * Left.profile S R n * Left.profile S R (n + 1) / S.choose n
  have key : ∀ k ≤ S, R * ∑ n ∈ range (k + 1), (-1 : ℝ) ^ n * ((Left.profile S R n : ℝ) ^ 2 / S.choose n) = T k := fun k => by
    induction k with
    | zero =>
      intro _
      have h := profile_eigen hRS hR 0
      simp only [↓reduceIte, add_zero] at h
      simp only [zero_add, range_one, sum_singleton, T]
      push_cast at h ⊢
      rw [Nat.choose_zero_right]; push_cast
      linear_combination (-(Left.profile S R 0 : ℝ)) * h
    | succ k ih =>
      intro hk
      rw [sum_range_succ, mul_add, ih (by omega)]
      have h := profile_eigen hRS hR (k + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
      have c1 : (0 : ℝ) < S.choose k := by exact_mod_cast Nat.choose_pos (by omega)
      have c2 : (0 : ℝ) < S.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
      have c3 : (S.choose (k + 1) : ℝ) * (k + 1) = S.choose k * (S - k) := by
        have := Nat.choose_succ_right_eq S k
        have h2 : ((S - k : ℕ) : ℝ) = S - k := by rw [Nat.cast_sub (by omega)]
        rw [← h2]; exact_mod_cast this
      simp only [T]
      push_cast at h ⊢
      field_simp
      rw [pow_succ]
      linear_combination ((-1) ^ k * (Left.profile S R (k + 1) : ℝ) * S.choose k) * h + ((-1) ^ k * (Left.profile S R k : ℝ) * Left.profile S R (k + 1)) * c3
  have h1 := key S le_rfl
  have h2 : Left.profile S R (S + 1) = 0 := by
    have h := profile_eigen hRS hR (S + 1)
    obtain ⟨be, rfl⟩ : ∃ be, S = R + 2 * be := ⟨(S - R) / 2, by omega⟩
    rw [ModeCap.profile_xe, Right.Vec.xe_zero (S := R + 2 * be) (by ring) (by omega), mul_zero]
  simp only [T, h2, Int.cast_zero, mul_zero, zero_div] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hR0.ne')

lemma kappa_pos (S R : ℕ) : 1 ≤ kappa S R := by
  refine le_trans ?_ (single_le_sum (f := fun n => (Left.profile S R n : ℝ) ^ 2 / S.choose n) (fun n _ => by positivity) (mem_range.2 (Nat.succ_pos S)))
  have : Left.profile S R 0 = 1 := by simp [Left.profile, Polynomial.coeff_zero_eq_eval_zero]
  rw [this]; simp

/-- A sum along a progression of a slowly varying function is an integral up to a constant. -/
theorem sum_integral {φ φ' : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hd : ∀ t > 0, HasDerivAt φ (φ' t) t) (h0 : ∀ t > 0, |φ t| ≤ A / t) (h1 : ∀ t > 0, |φ' t| ≤ A / t ^ 2)
    {N₀ : ℝ} (hN : 1 / 2 ≤ N₀) (k : ℕ) : |∑ i ∈ range k, φ (N₀ + i) - ∫ t in N₀..(N₀ + k), φ t| ≤ 8 * A := by
  have hc : ∀ a b, 0 < a → 0 < b → IntervalIntegrable φ volume a b := fun a b ha hb =>
    ContinuousOn.intervalIntegrable fun t ht => (hd t (lt_of_lt_of_le (lt_min ha hb) ht.1)).continuousAt.continuousWithinAt
  have step : ∀ c, 0 < c → |φ c - ∫ t in c..(c + 1), φ t| ≤ A / c ^ 2 := fun c hc0 => by
    have e : φ c - ∫ t in c..(c + 1), φ t = ∫ t in c..(c + 1), (φ c - φ t) := by
      rw [intervalIntegral.integral_sub (by simp) (hc _ _ hc0 (by linarith)), intervalIntegral.integral_const]; simp
    rw [e]
    have h2 : ∀ t ∈ Set.uIoc c (c + 1), ‖φ c - φ t‖ ≤ A / c ^ 2 := fun t ht => by
      rw [Set.uIoc_of_le (by linarith)] at ht
      have h3 := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (f' := φ') (C := A / c ^ 2) (a := c) (b := t) (fun s hs => (hd s (by linarith [hs.1])).hasDerivWithinAt)
        (fun s hs => (h1 s (by linarith [hs.1])).trans (div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_left₀ hc0.le hs.1 2))) t ⟨ht.1.le, le_rfl⟩
      rw [norm_sub_rev]
      refine h3.trans (mul_le_of_le_one_right (by positivity) (by linarith [ht.2]))
    have := intervalIntegral.norm_integral_le_of_norm_le_const h2
    simpa using this
  have tel : ∀ k : ℕ, ∑ i ∈ range k, A / (N₀ + i) ^ 2 ≤ 3 * A * (1 / N₀ - 1 / (N₀ + k)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hc0 : 1 / 2 ≤ N₀ + k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      rw [sum_range_succ]
      have h2 : A / (N₀ + k) ^ 2 ≤ 3 * A * (1 / (N₀ + k) - 1 / (N₀ + (k + 1 : ℕ))) := by
        rw [show N₀ + ((k + 1 : ℕ) : ℝ) = N₀ + k + 1 by push_cast; ring]
        generalize N₀ + (k : ℝ) = c at hc0
        have e : 3 * A * (1 / c - 1 / (c + 1)) = A * (3 / (c * (c + 1))) := by
          have : c ≠ 0 := by linarith
          have : c + 1 ≠ 0 := by linarith
          field_simp; ring
        rw [e, div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ hA
        rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
      linarith
  have main : ∀ k : ℕ, |∑ i ∈ range k, φ (N₀ + i) - ∫ t in N₀..(N₀ + k), φ t| ≤ ∑ i ∈ range k, A / (N₀ + i) ^ 2 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hc0 : 0 < N₀ + k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      rw [sum_range_succ, sum_range_succ, show N₀ + ((k + 1 : ℕ) : ℝ) = N₀ + k + 1 by push_cast; ring,
        ← intervalIntegral.integral_add_adjacent_intervals (hc N₀ (N₀ + k) (by linarith) hc0) (hc (N₀ + k) (N₀ + k + 1) hc0 (by linarith))]
      have h2 := step _ hc0
      rw [show ∑ i ∈ range k, φ (N₀ + i) + φ (N₀ + k) - ((∫ t in N₀..(N₀ + k), φ t) + ∫ t in (N₀ + k)..(N₀ + k + 1), φ t) =
        (∑ i ∈ range k, φ (N₀ + i) - ∫ t in N₀..(N₀ + k), φ t) + (φ (N₀ + k) - ∫ t in (N₀ + k)..(N₀ + k + 1), φ t) by ring]
      exact (abs_add_le _ _).trans (add_le_add ih h2)
  have hk : 0 < N₀ + k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine (main k).trans ((tel k).trans ?_)
  have h2 : 1 / N₀ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h3 : 0 ≤ 1 / (N₀ + k) := by positivity
  nlinarith

/-- The same with fixed ends of the integral. -/
theorem sum_integral_ends {φ φ' : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hd : ∀ t > 0, HasDerivAt φ (φ' t) t) (h0 : ∀ t > 0, |φ t| ≤ A / t) (h1 : ∀ t > 0, |φ' t| ≤ A / t ^ 2)
    {N₀ M c : ℝ} (hN : 1 / 2 ≤ N₀) (hNc : N₀ ≤ c) (hc1 : 1 ≤ c) (hM : 1 ≤ M) (k : ℕ) (hk : |N₀ + k - M| ≤ c) :
    |∑ i ∈ range k, φ (N₀ + i) - ∫ t in (1 : ℝ)..M, φ t| ≤ 12 * c * A := by
  have hc : ∀ a b, 0 < a → 0 < b → IntervalIntegrable φ volume a b := fun a b ha hb =>
    ContinuousOn.intervalIntegrable fun t ht => (hd t (lt_of_lt_of_le (lt_min ha hb) ht.1)).continuousAt.continuousWithinAt
  have hN1 : 1 / 2 ≤ N₀ + k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have small : ∀ a b, 1 / 2 ≤ a → 1 / 2 ≤ b → |∫ t in a..b, φ t| ≤ 2 * A * |b - a| := fun a b ha hb => by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (f := φ) (C := 2 * A) (a := a) (b := b) fun t ht => ?_
    have ht0 : 1 / 2 ≤ t := (le_min ha hb).trans ht.1.le
    refine (h0 t (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have s1 := sum_integral hA hd h0 h1 hN k
  have s2 := small 1 N₀ (by norm_num) hN
  have s3 := small (N₀ + k) M hN1 (by linarith)
  have e : ∫ t in (1 : ℝ)..M, φ t = (∫ t in (1 : ℝ)..N₀, φ t) + (∫ t in N₀..(N₀ + k), φ t) + ∫ t in (N₀ + k)..M, φ t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc _ _ one_pos (by linarith)) (hc _ _ (by linarith) (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals (hc _ _ one_pos (by linarith)) (hc _ _ (by linarith) (by linarith))]
  have h2 : |N₀ - 1| ≤ c := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : |M - (N₀ + k)| ≤ c := by rw [abs_sub_comm]; exact hk
  have t2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * A by positivity)
  have t3 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * A by positivity)
  have t4 := mul_le_mul_of_nonneg_right hc1 hA
  rw [e]
  have u1 := abs_le.1 s1
  have u2 := abs_le.1 (s2.trans t2)
  have u3 := abs_le.1 (s3.trans t3)
  exact abs_le.2 ⟨by linarith [u1.1, u2.2, u3.2], by linarith [u1.2, u2.1, u3.1]⟩

end TwoReflections.Mode
