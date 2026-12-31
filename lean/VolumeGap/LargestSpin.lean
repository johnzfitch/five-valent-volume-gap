/-
"The Volume Gap at Five-Valent Vertices", Theorem 7.4 (sublinear growth in the largest spin), first
family: along `(1/2; j - 1/2, j; j, j)`, `K = 2j ≥ 2`,
`q_min ≤ 2π √(2j(4j + 1)(ln K + π²/6)) / (ln K)^{3/2}`, so `q_min ln M / M` is bounded and
`q_min / j_max → 0`. The two trigonometric sums are shared with the second family.
-/
import VolumeGap.Closing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.ZetaValues

namespace VolumeGap

open Matrix Finset Module.End Filter Topology

/-! ### The two sums of the test vector -/

/-- `φ_i = sin(π ln i / (2 ln K))`. -/
noncomputable def logSine (K i : ℕ) : ℝ := Real.sin (Real.pi * Real.log i / (2 * Real.log K))

lemma logSine_one (K : ℕ) : logSine K 1 = 0 := by simp [logSine]

lemma logSine_self {K : ℕ} (hK : 2 ≤ K) : logSine K K = 1 := by
  have : Real.log K ≠ 0 := (Real.log_pos (by exact_mod_cast hK)).ne'
  rw [logSine, show Real.pi * Real.log K / (2 * Real.log K) = Real.pi / 2 by field_simp,
    Real.sin_pi_div_two]

lemma abs_sin_sub_sin_le' (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := Real.sin) (C := 1) (x := b) (y := a)
    (fun x _ => Real.differentiable_sin x) (fun x _ => by
      rw [Real.deriv_sin]; exact Real.abs_cos_le_one x) (Set.mem_univ _) (Set.mem_univ _)
  simpa using h

/-- `ln(i + 2) - ln(i + 1) ≤ 1/(i + 1)`, and it is nonnegative. -/
lemma log_step (i : ℕ) : 0 ≤ Real.log ((i + 1 + 1 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ) ∧
    Real.log ((i + 1 + 1 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ) ≤ 1 / ((i : ℝ) + 1) := by
  have h : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  push_cast
  refine ⟨sub_nonneg.2 (Real.log_le_log h (by linarith)), ?_⟩
  rw [← Real.log_div (by positivity) h.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- The Dirichlet sum: `∑_{l = 2}^{K} l (φ_l - φ_{l-1})² ≤ (π / (2 ln K))² (ln K + π²/6)`. -/
lemma logSine_dirichlet {K : ℕ} (hK : 2 ≤ K) :
    ∑ i ∈ range (K - 1), ((i : ℝ) + 2) * (logSine K (i + 1 + 1) - logSine K (i + 1)) ^ 2 ≤
      (Real.pi / (2 * Real.log K)) ^ 2 * (Real.log K + Real.pi ^ 2 / 6) := by
  have hL : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hterm : ∀ i ∈ range (K - 1),
      ((i : ℝ) + 2) * (logSine K (i + 1 + 1) - logSine K (i + 1)) ^ 2 ≤
        (Real.pi / (2 * Real.log K)) ^ 2 *
          ((Real.log ((i + 1 + 1 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ)) +
            1 / ((i + 1 : ℕ) : ℝ) ^ 2) := by
    intro i _
    obtain ⟨h0, h1⟩ := log_step i
    set t := Real.log ((i + 1 + 1 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ) with ht
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hd : |logSine K (i + 1 + 1) - logSine K (i + 1)| ≤ Real.pi / (2 * Real.log K) * t := by
      refine (abs_sin_sub_sin_le' _ _).trans (le_of_eq ?_)
      rw [← sub_div, ← mul_sub, ← ht, abs_of_nonneg (by have := Real.pi_pos; positivity)]
      ring
    have hd2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs, mul_pow] at hd2
    have ht1 : ((i : ℝ) + 1) * t ≤ 1 := by
      calc ((i : ℝ) + 1) * t ≤ ((i : ℝ) + 1) * (1 / ((i : ℝ) + 1)) := by gcongr
        _ = 1 := by field_simp
    have ht2 : t ^ 2 ≤ 1 / ((i : ℝ) + 1) ^ 2 := by
      calc t ^ 2 ≤ (1 / ((i : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = _ := by rw [div_pow, one_pow]
    have hm : ((i : ℝ) + 2) * t ^ 2 ≤ t + 1 / ((i : ℝ) + 1) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right ht1 h0]
    push_cast
    calc _ ≤ ((i : ℝ) + 2) * ((Real.pi / (2 * Real.log K)) ^ 2 * t ^ 2) := by gcongr
      _ = (Real.pi / (2 * Real.log K)) ^ 2 * (((i : ℝ) + 2) * t ^ 2) := by ring
      _ ≤ _ := by gcongr
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_range_sub (fun i : ℕ => Real.log ((i + 1 : ℕ) : ℝ))]
  have hz : ∑ i ∈ range (K - 1), 1 / ((i + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
    have h := sum_le_hasSum (range K) (fun i _ => by positivity) hasSum_zeta_two
    rw [show K = (K - 1) + 1 by omega, sum_range_succ'] at h
    simpa using h
  have hK1 : K - 1 + 1 = K := by omega
  rw [hK1]
  simp only [zero_add, Nat.cast_one, Real.log_one, sub_zero]
  gcongr

/-- `cos A (A - B) ≤ sin A - sin B` for `0 ≤ B ≤ A ≤ π`. -/
lemma cos_mul_sub_le {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (hA : A ≤ Real.pi) :
    Real.cos A * (A - B) ≤ Real.sin A - Real.sin B := by
  refine (convex_Icc B A).mul_sub_le_image_sub_of_le_deriv Real.continuous_sin.continuousOn
    Real.differentiable_sin.differentiableOn (fun x hx => ?_) B (Set.left_mem_Icc.2 hBA) A
    (Set.right_mem_Icc.2 hBA) hBA
  rw [interior_Icc] at hx
  rw [Real.deriv_sin]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (hB.trans hx.1.le) hA hx.2.le

/-- The mass sum: `∑_{l = 1}^{K} φ_l² / l ≥ (ln K)/4`. -/
lemma logSine_mass {K : ℕ} (hK : 2 ≤ K) :
    Real.log K / 4 ≤ ∑ i ∈ range K, logSine K (i + 1) ^ 2 / ((i : ℝ) + 1) := by
  have hL : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun i => Real.log ((i + 1 : ℕ) : ℝ) / 2 -
    Real.log K / (2 * Real.pi) * Real.sin (Real.pi * Real.log ((i + 1 : ℕ) : ℝ) / Real.log K) :=
    ⟨_, rfl⟩
  have hstep : ∀ i ∈ range (K - 1),
      (g (i + 1) - g i) / 2 ≤ logSine K (i + 1 + 1) ^ 2 / (((i + 1 : ℕ) : ℝ) + 1) := by
    intro i hi
    have hiK : i + 2 ≤ K := by have := mem_range.1 hi; omega
    obtain ⟨h0, h1⟩ := log_step i
    set a := Real.log ((i + 1 + 1 : ℕ) : ℝ) with ha
    set b := Real.log ((i + 1 : ℕ) : ℝ) with hb
    have hb0 : 0 ≤ b := Real.log_natCast_nonneg _
    have haK : a ≤ Real.log K := Real.log_le_log (by positivity) (by exact_mod_cast hiK)
    have hpi := Real.pi_pos
    have hc := cos_mul_sub_le (A := Real.pi * a / Real.log K) (B := Real.pi * b / Real.log K)
      (by positivity) (by gcongr; linarith) (by rw [div_le_iff₀ hL]; gcongr)
    have hsq : logSine K (i + 1 + 1) ^ 2 = 1 / 2 - Real.cos (Real.pi * a / Real.log K) / 2 := by
      rw [logSine, Real.sin_sq_eq_half_sub, ← ha]
      congr 3
      field_simp
    have hgs : g (i + 1) - g i ≤ logSine K (i + 1 + 1) ^ 2 * (a - b) := by
      rw [hsq, hg]
      dsimp only
      rw [← ha, ← hb]
      have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ Real.log K / (2 * Real.pi) by positivity)
      have e : Real.log K / (2 * Real.pi) * (Real.cos (Real.pi * a / Real.log K) *
          (Real.pi * a / Real.log K - Real.pi * b / Real.log K)) =
          Real.cos (Real.pi * a / Real.log K) / 2 * (a - b) := by field_simp
      rw [e] at h
      linarith
    have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h2 : a - b ≤ 2 / ((i : ℝ) + 1 + 1) := h1.trans (by
      rw [div_le_div_iff₀ hi1 (by positivity)]
      linarith [i.cast_nonneg (α := ℝ)])
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (logSine K (i + 1 + 1)))
    push_cast
    calc (g (i + 1) - g i) / 2 ≤ logSine K (i + 1 + 1) ^ 2 * (2 / ((i : ℝ) + 1 + 1)) / 2 := by
          linarith
      _ = _ := by ring
  have hsum := sum_le_sum hstep
  rw [← sum_div, sum_range_sub, hg] at hsum
  dsimp only at hsum
  have hK1 : K - 1 + 1 = K := by omega
  rw [hK1, show Real.pi * Real.log K / Real.log K = Real.pi by field_simp, Real.sin_pi] at hsum
  simp only [zero_add, Nat.cast_one, Real.log_one, mul_zero, zero_div, Real.sin_zero, sub_zero] at hsum
  calc Real.log K / 4 = Real.log K / 2 / 2 := by ring
    _ ≤ _ := hsum
    _ ≤ ∑ i ∈ range (K - 1 + 1), logSine K (i + 1) ^ 2 / ((i : ℝ) + 1) := by
        rw [sum_range_succ' _ (K - 1)]
        have : 0 ≤ logSine K (0 + 1) ^ 2 / (((0 : ℕ) : ℝ) + 1) := by positivity
        linarith
    _ = _ := by rw [hK1]

/-! ### The first family -/

/-- `z_i² = (K + 2)/(i (K + 1 + i))`. -/
noncomputable def growthWeight (K i : ℕ) : ℝ := √(((K : ℝ) + 2) / (i * (K + 1 + i)))

lemma growth_row {K i : ℕ} (hi : i + 2 ≤ K) :
    closingX 2 K (i + 1) * growthWeight K (i + 1) =
        √(4 * (K + 2) * ((K : ℝ) - (i + 1)) * (i + 2)) ∧
      closingD 2 K (i + 1 + 1) * growthWeight K (i + 1 + 1) =
        √(4 * (K + 2) * ((K : ℝ) - (i + 1)) * (i + 2)) := by
  have hK : (i : ℝ) + 2 ≤ K := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have h1 : (0 : ℝ) < (K : ℝ) - (i + 1) := by linarith
  have h2 : (0 : ℝ) < K := by linarith
  have h3 : 0 ≤ ((K : ℝ) + 1) ^ 2 - ((i + 1 + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  constructor
  · rw [closingX, growthWeight, abs_two, mul_assoc, ← Real.sqrt_mul (by push_cast; positivity),
      show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    congr 1
    push_cast
    field_simp
    ring
  · rw [closingD, growthWeight, abs_two, mul_assoc, mul_assoc, ← Real.sqrt_mul h3, ← mul_assoc]
    refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 ?_ |>.symm
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (mul_nonneg h3 (by push_cast; positivity))]
    push_cast
    field_simp
    ring

/-- **Theorem 7.4 (sublinear growth in the largest spin)**, the family `(1/2; j - 1/2, j; j, j)`,
`K = 2j`. -/
theorem qmin_growth_half {K : ℕ} (hK : 2 ≤ K) :
    qmin (gridMatrix 2 2 1 (K - 1) K K K) ≤
      2 * Real.pi * √(K * (2 * K + 1) * (Real.log K + Real.pi ^ 2 / 6)) / √(Real.log K ^ 3) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hL : 0 < Real.log K := Real.log_pos (by linarith)
  have hpi := Real.pi_pos
  obtain ⟨e, he⟩ := closingMatrix_eq_jacobi 2 2 (N := K) (by omega)
  change qmin (closingMatrix 2 2 K) ≤ _
  rw [← qmin_submatrix e, he]
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, z = fun i => if i ≤ K then
    (-1) ^ i * (growthWeight K i * logSine K i) else 0 := ⟨_, rfl⟩
  have hz0 : z 0 = 0 := by simp [hz, logSine]
  have hzs : ∀ i, 2 * K < 2 * i → z i = 0 := fun i hi => by
    rw [hz]; exact ite_eq_right (by omega)
  have hzi : ∀ i, i ≤ K → z i = (-1) ^ i * (growthWeight K i * logSine K i) := fun i hi => by
    rw [hz]; exact ite_eq_left hi
  -- the norm
  have hnorm : ((K : ℝ) + 2) / (2 * K + 1) * (Real.log K / 4) ≤ ∑ i, oddVec (2 * K) z i ^ 2 := by
    rw [sum_sq_oddVec _ _ hz0, show 2 * K / 2 + 1 = K + 1 by omega, sum_range_succ', hz0]
    refine (mul_le_mul_of_nonneg_left (logSine_mass hK) (by positivity)).trans ?_
    rw [mul_sum, zero_pow two_ne_zero, add_zero]
    refine sum_le_sum fun i hi => ?_
    have hiK : i + 1 ≤ K := mem_range.1 hi
    have hiK' : (i : ℝ) + 1 ≤ K := by exact_mod_cast hiK
    rw [hzi _ hiK, mul_pow, ← pow_mul, mul_comm (i + 1), pow_mul, neg_one_sq, one_pow, one_mul,
      mul_pow, growthWeight, Real.sq_sqrt (by positivity)]
    push_cast
    rw [div_mul_div_comm, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith [i.cast_nonneg (α := ℝ)]
  have hne : oddVec (2 * K) z ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    have : 0 < ((K : ℝ) + 2) / (2 * K + 1) * (Real.log K / 4) := by positivity
    simp only [Pi.zero_apply, zero_pow two_ne_zero, sum_const_zero] at hnorm
    linarith
  -- the image
  have himg : ∑ i, (jacobi (2 * K) (closingLink 2 2 K) *ᵥ oddVec (2 * K) z) i ^ 2 ≤
      4 * (K + 2) * K * ((Real.pi / (2 * Real.log K)) ^ 2 * (Real.log K + Real.pi ^ 2 / 6)) := by
    rw [sum_sq_jacobi_oddVec _ hz0 hzs, show (2 * K + 1) / 2 = (K - 1) + 1 by omega, sum_range_succ',
      hz0, hzi (0 + 1) (by omega), logSine_one]
    simp only [mul_zero, add_zero, zero_pow two_ne_zero]
    refine le_trans (sum_le_sum fun i hi => ?_)
      ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (logSine_dirichlet hK) (by positivity)))
    have hiK : i + 2 ≤ K := by have := mem_range.1 hi; omega
    have hiK' : (i : ℝ) + 2 ≤ K := by exact_mod_cast hiK
    have h0 : (0 : ℝ) ≤ i := i.cast_nonneg
    obtain ⟨r1, r2⟩ := growth_row hiK
    rw [closingLink_even, closingLink_odd, hzi _ (by omega), hzi _ (by omega)]
    have e1 : closingX 2 K (i + 1) * ((-1) ^ (i + 1) * (growthWeight K (i + 1) * logSine K (i + 1))) +
        closingD 2 K (i + 1 + 1) *
          ((-1) ^ (i + 1 + 1) * (growthWeight K (i + 1 + 1) * logSine K (i + 1 + 1))) =
        (-1) ^ (i + 1 + 1) * (√(4 * (K + 2) * ((K : ℝ) - (i + 1)) * (i + 2)) *
          (logSine K (i + 1 + 1) - logSine K (i + 1))) := by
      rw [pow_succ (-1 : ℝ) (i + 1)]
      linear_combination (-1) ^ (i + 1) * logSine K (i + 1) * r1 -
        (-1) ^ (i + 1) * logSine K (i + 1 + 1) * r2
    rw [e1, mul_pow, ← pow_mul, mul_comm (i + 1 + 1), pow_mul, neg_one_sq, one_pow, one_mul, mul_pow,
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine qmin_le_of_test_vector (jacobi_isHermitian _ _) (injective_jacobi_even ⟨K, by ring⟩
    fun k h2 hodd => (closingLink_pos two_ne_zero two_ne_zero k hodd.pos h2).ne') hne
    (by positivity) (himg.trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))
  have s1 := Real.sq_sqrt (show 0 ≤ (K : ℝ) * (2 * K + 1) * (Real.log K + Real.pi ^ 2 / 6) by positivity)
  have s2 := Real.sq_sqrt (show 0 ≤ Real.log K ^ 3 by positivity)
  rw [div_pow (2 * Real.pi * _) (√(Real.log K ^ 3)), mul_pow (2 * Real.pi) (√_), s1, s2]
  field_simp
  ring

/-- **Theorem 7.4**, the consequence: `q_min ln M / M` is bounded along the family, `M = 2j`. -/
theorem qmin_growth_half_bounded : ∃ C : ℝ, ∀ K : ℕ, 2 ≤ K →
    qmin (gridMatrix 2 2 1 (K - 1) K K K) * Real.log K / K ≤ C := by
  refine ⟨2 * Real.pi * √(3 * (1 + Real.pi ^ 2 / 6 / Real.log 2)), fun K hK => ?_⟩
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hL : 0 < Real.log K := Real.log_pos (by linarith)
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLK : Real.log 2 ≤ Real.log K := Real.log_le_log (by norm_num) hK'
  have hpi := Real.pi_pos
  have hK0 : (0 : ℝ) < K := by linarith
  rw [div_le_iff₀ hK0]
  refine (mul_le_mul_of_nonneg_right (qmin_growth_half hK) hL.le).trans ?_
  have h1 : √(K * (2 * K + 1) * (Real.log K + Real.pi ^ 2 / 6)) ≤
      √(3 * (1 + Real.pi ^ 2 / 6 / Real.log 2)) * (K * √(Real.log K)) := by
    rw [show (K : ℝ) * √(Real.log K) = √(K ^ 2 * Real.log K) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK0.le], ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h2 : Real.log K + Real.pi ^ 2 / 6 ≤ (1 + Real.pi ^ 2 / 6 / Real.log 2) * Real.log K := by
      have : Real.pi ^ 2 / 6 / Real.log 2 * Real.log 2 ≤ Real.pi ^ 2 / 6 / Real.log 2 * Real.log K := by
        gcongr
      rw [div_mul_cancel₀ _ hL2.ne'] at this
      linarith
    calc (K : ℝ) * (2 * K + 1) * (Real.log K + Real.pi ^ 2 / 6)
        ≤ 3 * K ^ 2 * ((1 + Real.pi ^ 2 / 6 / Real.log 2) * Real.log K) := by
          refine mul_le_mul ?_ h2 (by positivity) (by positivity)
          nlinarith
      _ = _ := by ring
  have h3 : √(Real.log K ^ 3) = Real.log K * √(Real.log K) := by
    rw [show Real.log K ^ 3 = Real.log K ^ 2 * Real.log K by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hL.le]
  have hs : 0 < √(Real.log K) := Real.sqrt_pos.2 hL
  rw [h3]
  calc 2 * Real.pi * √(K * (2 * K + 1) * (Real.log K + Real.pi ^ 2 / 6)) /
        (Real.log K * √(Real.log K)) * Real.log K
      = 2 * Real.pi / √(Real.log K) * √(K * (2 * K + 1) * (Real.log K + Real.pi ^ 2 / 6)) := by
        field_simp
    _ ≤ 2 * Real.pi / √(Real.log K) *
        (√(3 * (1 + Real.pi ^ 2 / 6 / Real.log 2)) * (K * √(Real.log K))) := by gcongr
    _ = _ := by field_simp

/-- **Theorem 7.4**, the consequence: `q_min / j_max → 0` along the family. -/
theorem qmin_growth_half_tendsto :
    Tendsto (fun K : ℕ => qmin (gridMatrix 2 2 1 (K - 1) K K K) / (K / 2)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := qmin_growth_half_bounded
  have hlog : Tendsto (fun K : ℕ => 2 * C / Real.log K) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  refine squeeze_zero' ?_ ?_ hlog
  · filter_upwards with K
    refine div_nonneg (Real.sInf_nonneg ?_) (by positivity)
    rintro _ ⟨μ, -, -, rfl⟩
    exact abs_nonneg μ
  · filter_upwards [eventually_ge_atTop 2] with K hK
    have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hL : 0 < Real.log K := Real.log_pos (by linarith)
    have h := hC K hK
    rw [div_le_iff₀ (by linarith)] at h
    rw [div_le_div_iff₀ (by linarith) hL]
    linarith

end VolumeGap
