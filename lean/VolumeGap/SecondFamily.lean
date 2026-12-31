/-
"The Volume Gap at Five-Valent Vertices", Theorem 7.4, second family `(1; j, j, j, j)`.
-/
import VolumeGap.SecondFamilyRows

namespace VolumeGap

open Matrix Finset Module.End

/-! ### FROZEN statement -/

/-- **Theorem 7.4**, second family: along `(1; j, j, j, j)`, `n = 2j + 1`,
`q ≤ 8π n √((ln n + π²/6)/(2 ln³(n - 1)))`. Here `K = 2j ≥ 2`. -/
theorem qmin_growth_one {K : ℕ} (hK : 2 ≤ K) :
    qmin (gridMatrix 2 2 2 K K K K) ≤ 8 * Real.pi * ((K : ℝ) + 1) *
      √((Real.log ((K : ℝ) + 1) + Real.pi ^ 2 / 6) / (2 * Real.log K ^ 3)) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hL : 0 < Real.log K := Real.log_pos (by linarith)
  have hpi := Real.pi_pos
  have hLn : Real.log K ≤ Real.log ((K : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  -- the test vector
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, z = fun i => if i ≤ K then (-1) ^ i * (oneWeight i * logSine K i) else 0 :=
    ⟨_, rfl⟩
  have hz0 : z 0 = 0 := by simp [hz, logSine]
  have hz1 : z 1 = 0 := by simp [hz, logSine_one]
  have hzi : ∀ i, i ≤ K → z i = (-1) ^ i * (oneWeight i * logSine K i) := fun i hi => by
    rw [hz]; exact ite_eq_left hi
  obtain ⟨v, hvd⟩ : ∃ v : ℤ × ℤ → ℝ, v = fun p => if p.1 = p.2 ∧ p.1 % 2 = 0 then z (p.1 / 2).toNat else 0 :=
    ⟨_, rfl⟩
  have hdiag : ∀ i : ℕ, v (2 * (i : ℤ), 2 * (i : ℤ)) = z i := fun i => by
    rw [hvd]
    dsimp only
    rw [ite_eq_left ⟨rfl, by omega⟩]
    congr 1
    omega
  have hdiag' : ∀ i : ℕ, v (2 * (i : ℤ) + 2, 2 * (i : ℤ) + 2) = z (i + 1) := fun i => by
    rw [← hdiag (i + 1)]; push_cast; rw [mul_add, mul_one]
  have hoff : ∀ b c : ℤ, b ≠ c → v (b, c) = 0 := fun b c hbc => by
    rw [hvd]; exact ite_eq_right fun h => hbc h.1
  have hv : ∀ p, p ∉ gridSite 2 K K K K → v p = 0 := by
    rintro ⟨b, c⟩ hp
    by_cases hbc : b = c
    · subst hbc
      rw [hvd]
      beta_reduce
      split_ifs with h
      · rw [mem_gridSite] at hp
        push_cast at hp
        rcases lt_trichotomy b 0 with hb | hb | hb
        · rw [show (b / 2).toNat = 0 by omega, hz0]
        · rw [show (b / 2).toNat = 0 by omega, hz0]
        · rw [hz]; exact ite_eq_right (by omega)
      · rfl
    · exact hoff b c hbc
  set M := gridMatrix 2 2 2 K K K K with hM
  obtain ⟨x, hx⟩ : ∃ x : gridSite 2 K K K K → ℝ, x = fun p : gridSite 2 K K K K => v p := ⟨_, rfl⟩
  have hext : ∀ y : gridSite 2 K K K K → ℝ, ∀ u : ℤ × ℤ → ℝ, (∀ p, p ∉ gridSite 2 K K K K → u p = 0) →
      (∀ p, y p = u p) → ∀ p : gridSite 2 K K K K, (M *ᵥ y) p = gridOp 2 2 2 K K K K u p := by
    intro y u hu hy p
    rw [hM, gridMatrix_mulVec]
    congr 1
    funext q
    by_cases h : q ∈ gridSite 2 K K K K
    · simp only [h, dite_true]; exact hy ⟨q, h⟩
    · simp only [h, dite_false]; exact (hu q h).symm
  -- the norm
  have hnorm : Real.log K / 4 ≤ ∑ p, x p ^ 2 := by
    rw [hx, Finset.sum_coe_sort (gridSite 2 K K K K) (fun p => v p ^ 2), sum_gridSite_one]
    have h2 : 0 ≤ ∑ i ∈ range K, v (2 * (i : ℤ) + 2, 2 * (i : ℤ)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h3 : 0 ≤ ∑ i ∈ range K, v (2 * (i : ℤ), 2 * (i : ℤ) + 2) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ i ∈ range K, logSine K (i + 1) ^ 2 / ((i : ℝ) + 1) ≤
        ∑ i ∈ range K, v (2 * (i : ℤ) + 2, 2 * (i : ℤ) + 2) ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      rw [hdiag', hzi _ (mem_range.1 hi), mul_pow, ← pow_mul, mul_comm (i + 1), pow_mul, neg_one_sq,
        one_pow, one_mul, mul_pow, oneWeight, Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      push_cast
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ i := i.cast_nonneg
      nlinarith
    linarith [logSine_mass hK]
  have hne : x ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    simp only [Pi.zero_apply, zero_pow two_ne_zero, sum_const_zero] at hnorm
    linarith
  -- the image
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ, R = fun i : ℕ => 2 * (gridX 2 K K (2 * (i : ℤ) + 2, 2 * (i : ℤ)) * z i +
    gridD 2 K K (2 * (i : ℤ) + 2, 2 * (i : ℤ) + 2) * z (i + 1)) := ⟨_, rfl⟩
  have hRsum : ∑ i ∈ range K, R i ^ 2 ≤
      16 * ((K : ℝ) + 1) ^ 2 * ((Real.pi / (2 * Real.log K)) ^ 2 * (Real.log K + Real.pi ^ 2 / 6)) := by
    rw [show K = K - 1 + 1 by omega, sum_range_succ', show K - 1 + 1 = K by omega]
    have hR0 : R 0 = 0 := by simp [hR, hz0, hz1]
    rw [hR0, zero_pow two_ne_zero, add_zero]
    refine le_trans (sum_le_sum fun i hi => ?_)
      ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (logSine_dirichlet hK) (by positivity)))
    have hiK : i + 2 ≤ K := by have := mem_range.1 hi; omega
    have hiK' : (i : ℝ) + 2 ≤ K := by exact_mod_cast hiK
    have h0 : (0 : ℝ) ≤ i := i.cast_nonneg
    obtain ⟨r1, r2⟩ := one_row hiK
    have e1 : R (i + 1) = 2 * ((-1) ^ (i + 1 + 1) *
        (√(4 * (((K : ℝ) + 1) ^ 2 - ((i : ℝ) + 2) ^ 2) * (i + 2)) *
          (logSine K (i + 1 + 1) - logSine K (i + 1)))) := by
      rw [hR]
      dsimp only
      rw [hzi _ (by omega), hzi _ (by omega), pow_succ (-1 : ℝ) (i + 1)]
      linear_combination 2 * (-1) ^ (i + 1) * logSine K (i + 1) * r1 -
        2 * (-1) ^ (i + 1) * logSine K (i + 1 + 1) * r2
    rw [e1, mul_pow, mul_pow, ← pow_mul, mul_comm (i + 1 + 1), pow_mul, neg_one_sq, one_pow, one_mul,
      mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (by positivity)),
      ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ 16 * ((K : ℝ) + 1) ^ 2 * (i + 2)) (sq_nonneg _)).trans
      (le_of_eq (mul_assoc _ _ _))
    have : (0 : ℝ) ≤ (i + 2) * (i + 2) ^ 2 := by positivity
    nlinarith
  have himg : ∑ p, (M *ᵥ x) p ^ 2 ≤ 32 * ((K : ℝ) + 1) ^ 2 *
      ((Real.pi / (2 * Real.log K)) ^ 2 * (Real.log K + Real.pi ^ 2 / 6)) := by
    rw [sum_congr rfl fun p _ => by rw [hext x v hv (fun p => by rw [hx]) p],
      Finset.sum_coe_sort (gridSite 2 K K K K) (fun p => gridOp 2 2 2 K K K K v p ^ 2), sum_gridSite_one]
    have d : ∀ i : ℕ, gridOp 2 2 2 K K K K v (2 * (i : ℤ) + 2, 2 * (i : ℤ) + 2) = 0 := fun i => by
      rw [gridOp_apply]
      dsimp only
      rw [hoff _ _ (by omega), hoff _ _ (by omega), hoff _ _ (by omega), hoff _ _ (by omega)]
      ring
    have w1 : ∀ i : ℕ, gridOp 2 2 2 K K K K v (2 * (i : ℤ) + 2, 2 * (i : ℤ)) = R i := fun i => by
      rw [gridOp_wall fun b c hbc => hoff b c (by omega), hdiag, hdiag', hR]
    have w2 : ∀ i : ℕ, gridOp 2 2 2 K K K K v (2 * (i : ℤ), 2 * (i : ℤ) + 2) = R i := fun i => by
      rw [gridOp_wall' fun b c hbc => hoff b c (by omega), hdiag, hdiag', hR]
    simp only [d, w1, w2, zero_pow two_ne_zero, sum_const_zero, zero_add]
    linarith
  -- the kernel
  have hker : ∀ y, M *ᵥ y = 0 → x ⬝ᵥ y = 0 := by
    intro y hy
    obtain ⟨u, hu⟩ : ∃ u : ℤ × ℤ → ℝ, u = fun q => if h : q ∈ gridSite 2 K K K K then y ⟨q, h⟩ else 0 :=
      ⟨_, rfl⟩
    have hu0 : ∀ p, p ∉ gridSite 2 K K K K → u p = 0 := fun p hp => by simp [hu, hp]
    have huy : ∀ p : gridSite 2 K K K K, y p = u p := fun p => by simp [hu]
    have hd := one_ker_diag hu0 fun p hp => by
      rw [← hext y u hu0 huy ⟨p, hp⟩, hy]; rfl
    refine sum_eq_zero fun p _ => ?_
    obtain ⟨⟨b, c⟩, hp⟩ := p
    by_cases hbc : b = c
    · subst hbc
      have hp' := mem_gridSite.1 hp
      push_cast at hp'
      have h2 := hd (b / 2).toNat
      rw [show 2 * ((b / 2).toNat : ℤ) = b by omega] at h2
      rw [huy, h2, mul_zero]
    · rw [hx]
      dsimp only
      rw [hoff b c hbc, zero_mul]
  have hA : 0 ≤ (Real.log ((K : ℝ) + 1) + Real.pi ^ 2 / 6) / (2 * Real.log K ^ 3) := by
    have : 0 < Real.log ((K : ℝ) + 1) := hL.trans_le hLn
    positivity
  have hbound : 32 * ((K : ℝ) + 1) ^ 2 *
      ((Real.pi / (2 * Real.log K)) ^ 2 * (Real.log K + Real.pi ^ 2 / 6)) ≤
      (8 * Real.pi * ((K : ℝ) + 1) *
        √((Real.log ((K : ℝ) + 1) + Real.pi ^ 2 / 6) / (2 * Real.log K ^ 3))) ^ 2 * (Real.log K / 4) := by
    rw [mul_pow _ (√_), Real.sq_sqrt hA]
    calc _ ≤ 32 * ((K : ℝ) + 1) ^ 2 *
        ((Real.pi / (2 * Real.log K)) ^ 2 * (Real.log ((K : ℝ) + 1) + Real.pi ^ 2 / 6)) := by gcongr
      _ = _ := by
        field_simp
        ring
  obtain ⟨μ, hμ, h0, hle⟩ := exists_eigenvalue_of_test_vector (M := M) gridMatrix_isHermitian hne hker
    (by positivity) (himg.trans (hbound.trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))))
  exact (qmin_le_abs hμ h0).trans hle

end VolumeGap
