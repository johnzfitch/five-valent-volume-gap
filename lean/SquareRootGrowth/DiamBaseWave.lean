/-
"Square-root growth for four outer spins of bounded diameter", Section 5, **Lemma (wave)**: the rows of the Chebyshev
polynomials `U_t(C)` of the chain have `ℓ⁸` norm `O((1 + t)^{1/8})`. Dyadic decomposition of the angle, with the sup
bound and Bessel's inequality on each piece.
-/
import SquareRootGrowth.DiamBaseKer

namespace SquareRootGrowth.Diam.Wave

open MeasureTheory (volume)
open intervalIntegral Finset Polynomial

variable {M : ℕ}

lemma pow8_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 8 ≤ 8 / 5 * a ^ 8 + 16 ^ 7 * b ^ 8 := by
  have h := (convexOn_pow 8 (𝕜 := ℝ)).2 (show 16 / 15 * a ∈ Set.Ici 0 by simp; positivity)
    (show 16 * b ∈ Set.Ici 0 by simp; positivity) (show (0 : ℝ) ≤ 15 / 16 by norm_num) (show (0 : ℝ) ≤ 1 / 16 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 15 / 16 * (16 / 15 * a) + 1 / 16 * (16 * b) = a + b by ring] at h
  refine h.trans ?_
  have h1 : 0 ≤ a ^ 8 := by positivity
  rw [mul_pow, mul_pow]
  norm_num
  linarith

/-- Dyadic pieces add up in `ℓ⁸`. -/
lemma dyad {B : ℝ} (_hB : 0 ≤ B) (A : Finset ℤ) (x : ℕ → ℤ → ℝ) (R : ℕ) (h1 : ∀ r < R, ∀ y, |x r y| ≤ B)
    (h2 : ∀ r < R, ∑ y ∈ A, x r y ^ 2 ≤ B ^ 2 * 2 ^ r) :
    ∑ y ∈ A, |∑ r ∈ range R, x r y| ^ 8 ≤ 3 * 16 ^ 7 * B ^ 8 * 2 ^ R := by
  induction R with
  | zero => simp; positivity
  | succ R ih =>
    have ih := ih (fun r hr => h1 r (by omega)) (fun r hr => h2 r (by omega))
    have h3 : ∑ y ∈ A, |x R y| ^ 8 ≤ B ^ 8 * 2 ^ R := by
      calc _ ≤ ∑ y ∈ A, B ^ 6 * x R y ^ 2 := sum_le_sum fun y _ => by
            have := pow_le_pow_left₀ (abs_nonneg _) (h1 R (by omega) y) 6
            calc |x R y| ^ 8 = |x R y| ^ 6 * |x R y| ^ 2 := by ring
              _ ≤ B ^ 6 * |x R y| ^ 2 := by gcongr
              _ = _ := by rw [sq_abs]
        _ = B ^ 6 * ∑ y ∈ A, x R y ^ 2 := (mul_sum _ _ _).symm
        _ ≤ B ^ 6 * (B ^ 2 * 2 ^ R) := by gcongr; exact h2 R (by omega)
        _ = _ := by ring
    calc _ ≤ ∑ y ∈ A, (8 / 5 * |∑ r ∈ range R, x r y| ^ 8 + 16 ^ 7 * |x R y| ^ 8) := sum_le_sum fun y _ => by
          rw [sum_range_succ]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 8).trans (pow8_add (abs_nonneg _) (abs_nonneg _))
      _ = 8 / 5 * ∑ y ∈ A, |∑ r ∈ range R, x r y| ^ 8 + 16 ^ 7 * ∑ y ∈ A, |x R y| ^ 8 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 8 / 5 * (3 * 16 ^ 7 * B ^ 8 * 2 ^ R) + 16 ^ 7 * (B ^ 8 * 2 ^ R) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ B ^ 8 * 2 ^ R := by positivity
          rw [pow_succ (2 : ℝ) R]; linarith

/-- The end points of the pieces. -/
noncomputable def ep (r : ℕ) : ℝ := Real.pi / 2 ^ (r + 1)

lemma ep_pos (r : ℕ) : 0 < ep r := by unfold ep; positivity
lemma ep_half (r : ℕ) : ep r = 2 * ep (r + 1) := by unfold ep; rw [pow_succ 2 (r + 1)]; field_simp
lemma ep_le (r : ℕ) : ep r ≤ Real.pi / 2 := by
  unfold ep
  have : (2 : ℝ) ^ 1 ≤ 2 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_one] at this
  gcongr

lemma split_half {f : ℝ → ℝ} (hf : Continuous f) (R : ℕ) :
    ∫ θ in (0 : ℝ)..ep 0, f θ = ∑ r ∈ range R, (∫ θ in ep (r + 1)..ep r, f θ) + ∫ θ in (0 : ℝ)..ep R, f θ := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [ih, sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (ep (R + 1)))
      (hf.intervalIntegrable _ (ep R))]
    ring

/-- The bound of one piece. -/
noncomputable def bM (M : ℕ) : ℝ := cM M * Real.pi + kM M

lemma half_bound (t : ℕ) (z : ℤ) (A : Finset ℤ) :
    ∑ y ∈ A, |∫ θ in (0 : ℝ)..ep 0, ph M z θ * ph M y θ * ch t θ| ^ 8 ≤ 3 * 16 ^ 7 * bM M ^ 8 * (2 * (t + 1)) := by
  have hc := cM_pos M; have hκ := kM_pos M; have hπ := Real.pi_pos
  have hB : 0 ≤ bM M := by unfold bM; positivity
  have hB2 : 2 * kM M * cM M * Real.pi ≤ bM M ^ 2 := by unfold bM; nlinarith [sq_nonneg (cM M * Real.pi), sq_nonneg (kM M)]
  have hB1 : cM M * Real.pi ≤ bM M := by unfold bM; linarith
  set R := Nat.log 2 (t + 1) with hR
  have hR1 : (2 : ℝ) ^ R ≤ t + 1 := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero t)
  have hR2 : (t : ℝ) + 1 ≤ 2 ^ (R + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (t + 1)).le
  let x : ℕ → ℤ → ℝ := fun r y => if r < R then ∫ θ in ep (r + 1)..ep r, ph M z θ * ph M y θ * ch t θ
    else ∫ θ in (0 : ℝ)..ep R, ph M z θ * ph M y θ * ch t θ
  have hsum : ∀ y, ∫ θ in (0 : ℝ)..ep 0, ph M z θ * ph M y θ * ch t θ = ∑ r ∈ range (R + 1), x r y := fun y => by
    have hcont : Continuous fun θ => ph M z θ * ph M y θ * ch t θ := ((ph_cont z).mul (ph_cont y)).mul (ch_cont t)
    rw [split_half hcont R, sum_range_succ]
    congr 1
    · exact sum_congr rfl fun r hr => by simp only [x]; rw [ite_eq_left (mem_range.1 hr)]
    · simp only [x]; rw [ite_eq_right (lt_irrefl _)]
  have hp : ∀ r < R + 1, (∀ y, |x r y| ≤ bM M) ∧ ∑ y ∈ A, x r y ^ 2 ≤ bM M ^ 2 * 2 ^ r := by
    intro r hr
    have h2 : (0 : ℝ) < 2 ^ r := by positivity
    have hK : kM M * cM M * Real.pi * 2 ^ r ≤ bM M ^ 2 * 2 ^ r := by
      have : 0 < kM M * cM M * Real.pi := by positivity
      gcongr; linarith
    by_cases hr' : r < R
    · have he : ep (r + 1) = Real.pi / (4 * 2 ^ r) := by unfold ep; congr 1; ring
      have hl : ep r - ep (r + 1) = Real.pi / (4 * 2 ^ r) := by have := ep_half r; linarith
      have h := piece (M := M) (a := ep (r + 1)) (b := ep r) (H := 2 * 2 ^ r) (ep_pos (r + 1)).le (by have := ep_half r; have := ep_pos (r + 1); linarith)
        (by have := ep_le r; linarith) (t : ℤ) z (by positivity) (fun θ hθ => by
          have hθ0 := (ep_pos (r + 1)).trans_le hθ.1
          have h3 := Real.mul_le_sin hθ0.le (hθ.2.trans (ep_le r))
          have h4 : 1 / (2 * 2 ^ r) ≤ Real.sin θ := by
            refine le_trans ?_ h3
            calc (1 : ℝ) / (2 * 2 ^ r) = 2 / Real.pi * ep (r + 1) := by rw [he]; field_simp; norm_num
              _ ≤ _ := by gcongr; exact hθ.1
          have h5 := ch_sin t θ
          rw [abs_of_pos (lt_of_lt_of_le (by positivity) h4)] at h5
          have h6 := (mul_le_mul_of_nonneg_left h4 (abs_nonneg (ch t θ))).trans h5
          rw [mul_one_div, div_le_one (by positivity)] at h6
          exact h6) A
      rw [hl] at h
      simp only [x, hr', ite_true]
      refine ⟨fun y => (h.1 y).trans ?_, h.2.trans ?_⟩
      · calc _ = cM M * Real.pi / 2 := by field_simp; norm_num
          _ ≤ _ := by have : 0 < cM M * Real.pi := by positivity
                      linarith
      · refine le_trans (le_of_eq ?_) hK
        field_simp; norm_num
    · obtain rfl : r = R := by omega
      have h := piece (M := M) (a := 0) (b := ep R) (H := (t : ℝ) + 1) le_rfl (ep_pos R).le (by have := ep_le R; linarith) (t : ℤ) z
        (by positivity) (fun θ _ => ch_le t θ) A
      rw [sub_zero] at h
      have h8 : 0 ≤ ((t : ℝ) + 1) * ep R := mul_nonneg (by positivity) (ep_pos R).le
      have h7 : ((t : ℝ) + 1) * ep R ≤ Real.pi := by
        unfold ep; rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]; gcongr
      simp only [x, hr', ite_false]
      refine ⟨fun y => (h.1 y).trans ?_, h.2.trans ?_⟩
      · calc _ = cM M * (((t : ℝ) + 1) * ep R) := by ring
          _ ≤ cM M * Real.pi := by gcongr
          _ ≤ _ := hB1
      · calc _ = kM M * cM M * ((t : ℝ) + 1) * (((t : ℝ) + 1) * ep R) := by ring
          _ ≤ kM M * cM M * 2 ^ (R + 1) * Real.pi := by gcongr
          _ = 2 * kM M * cM M * Real.pi * 2 ^ R := by rw [pow_succ]; ring
          _ ≤ _ := by gcongr
  simp only [hsum]
  refine (dyad hB A x (R + 1) (fun r hr => (hp r hr).1) fun r hr => (hp r hr).2).trans ?_
  have : (2 : ℝ) ^ (R + 1) ≤ 2 * (t + 1) := by rw [pow_succ]; linarith
  gcongr

lemma refl_half (t : ℕ) (z y : ℤ) : |∫ θ in ep 0..Real.pi, ph M z θ * ph M y θ * ch t θ| =
    |∫ θ in (0 : ℝ)..ep 0, ph M z θ * ph M y θ * ch t θ| := by
  have hph : ∀ z θ, ∃ e : ℤ, ph M z (Real.pi - θ) = (e.negOnePow : ℝ) * ph M z θ ∧ e = z := fun z θ => by
    refine ⟨z, ?_, rfl⟩
    by_cases hz : z < 0
    · rw [ph_neg hz, ph_neg hz, mul_zero]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
      rw [ph_nat, ph_nat, Real.sin_pi_sub, Real.cos_pi_sub]
      unfold uf
      rw [Q_neg, Int.negOnePow_def]; simp; ring
  have hch : ∀ θ, ch t (Real.pi - θ) = ((t : ℤ).negOnePow : ℝ) * ch t θ := fun θ => by
    unfold ch; rw [Real.cos_pi_sub, Chebyshev.U_eval_neg]
  have h1 : ∫ θ in ep 0..Real.pi, ph M z θ * ph M y θ * ch t θ =
      ∫ θ in (0 : ℝ)..ep 0, ph M z (Real.pi - θ) * ph M y (Real.pi - θ) * ch t (Real.pi - θ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun θ => ph M z θ * ph M y θ * ch t θ)]
    congr 1
    · unfold ep; simp; ring
    · simp
  have h2 : ∀ θ, ph M z (Real.pi - θ) * ph M y (Real.pi - θ) * ch t (Real.pi - θ) =
      ((z.negOnePow : ℝ) * (y.negOnePow : ℝ) * ((t : ℤ).negOnePow : ℝ)) * (ph M z θ * ph M y θ * ch t θ) := fun θ => by
    obtain ⟨_, e1, rfl⟩ := hph z θ
    obtain ⟨_, e2, rfl⟩ := hph y θ
    rw [e1, e2, hch]; ring
  rw [h1]; simp only [h2]
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_mul, abs_mul]
  have h3 : ∀ e : ℤ, |(e.negOnePow : ℝ)| = 1 := fun e => by
    rcases Int.units_eq_one_or e.negOnePow with h | h <;> rw [h] <;> simp
  rw [h3, h3, h3]; ring

/-- The constant of the row bound. -/
noncomputable def cW (M : ℕ) : ℝ := 256 * (3 * 16 ^ 7 * bM M ^ 8 * 2) / kM M ^ 8

lemma cW_pos (M : ℕ) : 0 < cW M := by
  have := cM_pos M; have := kM_pos M; have := Real.pi_pos
  unfold cW bM; positivity

/-- **Lemma (wave).** The row bound, uniformly in the row `z`. -/
theorem wave (t : ℕ) (z : ℤ) (A : Finset ℤ) : ∑ y ∈ A, |ker M t z y| ^ 8 ≤ cW M * (t + 1) := by
  have hκ := kM_pos M
  have h := half_bound (M := M) t z A
  have h1 : ∀ y, |ker M t z y| ^ 8 ≤ 256 / kM M ^ 8 * |∫ θ in (0 : ℝ)..ep 0, ph M z θ * ph M y θ * ch t θ| ^ 8 := fun y => by
    unfold ker
    rw [← intervalIntegral.integral_add_adjacent_intervals (ker_int (t : ℤ) z y 0 (ep 0)) (ker_int (t : ℤ) z y (ep 0) Real.pi),
      abs_div, abs_of_pos hκ, div_pow, div_mul_eq_mul_div]
    gcongr
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 8).trans (le_of_eq ?_)
    rw [refl_half]; ring
  calc _ ≤ ∑ y ∈ A, 256 / kM M ^ 8 * |∫ θ in (0 : ℝ)..ep 0, ph M z θ * ph M y θ * ch t θ| ^ 8 := sum_le_sum fun y _ => h1 y
    _ = 256 / kM M ^ 8 * ∑ y ∈ A, |∫ θ in (0 : ℝ)..ep 0, ph M z θ * ph M y θ * ch t θ| ^ 8 := (mul_sum _ _ _).symm
    _ ≤ 256 / kM M ^ 8 * (3 * 16 ^ 7 * bM M ^ 8 * (2 * (t + 1))) := by gcongr
    _ = _ := by unfold cW; ring

end SquareRootGrowth.Diam.Wave
