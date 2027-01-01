/-
"Two Reflections at Fixed Common Spin", the high end: the explicit solution `psi = cosh t · phi`: the equation (D), the raising operator, and a bound near the cap
that is uniform in `p` (`CAP.md`, Sections 1 and 2).
-/
import TwoReflections.RightCap

namespace TwoReflections.Right.Sph

open Complex MeasureTheory Set Filter Topology Polynomial Alg

noncomputable def zz (S : ℕ) (p : ℝ) : ℂ := 1 + S / 2 - I * p

theorem zz_re (al be : ℕ) (p : ℝ) : (zz (al + be) p).re = (al + be) / 2 + 1 := by
  have e : zz (al + be) p = ((1 + (al + be) / 2 : ℝ) : ℂ) + ((-p : ℝ) : ℂ) * I := by rw [zz]; push_cast; ring
  rw [e, add_re, re_ofReal_mul, I_re, ofReal_re]; ring

theorem zz_succ (al be : ℕ) (p : ℝ) : zz (al + 1 + (be + 1)) p = zz (al + be) p + 1 := by simp only [zz]; push_cast; ring

theorem zz_ne (S : ℕ) (p : ℝ) : zz S p ≠ 0 := fun h => by
  have h1 := zz_re S 0 p
  rw [add_zero, h, zero_re] at h1
  push_cast at h1
  have : (0 : ℝ) ≤ S := by positivity
  linarith

noncomputable def psi (al be : ℕ) (k p t : ℝ) (n : ℕ) : ℂ := Real.cosh t * phi al be k (zz (al + be) p) t n
noncomputable def psiT (al be : ℕ) (k p t : ℝ) (n : ℕ) : ℂ :=
  Real.sinh t * phi al be k (zz (al + be) p) t n + Real.cosh t * phiT al be k (zz (al + be) p) t n

theorem parity {lam : ℤ} {S : ℕ} (h : (lam - S) % 2 = 0) : cexp (-(I * ((lam / 2 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ S = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, lam = S + 2 * m := ⟨(lam - S) / 2, by omega⟩
  have e : -(I * ((lam / 2 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = (S : ℕ) * (-(Real.pi * I)) + ((-m : ℤ) : ℂ) * (2 * Real.pi * I) := by rw [hm]; push_cast; ring
  rw [e, exp_add, exp_int_mul_two_pi_mul_I, exp_nat_mul, exp_neg, exp_pi_mul_I, mul_one, ← mul_pow]
  norm_num

variable {al be : ℕ} {k : ℝ}

theorem hasDerivAt_psi (p : ℝ) (n : ℕ) (t : ℝ) : HasDerivAt (fun t => psi al be k p t n) (psiT al be k p t n) t :=
  ((Real.hasDerivAt_cosh t).ofReal_comp.mul (hasDerivAt_phi (zz_re al be p) n t))

theorem natDegree_ker (a b a' b' : ℂ) : (Alg.ker al be a b a' b').natDegree ≤ al + be := by
  have h1 : (fA a b).natDegree ≤ 1 := by unfold fA; compute_degree
  have h2 : (fB a' b').natDegree ≤ 1 := by unfold fB; compute_degree
  refine natDegree_mul_le.trans (add_le_add ?_ ?_)
  · exact natDegree_pow_le.trans (by nlinarith)
  · exact natDegree_pow_le.trans (by nlinarith)

theorem psi_zero (p t : ℝ) (n : ℕ) (h : al + be < n) : psi al be k p t n = 0 := by
  have : ∀ t τ θ, (kerS al be t τ θ).coeff n = 0 := fun t τ θ => coeff_eq_zero_of_natDegree_lt ((natDegree_ker _ _ _ _).trans_lt h)
  simp [psi, phi, ip, sph, wt, this]

theorem psi_eqD (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ (al + be) = 1) (p : ℝ) {t : ℝ} (ht : 0 < t) :
    EqD (al + be) k t (((al : ℝ) - be) * p) (psi al be k p t) (psiT al be k p t) := by
  intro n
  have h := phi_cap (zz_re al be p) hk t n
  have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sinh_pos_iff.2 ht).ne'
  have hc : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos t).ne'
  have e : ((al : ℂ) - be) * (2 + al + be - 2 * zz (al + be) p) = 2 * (I * ((al - be) * p)) := by rw [zz]; push_cast; ring
  rw [e] at h
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hs) hc) ?_
  rcases n with _ | n
  · simp only [sR, sP, sh, sU, sZ, psi, psiT, qq] at h ⊢
    push_cast at h hs hc ⊢
    field_simp
    linear_combination (1 / 2 : ℂ) * h
  · simp only [sR, sP, sh, sV, sU, sZ, psi, psiT, qq] at h ⊢
    push_cast at h hs hc ⊢
    field_simp
    linear_combination (1 / 2 : ℂ) * h

theorem psi_raise (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ (al + be) = 1) (p : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    2 * zz (al + be) p * psi (al + 1) (be + 1) k p t n =
      (sh (sh (psiT al be k p t)) n - psiT al be k p t n) - Real.tanh t * (sh (sh (psi al be k p t)) n - psi al be k p t n) +
      k * (Real.sinh t)⁻¹ * (sh (sh (psi al be k p t)) n + psi al be k p t n) -
      (Real.tanh t)⁻¹ / 2 * (sh (sh (sZ (al + be) (psi al be k p t))) n + sZ (al + be) (psi al be k p t) n) -
      Real.tanh t * sh (sP (al + be) (psi al be k p t)) n := by
  have h := phi_raise (zz_re al be p) hk t n
  have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sinh_pos_iff.2 ht).ne'
  have hc : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos t).ne'
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hs) hc) ?_
  simp only [psi, zz_succ, ofReal_inv]
  rw [show (4 * Real.sinh t * Real.cosh t : ℂ) * (2 * zz (al + be) p * (Real.cosh t * phi (al + 1) (be + 1) k (zz (al + be) p + 1) t n)) =
    Real.cosh t * (2 * zz (al + be) p * (4 * Real.sinh t * Real.cosh t) * phi (al + 1) (be + 1) k (zz (al + be) p + 1) t n) by ring, ← h,
    show (Real.tanh t : ℂ) = Real.sinh t / Real.cosh t by rw [Real.tanh_eq_sinh_div_cosh]; push_cast; ring]
  rcases n with _ | _ | _ | n <;>
  · simp only [sP, sh, sV, sU, sZ, psi, psiT]
    generalize (Real.sinh t : ℂ) = s at hs ⊢
    generalize (Real.cosh t : ℂ) = c at hc ⊢
    push_cast
    field_simp
    ring

/-- The solution is bounded near the cap, uniformly in `p`. -/
theorem psi_bound (al be : ℕ) (k M : ℝ) : ∃ K, 0 ≤ K ∧ ∀ p t n, |t| ≤ M → ‖psi al be k p t n‖ ≤ K := by
  have h1 : ∀ n, ∃ K, 0 ≤ K ∧ ∀ p t, |t| ≤ M → ‖psi al be k p t n‖ ≤ K := fun n => by
    have hn := niceP_kerS al be n
    obtain ⟨K, hK, h⟩ := hn.2 M
    refine ⟨Real.cosh M * (K * Real.exp M * ∫ x : ℝ × ℝ, (1 + x.1 ^ 2)⁻¹ ∂mu),
      mul_nonneg (Real.cosh_pos _).le (mul_nonneg (by positivity) (integral_nonneg fun x => by positivity)), fun p t ht => ?_⟩
    rw [psi, norm_mul, norm_real, Real.norm_of_nonneg (Real.cosh_pos t).le]
    refine mul_le_mul (Real.cosh_le_cosh.2 (ht.trans (le_abs_self M))) (norm_sph_le fun τ θ => ?_) (norm_nonneg _) (Real.cosh_pos _).le
    have hs := size_pos t τ θ
    rw [wt, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs, neg_re, zz_re,
      show -(I * k * θ) = ((-(k * θ) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
    calc _ ≤ K * size t τ θ ^ (((al : ℝ) + be) / 2) * size t τ θ ^ (-(((al : ℝ) + be) / 2 + 1)) := by gcongr; exact h t τ θ ht
      _ = K * (size t τ θ)⁻¹ := by rw [mul_assoc, ← Real.rpow_add hs, ← Real.rpow_neg_one]; ring_nf
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (size_inv_le ht τ θ) hK
  choose K hK h using h1
  refine ⟨∑ n ∈ Finset.range (al + be + 1), K n, Finset.sum_nonneg fun n _ => hK n, fun p t n ht => ?_⟩
  rcases lt_or_ge (al + be) n with hn | hn
  · rw [psi_zero p t n hn, norm_zero]; exact Finset.sum_nonneg fun n _ => hK n
  · exact (h n p t ht).trans (Finset.single_le_sum (fun n _ => hK n) (Finset.mem_range.2 (by omega)))

end TwoReflections.Right.Sph
