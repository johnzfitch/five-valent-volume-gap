/-
"Two Reflections at Fixed Common Spin", the high end: the two amplitudes of the explicit solution and the reflection coefficient (`CAP.md`, Sections 3 and 5).
-/
import TwoReflections.RightLift
import TwoReflections.RightFlux
import TwoReflections.RightAlpha
import TwoReflections.RightGamma

namespace TwoReflections.Right.Amp

open Complex Set Filter Topology ComplexConjugate Sph Ode Lead Gam

theorem tendsto_of_cl {f : ℝ → ℝ → ℂ} (h : Cl (1 / 2) 0 f) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) : Tendsto (f p) atTop (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := h.bound
  have h1 : Tendsto (fun t : ℝ => K * Real.exp (-(1 / 2 * t))) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 1 / 2 * t) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).const_mul K
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 1] with t ht using hK p hp t ht

/-- The relation between the two waves of the solution with `J = r`. -/
theorem beta_eq {R n : ℕ} {N : ℤ} (hR : 1 ≤ R) (hn : n ≤ R) (h1 : n < R → N ≤ n) (h2 : 0 < n → n ≤ N)
    (hk : cexp (-(I * ((N - R / 2 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ R = 1) {α β : ℝ → ℂ}
    (h : ∀ j ≤ R, Cl (1 / 2) 0 (fun p t => mono (N - R / 2) p j (R - j) t - wv R α β j p t)) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    β p * conj (lead (N - n).natAbs (n - R / 2) (zz R p)) = conj (α p) * (-1) ^ (R + n) * lead (N - n).natAbs (n - R / 2) (zz R p) := by
  set k : ℝ := N - R / 2 with hkd
  set κ := lead (N - n).natAbs (n - R / 2) (zz R p)
  have hb := baseSol hk p
  choose K hK0 hK using fun j => mono_bound k 1 j (R - j)
  have lim := fun j (hj : j ≤ R) => tendsto_of_cl (h j hj) hp
  have ph := (hb.phase hR hp.1.ne' (K := ∑ j ∈ Finset.range (R + 1), K j) (fun j hj t ht => (hK j p t (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)).trans
    (Finset.single_le_sum (fun j _ => hK0 j) (Finset.mem_range.2 (by omega)))) (α := α p) (β := β p)
    ((lim 0 (Nat.zero_le _)).congr fun t => by rw [wv, ite_eq_left rfl]; push_cast; ring_nf)
    ((lim R le_rfl).congr fun t => by rw [wv, ite_eq_right (by omega), ite_eq_left rfl]; push_cast; ring_nf)
    fun j a b => (lim j b.le).congr fun t => by rw [wv, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]).2
  -- the relation for the component `n`
  have rel : ∀ t > 0, conj (β p) * psi R 0 k p t n = α p * (-1) ^ (R + n) * conj (psi R 0 k p t n) := fun t ht => by
    rw [psi_mono, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ R := by have := Finset.mem_range.1 hj; omega
    have q := ph t ht (R - j) (Nat.sub_le _ _)
    rw [show R + 1 - 1 - j = R - j by omega, Nat.choose_symm hj', show R - (R - j) = j by omega] at *
    have e := xe_swap j (R - j) n
    rw [show j + (R - j) + n = R + n by omega] at e
    rw [e]
    simp only [map_mul, map_natCast, map_intCast]
    push_cast
    linear_combination ((R.choose j : ℂ) * ((-1) ^ (R + n) * (xe j (R - j) n : ℂ))) * q
  obtain ⟨L, hL0, hL⟩ := psi_lead hn h1 h2 p
  set m := (N - n).natAbs
  have cl : Tendsto (fun t : ℝ => psi R 0 k p t n / (t : ℂ) ^ m) (𝓝[>] 0) (𝓝 (R.choose n * κ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := fun t => L * t) (.of_forall fun _ => norm_nonneg _) ?_ ?_)
    · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have ht0 : (t : ℂ) ^ m ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 ht.1.ne')
      have := hL t ⟨ht.1.le, ht.2⟩
      rw [div_sub' ht0, norm_div, norm_pow, norm_real, Real.norm_of_nonneg ht.1.le, div_le_iff₀ (pow_pos ht.1 m), mul_comm ((t : ℂ) ^ m)]
      exact this.trans_eq (by ring)
    · have : Tendsto (fun t : ℝ => L * t) (𝓝 0) (𝓝 (L * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have c1 := cl.const_mul (conj (β p))
  have c2 := ((Complex.continuous_conj.tendsto _).comp cl).const_mul (α p * (-1) ^ (R + n))
  have e := tendsto_nhds_unique (c1.congr' ?_) c2
  · have hC : (R.choose n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hn).ne'
    rw [map_mul, map_natCast] at e
    have e2 : conj (β p) * κ = α p * (-1) ^ (R + n) * conj κ := mul_left_cancel₀ hC (by linear_combination e)
    have e3 := congrArg conj e2
    simpa only [map_mul, conj_conj, map_pow, map_neg, map_one] using e3
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp, map_div₀, map_pow, conj_ofReal]
    rw [← mul_div_assoc, rel t ht, mul_div_assoc]

/-- The number `α` is explicit. -/
theorem alpha_eq {R : ℕ} {k : ℝ} (hR : 1 ≤ R) {α β : ℝ → ℂ} (h : Cl (1 / 2) 0 (fun p t => mono k p 0 (R - 0) t - wv R α β 0 p t)) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    α p = Real.pi * (cexp (-(I * k * Real.pi)) * I ^ R) * (2 ^ (1 - zz R p) / (zz R p - 1)) := by
  have h1 := tendsto_of_cl h hp
  have h2 : Tendsto (fun t => mono k p 0 R t * cexp (I * p * t)) atTop (𝓝 (α p)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_zero_iff_norm_tendsto_zero.1 h1).congr fun t => ?_)
    have e : cexp ((-1 : ℝ) * (I * p * t)) * cexp (I * p * t) = 1 := by rw [← exp_add]; push_cast; ring_nf; simp
    have n1 : ‖cexp (I * p * t)‖ = 1 := by rw [mul_assoc, ← ofReal_mul]; exact norm_expI _
    rw [wv, ite_eq_left rfl, Nat.sub_zero, show mono k p 0 R t * cexp (I * p * t) - α p = (mono k p 0 R t - α p * cexp ((-1 : ℝ) * (I * p * t))) * cexp (I * p * t) by
      linear_combination α p * e, norm_mul, n1, mul_one]
  exact tendsto_nhds_unique h2 (Peak.tendsto_alpha hR k p)

/-- The sign `exp (-iπk) i^R` is real. -/
theorem sign_real {R : ℕ} {N : ℤ} : ∃ ε : ℝ, |ε| = 1 ∧ cexp (-(I * ((N - R / 2 : ℝ) : ℂ) * Real.pi)) * I ^ R = ε := by
  refine ⟨(-1) ^ N.natAbs * (-1) ^ R, by simp [abs_mul], ?_⟩
  have e1 : cexp (-(I * ((N - R / 2 : ℝ) : ℂ) * Real.pi)) = cexp ((-N : ℤ) * (Real.pi * I)) * cexp (R * (Real.pi / 2 * I)) := by rw [← exp_add]; congr 1; push_cast; ring
  have e2 : cexp ((-N : ℤ) * (Real.pi * I)) = (-1) ^ N.natAbs := by
    rw [exp_int_mul, exp_pi_mul_I]
    clear e1
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg N
    · rw [zpow_neg, Int.natAbs_natCast, zpow_natCast, ← inv_pow]; norm_num
    · rw [neg_neg, Int.natAbs_neg, Int.natAbs_natCast, zpow_natCast]
  rw [e1, e2, exp_nat_mul, exp_pi_div_two_mul_I, mul_assoc, ← mul_pow, I_mul_I]; push_cast; rfl

/-- The factor between the solutions with `be` and with `be = 0`. -/
noncomputable def fac (R be : ℕ) (p : ℝ) : ℂ := (-(1 / 2)) ^ be * (conj (pp R be p) / pp R be p)

theorem pp_ne (R be : ℕ) (p : ℝ) : pp R be p ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => zz_ne _ _

theorem norm_fac (R be : ℕ) (p : ℝ) : ‖fac R be p‖ = (1 / 2) ^ be := by
  rw [fac, norm_mul, norm_pow, norm_neg, norm_div (conj (pp R be p)), RCLike.norm_conj, div_self (norm_ne_zero_iff.2 (pp_ne R be p))]; simp

/-- The waves for all `be`. -/
theorem wav_all {R : ℕ} {k K : ℝ} {α β : ℝ → ℂ} (hα : ∀ p ∈ Ioc (0 : ℝ) 1, ‖α p‖ ≤ K) (hβ : ∀ p ∈ Ioc (0 : ℝ) 1, ‖β p‖ ≤ K) (h : Wav k R 0 α β)
    (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ R = 1) (be : ℕ) : Wav k (R + be) be (fun p => fac R be p * α p) (fun p => (-(1 / 2)) ^ be * β p) := by
  induction be with
  | zero => simpa [fac, pp] using h
  | succ be ih =>
    have hle : ((1 : ℝ) / 2) ^ be ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have := Wav.raise (K := K) (fun p hp => ?_) (fun p hp => ?_) ih ?_
    · refine (congrArg₂ (Wav k (R + (be + 1)) (be + 1)) (funext fun p => ?_) (funext fun p => ?_)).mp this
      · have e : conj (pp R (be + 1) p) = conj (pp R be p) * (1 + ((R + be + be : ℕ) : ℂ) / 2 + I * p) := by
          rw [pp, Finset.prod_range_succ, map_mul, conj_zz, pp]; push_cast; ring
        have e' : pp R (be + 1) p = pp R be p * zz (R + be + be) p := by
          rw [pp, Finset.prod_range_succ, pp, show R + 2 * be = R + be + be by ring]
        have := pp_ne R be p
        have := zz_ne (R + be + be) p
        simp only [fac]
        rw [e, e']; field_simp; ring
      · ring
    · rw [norm_mul, norm_fac]
      exact (mul_le_mul hle (hα p hp) (norm_nonneg _) zero_le_one).trans_eq (one_mul K)
    · rw [norm_mul, norm_pow, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
      exact (mul_le_mul hle (hβ p hp) (norm_nonneg _) zero_le_one).trans_eq (one_mul K)
    · rw [show R + be + be = R + 2 * be by ring, pow_add, pow_mul]; simpa using hk

end TwoReflections.Right.Amp
