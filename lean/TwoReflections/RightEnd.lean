/-
"Two Reflections at Fixed Common Spin", the high end: the solution with the incoming amplitude one, uniformly in `0 < p ≤ 1` (`CAP.md`, Section 5).
-/
import TwoReflections.RightAmp
import TwoReflections.RightVec

namespace TwoReflections.Right.Amp

open Complex Set Filter Topology ComplexConjugate Sph Ode Lead Gam

/-- The phase `2^(ip)`. -/
noncomputable def uu (p : ℝ) : ℂ := cexp ((p * Real.log 2 : ℝ) * I)

theorem uu_conj (p : ℝ) : conj (uu p) * uu p = 1 := by
  rw [uu, ← exp_conj, ← exp_add, map_mul, conj_ofReal, conj_I]; ring_nf; simp

theorem norm_uu (p : ℝ) : ‖uu p‖ = 1 := norm_exp_ofReal_mul_I _

/-- `1 / cosh t` is close to `2 exp (-t)`. -/
theorem wave_y {q t : ℝ} (hq : |q| ≤ 1) (ht : 1 ≤ t) : ‖cexp ((q * (Real.log 2 - t) : ℝ) * I) - ((1 / Real.cosh t : ℝ) : ℂ) ^ (q * I)‖ ≤ Real.exp (-t / 2) := by
  have hc := Real.cosh_pos t
  have e1 : ((1 / Real.cosh t : ℝ) : ℂ) ^ (q * I) = cexp ((-(q * Real.log (Real.cosh t)) : ℝ) * I) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log (by positivity), one_div, Real.log_inv]; congr 1; push_cast; ring
  have h2 : Real.cosh t * 2 * Real.exp (-t) = 1 + Real.exp (-t) ^ 2 := by
    have e2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    rw [Real.cosh_eq]; linear_combination e2
  have h3 : Real.log 2 - t + Real.log (Real.cosh t) = Real.log (1 + Real.exp (-t) ^ 2) := by
    rw [← h2, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp]; ring
  have h4 : 0 ≤ Real.log (1 + Real.exp (-t) ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg (Real.exp (-t))])
  have h5 : Real.log (1 + Real.exp (-t) ^ 2) ≤ Real.exp (-t) ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-t) ^ 2 by positivity); linarith
  have h6 : Real.exp (-t) ^ 2 ≤ Real.exp (-t / 2) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  rw [e1]
  have e3 : cexp ((q * (Real.log 2 - t) : ℝ) * I) - cexp ((-(q * Real.log (Real.cosh t)) : ℝ) * I) =
      cexp ((-(q * Real.log (Real.cosh t)) : ℝ) * I) * (cexp (I * (q * (Real.log 2 - t + Real.log (Real.cosh t)) : ℝ)) - 1) := by
    rw [mul_sub (cexp _), ← exp_add, mul_one]; congr 2; push_cast; ring
  rw [e3, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [h3, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h4]
  calc |q| * _ ≤ 1 * Real.exp (-t) ^ 2 := mul_le_mul hq h5 h4 zero_le_one
    _ ≤ _ := by rw [one_mul]; exact h6

theorem norm_y {q t : ℝ} : ‖((1 / Real.cosh t : ℝ) : ℂ) ^ (q * I)‖ = 1 := by
  have hc := Real.cosh_pos t
  rw [norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp

/-- The algebra of the amplitudes. -/
theorem amp_alg {S R be n : ℕ} {lam : ℤ} {N : ℤ} (hS : S = R + 2 * be) (hl : (lam : ℝ) / 2 = N - R / 2) (hn : n ≤ R) (h1 : n < R → N ≤ n) (h2 : 0 < n → n ≤ N)
    {p : ℝ} (hp : p ≠ 0) {a b : ℂ} (ha : a = Real.pi * (cexp (-(I * ((N - R / 2 : ℝ) : ℂ) * Real.pi)) * I ^ R) * (2 ^ (1 - zz R p) / (zz R p - 1)))
    (hb : b * conj (lead (N - n).natAbs (n - R / 2) (zz R p)) = conj a * (-1) ^ (R + n) * lead (N - n).natAbs (n - R / 2) (zz R p)) :
    a ≠ 0 ∧ ‖a‖⁻¹ ≤ 2 ^ ((R : ℝ) / 2) * (R / 2 + |p|) ∧ reflRight S lam R p * (fac R be p * a) = (-1) ^ (R + 1) * uu p ^ 2 * ((-(1 / 2)) ^ be * b) := by
  obtain ⟨ε, hε, he⟩ := sign_real (R := R) (N := N)
  have hz1 : zz R p - 1 = R / 2 - I * p := by rw [zz]; ring
  have z1 : zz R p - 1 ≠ 0 := fun h => hp (by have := congrArg Complex.im h; rw [hz1] at this; simpa using this)
  have two : (2 : ℂ) ^ (1 - zz R p) = (2 ^ (-((R : ℝ) / 2)) : ℝ) * uu p := by
    rw [show 1 - zz R p = ((-((R : ℝ) / 2) : ℝ) : ℂ) + p * I by rw [zz]; push_cast; ring, cpow_add _ _ two_ne_zero, ofReal_cpow zero_le_two, uu,
      cpow_def_of_ne_zero (two_ne_zero) (p * I), show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, ← ofReal_log zero_le_two]
    congr 2; push_cast; ring
  have ha' : a * (zz R p - 1) = ((Real.pi * ε * 2 ^ (-((R : ℝ) / 2)) : ℝ) : ℂ) * uu p := by
    rw [ha, he, two]; push_cast; field_simp
  have hpow : (0 : ℝ) < 2 ^ (-((R : ℝ) / 2)) := by positivity
  have na : ‖a‖ * ‖zz R p - 1‖ = Real.pi * 2 ^ (-((R : ℝ) / 2)) := by
    rw [← norm_mul, ha', norm_mul, norm_uu, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_mul, hε, abs_of_pos Real.pi_pos, abs_of_pos hpow, mul_one]
  have a0 : a ≠ 0 := fun h => by
    rw [h, norm_zero, zero_mul] at na
    exact (mul_pos Real.pi_pos hpow).ne na
  refine ⟨a0, ?_, ?_⟩
  · have hz : ‖zz R p - 1‖ ≤ R / 2 + |p| := by
      rw [hz1]; refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_mul, norm_I, one_mul, norm_real, Complex.norm_natCast, Complex.norm_ofNat, Real.norm_eq_abs]
    have hna := norm_pos_iff.2 a0
    have e : (2 : ℝ) ^ ((R : ℝ) / 2) * 2 ^ (-((R : ℝ) / 2)) = 1 := by rw [← Real.rpow_add two_pos]; simp
    have hpi := Real.pi_gt_three
    rw [inv_le_iff_one_le_mul₀ hna]
    calc (1 : ℝ) ≤ Real.pi := by linarith
      _ = 2 ^ ((R : ℝ) / 2) * (‖a‖ * ‖zz R p - 1‖) := by rw [na]; linear_combination (-Real.pi) * e
      _ ≤ 2 ^ ((R : ℝ) / 2) * (‖a‖ * (R / 2 + |p|)) := by gcongr
      _ = _ := by ring
  · have hr := refl_eq (R := R) hS hl hn h1 h2 hp
    obtain ⟨c, hc, hκ⟩ := lead_eq (R := R) (n := n) (N := N) p
    have κ0 : lead (N - n).natAbs (n - R / 2) (zz R p) ≠ 0 := by
      rw [hκ]
      refine mul_ne_zero (ofReal_ne_zero.2 hc) (div_ne_zero (gg_ne hp) (Gamma_ne_zero_of_re_pos ?_))
      rw [zz_re']; positivity
    set κ := lead (N - n).natAbs (n - R / 2) (zz R p)
    have hc' := congrArg conj ha'
    rw [map_mul, map_mul, conj_ofReal] at hc'
    have hu := uu_conj p
    have P0 := pp_ne R be p
    have ea : a * (zz R p - 1) = conj a * conj (zz R p - 1) * uu p ^ 2 := by
      rw [hc', ha']; linear_combination (-((Real.pi * ε * 2 ^ (-((R : ℝ) / 2)) : ℝ) : ℂ) * uu p) * hu
    have c1 : conj (zz R p - 1) ≠ 0 := (map_ne_zero _).2 z1
    have c2 : conj κ ≠ 0 := (map_ne_zero _).2 κ0
    have goal' : reflRight S lam R p * (conj (pp R be p) * a) = (-1) ^ (R + 1) * uu p ^ 2 * (pp R be p * b) := by
      refine mul_right_cancel₀ (mul_ne_zero c1 c2) ?_
      have s : ((-1 : ℂ) ^ R) * (-1) ^ R = 1 := by rw [← mul_pow]; simp
      rw [pow_succ]
      rw [pow_add] at hb
      linear_combination a * hr + (-(-1) ^ n * pp R be p * κ) * ea + ((-1) ^ R * uu p ^ 2 * pp R be p * conj (zz R p - 1)) * hb +
        ((-1) ^ n * uu p ^ 2 * pp R be p * conj (zz R p - 1) * conj a * κ) * s
    rw [fac, show reflRight S lam R p * ((-(1 / 2)) ^ be * (conj (pp R be p) / pp R be p) * a) = (-(1 / 2)) ^ be * (reflRight S lam R p * (conj (pp R be p) * a)) / pp R be p by ring, goal']
    field_simp

/-- **The waves of the normalised solution**, for all components. -/
theorem cap_waves {S R be : ℕ} {lam : ℤ} (hS : S = R + 2 * be) (hpar : (lam - S) % 2 = 0) (hR : 1 ≤ R) : ∃ K, 0 ≤ K ∧ ∀ p ∈ Ioc (0 : ℝ) 1, ∃ c : ℂ, ∀ t > 0, ∀ n,
    ‖c * psi (R + be) be (lam / 2) p t n‖ ≤ K ∧ ‖c * psi (R + be) be (lam / 2) p t n - xe (R + be) be n * (-(-1) ^ n * ((1 / Real.cosh t : ℝ) : ℂ) ^ (p * I) +
      reflRight S lam R p * ((1 / Real.cosh t : ℝ) : ℂ) ^ (-(p * I)))‖ ≤ K * Real.exp (-t / 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, lam = 2 * N - R := ⟨(lam + R) / 2, by omega⟩
  have hl : (lam : ℝ) / 2 = N - R / 2 := by rw [hN]; push_cast; ring
  have hk := parity (lam := lam) (S := R) (by omega)
  rw [hl] at hk ⊢
  obtain ⟨n₀, hn, h1, h2⟩ : ∃ n₀ : ℕ, n₀ ≤ R ∧ (n₀ < R → N ≤ n₀) ∧ (0 < n₀ → n₀ ≤ N) := ⟨(max 0 (min N R)).toNat, by omega, by omega, by omega⟩
  obtain ⟨α, β, K, hα, hβ, hw⟩ := base_first hR hk
  have W := wav_all hα hβ (wav_base hR (base_all hR hk hα hβ hw)) hk be
  have bd := fun n => (W 0 n).bound
  choose K1 hK1 hb1 using bd
  obtain ⟨K2, hK2, hb2⟩ := psi_bound (R + be) be (N - R / 2) 1
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hα 1 ⟨one_pos, le_rfl⟩)
  set L := ∑ n ∈ Finset.range (S + 1), K1 n
  set Y := ∑ n ∈ Finset.range (S + 1), ‖(xe (R + be) be n : ℂ)‖
  set Cc : ℝ := 2 ^ be * (2 ^ ((R : ℝ) / 2) * (R / 2 + 1))
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun n _ => hK1 n
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun n _ => norm_nonneg _
  have hC0 : 0 ≤ Cc := by positivity
  set M := Cc * L + Y * (1 + Cc * K) + Cc * K2 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨2 * M + 2 * M, by positivity, fun p hp => ?_⟩
  have hp0 := hp.1.ne'
  obtain ⟨a0, na, hrefl⟩ := amp_alg (be := be) (lam := lam) hS hl hn h1 h2 hp0 (alpha_eq hR (hw 0 (Nat.zero_le _)) hp) (beta_eq hR hn h1 h2 hk hw hp)
  have f0 : fac R be p ≠ 0 := by rw [← norm_ne_zero_iff, norm_fac]; positivity
  set A := fac R be p * α p with hA
  set B := (-(1 / 2)) ^ be * β p with hB
  have A0 : A ≠ 0 := mul_ne_zero f0 a0
  set s : ℂ := (-1) ^ (R + 1) with hs
  have ss : s * s = 1 := by rw [hs, ← mul_pow]; simp
  have ns : ‖s‖ = 1 := by simp [hs]
  set c := s * uu p / A with hc
  have nc : ‖c‖ ≤ Cc := by
    rw [hc, norm_div, norm_mul, ns, norm_uu, one_mul, hA, norm_mul, norm_fac, one_div, mul_inv, ← inv_pow, inv_div, div_one]
    refine mul_le_mul_of_nonneg_left (na.trans ?_) (by positivity)
    rw [abs_of_pos hp.1]; gcongr; exact hp.2
  have nB : ‖B‖ ≤ K := by
    rw [hB, norm_mul, norm_pow, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
    exact (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) (hβ p hp) (norm_nonneg _) zero_le_one).trans_eq (one_mul K)
  have hu := uu_conj p
  have i1 : c * A = s * uu p := by rw [hc, div_mul_cancel₀ _ A0]
  have i2 : c * B = reflRight S lam R p * conj (uu p) := by
    refine mul_right_cancel₀ A0 ?_
    rw [mul_right_comm, i1]
    linear_combination (-conj (uu p)) * hrefl - s * uu p * B * hu
  have nr : ‖reflRight S lam R p‖ ≤ Cc * K := by
    have := congrArg norm i2
    rw [norm_mul c, norm_mul (reflRight S lam R p), RCLike.norm_conj, norm_uu, mul_one] at this
    rw [← this]; exact mul_le_mul nc nB (norm_nonneg _) hC0
  refine ⟨c, fun t ht n => ?_⟩
  set y1 := ((1 / Real.cosh t : ℝ) : ℂ) ^ (p * I) with hy1
  set y2 := ((1 / Real.cosh t : ℝ) : ℂ) ^ (-(p * I)) with hy2
  have ey2 : y2 = ((1 / Real.cosh t : ℝ) : ℂ) ^ (((-p : ℝ) : ℂ) * I) := by rw [hy2]; congr 1; push_cast; ring
  have n1 : ‖y1‖ = 1 := norm_y
  have n2 : ‖y2‖ = 1 := by rw [ey2]; exact norm_y
  have he := Real.exp_pos (-t / 2)
  rcases lt_or_ge S n with hSn | hSn
  · rw [psi_zero p t n (by omega), Vec.xe_zero (S := S) (by omega) hSn]; simp; constructor <;> positivity
  have hnS := Finset.mem_range.2 (Nat.lt_succ_of_le hSn)
  have nY : ‖(xe (R + be) be n : ℂ)‖ ≤ Y := Finset.single_le_sum (f := fun n => ‖(xe (R + be) be n : ℂ)‖) (fun _ _ => norm_nonneg _) hnS
  have nL : K1 n ≤ L := Finset.single_le_sum (f := K1) (fun n _ => hK1 n) hnS
  have nsg : ‖(-(-1) ^ n : ℂ)‖ = 1 := by simp
  have nT : ‖(xe (R + be) be n : ℂ) * (-(-1) ^ n * y1 + reflRight S lam R p * y2)‖ ≤ Y * (1 + Cc * K) := by
    rw [norm_mul]
    refine mul_le_mul nY ((norm_add_le _ _).trans ?_) (norm_nonneg _) hY0
    rw [norm_mul, norm_mul, nsg, n1, n2, mul_one, mul_one]; linarith
  have tM : Y * (1 + Cc * K) ≤ M := by rw [hM]; have := mul_nonneg hC0 hL0; have := mul_nonneg hC0 hK2; linarith
  rcases le_or_gt 1 t with ht1 | ht1
  · -- large `t`
    have w1 := hb1 n p hp t ht1
    have x1 : cexp ((-1 : ℝ) * (I * p * t)) * uu p = cexp ((p * (Real.log 2 - t) : ℝ) * I) := by rw [uu, ← exp_add]; congr 1; push_cast; ring
    have x2 : cexp ((1 : ℝ) * (I * p * t)) * conj (uu p) = cexp ((-p * (Real.log 2 - t) : ℝ) * I) := by
      rw [uu, ← exp_conj, ← exp_add, map_mul, conj_ofReal, conj_I]; congr 1; push_cast; ring
    have v1 := wave_y (q := p) (t := t) (by rw [abs_of_pos hp.1]; exact hp.2) ht1
    have v2 := wave_y (q := -p) (t := t) (by rw [abs_neg, abs_of_pos hp.1]; exact hp.2) ht1
    rw [← x1] at v1
    rw [← x2, ← ey2] at v2
    have sw : (xe be (R + be) n : ℂ) = (-1) ^ (R + n) * xe (R + be) be n := by
      rw [xe_swap (R + be) be n, show R + be + be + n = 2 * be + (R + n) by ring, pow_add, pow_mul]; push_cast; simp
    have sg : s * (-1) ^ (R + n) = -(-1) ^ n := by
      have : ((-1 : ℂ) ^ R) * (-1) ^ R = 1 := by rw [← mul_pow]; simp
      rw [hs, pow_succ, pow_add]; linear_combination (-(-1) ^ n) * this
    have dec : c * psi (R + be) be (N - R / 2) p t n - xe (R + be) be n * (-(-1) ^ n * y1 + reflRight S lam R p * y2) =
        c * (psi (R + be) be (N - R / 2) p t n - ws (R + be) be (fun p => fac R be p * α p) (fun p => (-(1 / 2)) ^ be * β p) p t n) +
        xe (R + be) be n * (-(-1) ^ n * (cexp ((-1 : ℝ) * (I * p * t)) * uu p - y1) + reflRight S lam R p * (cexp ((1 : ℝ) * (I * p * t)) * conj (uu p) - y2)) := by
      rw [ws, sw]
      rw [← sg]
      linear_combination (cexp ((-1 : ℝ) * (I * p * t)) * (-1) ^ (R + n) * (xe (R + be) be n : ℂ)) * i1 + (cexp ((1 : ℝ) * (I * p * t)) * (xe (R + be) be n : ℂ)) * i2
    have D : ‖c * psi (R + be) be (N - R / 2) p t n - xe (R + be) be n * (-(-1) ^ n * y1 + reflRight S lam R p * y2)‖ ≤ M * Real.exp (-t / 2) := by
      rw [dec]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have d1 : ‖c‖ * ‖psi (R + be) be (N - R / 2) p t n - ws (R + be) be (fun p => fac R be p * α p) (fun p => (-(1 / 2)) ^ be * β p) p t n‖ ≤ Cc * (L * Real.exp (-t / 2)) := by
        refine mul_le_mul nc (w1.trans ?_) (norm_nonneg _) hC0
        rw [show -(1 / 2 * t) = -t / 2 by ring]
        exact mul_le_mul_of_nonneg_right nL he.le
      have d2 : ‖(-(-1) ^ n * (cexp ((-1 : ℝ) * (I * p * t)) * uu p - y1) + reflRight S lam R p * (cexp ((1 : ℝ) * (I * p * t)) * conj (uu p) - y2) : ℂ)‖ ≤ (1 + Cc * K) * Real.exp (-t / 2) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, nsg, one_mul, add_mul, one_mul]
        exact add_le_add v1 (mul_le_mul nr v2 (norm_nonneg _) (by positivity))
      have d3 := mul_le_mul nY d2 (norm_nonneg _) hY0
      have d4 : 0 ≤ Cc * K2 * Real.exp (-t / 2) := by positivity
      rw [hM]; linarith
    have hexp : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    constructor
    · have := norm_sub_norm_le (c * psi (R + be) be (N - R / 2) p t n) (xe (R + be) be n * (-(-1) ^ n * y1 + reflRight S lam R p * y2))
      have := mul_le_mul_of_nonneg_left hexp hM0
      linarith
    · refine D.trans ?_
      have := mul_nonneg hM0 he.le
      linarith
  · -- small `t`
    have b1 : ‖c * psi (R + be) be (N - R / 2) p t n‖ ≤ M := by
      rw [norm_mul]
      refine (mul_le_mul nc (hb2 p t n (abs_le.2 ⟨by linarith, ht1.le⟩)) (norm_nonneg _) hC0).trans ?_
      rw [hM]; have := mul_nonneg hC0 hL0; have : 0 ≤ Y * (1 + Cc * K) := by positivity
      linarith
    have hexp : 1 / 2 ≤ Real.exp (-t / 2) := by have := Real.add_one_le_exp (-t / 2); linarith
    refine ⟨by linarith, (norm_sub_le _ _).trans ?_⟩
    have := mul_le_mul_of_nonneg_left hexp hM0
    linarith

end TwoReflections.Right.Amp
