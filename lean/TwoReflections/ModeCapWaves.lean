/-
"Two Reflections at Fixed Common Spin", for the quasi-mode: the waves at the high end as in `Amp.cap_waves`, together with a bound of the constant factor, and
the bounds of all derivatives away from the cap.
-/
import TwoReflections.ModeCapNear

namespace TwoReflections.ModeCap

open Complex Set Filter Topology ComplexConjugate TwoReflections.Right TwoReflections.Right.Sph TwoReflections.Right.Ode TwoReflections.Right.Lead
  TwoReflections.Right.Gam TwoReflections.Right.Amp

/-- `Amp.cap_waves` with a bound of the factor. -/
theorem waves_full {S R be : ℕ} {lam : ℤ} (hS : S = R + 2 * be) (hpar : (lam - S) % 2 = 0) (hR : 1 ≤ R) : ∃ K Kc, 0 ≤ K ∧ 0 ≤ Kc ∧ ∀ p ∈ Ioc (0 : ℝ) 1, ∃ c : ℂ, ‖c‖ ≤ Kc ∧ ∀ t > 0, ∀ n,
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
  refine ⟨2 * M + 2 * M, Cc, by positivity, hC0, fun p hp => ?_⟩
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
  refine ⟨c, nc, fun t ht n => ?_⟩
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

/-- The solution is bounded for `t ≥ 1` with all its derivatives, uniformly in `p`. -/
theorem psi_cl {R be : ℕ} {lam : ℤ} (hpar : (lam - (R + 2 * be : ℕ)) % 2 = 0) (hR : 1 ≤ R) (N n : ℕ) : Cl 0 N fun p t => psi (R + be) be (lam / 2) p t n := by
  obtain ⟨N', hN⟩ : ∃ N : ℤ, lam = 2 * N - R := ⟨(lam + R) / 2, by omega⟩
  have hk := parity (lam := lam) (S := R) (by omega)
  obtain ⟨α, β, K, hα, hβ, hw⟩ := base_first hR hk
  have W := wav_all hα hβ (wav_base hR (base_all hR hk hα hβ hw)) hk be
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hα 1 ⟨one_pos, le_rfl⟩)
  have a1 : ∀ p ∈ Ioc (0 : ℝ) 1, ‖fac R be p * α p‖ ≤ (1 / 2) ^ be * K := fun p hp => by
    rw [norm_mul, norm_fac]; exact mul_le_mul_of_nonneg_left (hα p hp) (by positivity)
  have b1 : ∀ p ∈ Ioc (0 : ℝ) 1, ‖(-(1 / 2)) ^ be * β p‖ ≤ (1 / 2) ^ be * K := fun p hp => by
    rw [norm_mul, norm_pow, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]; exact mul_le_mul_of_nonneg_left (hβ p hp) (by positivity)
  have hws : Cl 0 N fun p t => ws (R + be) be (fun p => fac R be p * α p) (fun p => (-(1 / 2)) ^ be * β p) p t n := by
    refine ((((cl_wave (-1) (by simp) N).const_mul a1).num_mul (xe be (R + be) n : ℂ)).add
      (((cl_wave 1 (by simp) N).const_mul b1).num_mul (xe (R + be) be n : ℂ))).congr fun p _ t _ => ?_
    rw [ws]; ring
  exact (((W N n).weak (by norm_num : (0 : ℝ) ≤ 1 / 2)).add hws).congr fun p _ t _ => by ring

end TwoReflections.ModeCap
