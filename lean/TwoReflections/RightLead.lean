/-
"Two Reflections at Fixed Common Spin", the high end: the integrals `hh ν q z` of `exp (ντ - iqθ) N^(-z)` near `t = 0`: `hh = lead |q| · t^|q| + O(t^(|q|+1))`
(`CAP.md`, Section 3, the number `κ`).
-/
import TwoReflections.RightKernel
import TwoReflections.RightDeriv
import TwoReflections.RightBeta

namespace TwoReflections.Right.Lead

open Complex MeasureTheory Set Filter Topology Sph

noncomputable def hh (ν : ℝ) (q : ℤ) (z : ℂ) (t : ℝ) : ℂ := sph (wt q z fun _ τ _ => cexp (ν * τ)) t

theorem nice_exp (ν : ℝ) {d : ℝ} (h : |ν| ≤ d) : Nice d fun _ τ _ => cexp (ν * τ) := by
  refine ⟨by fun_prop, fun M => ⟨Real.exp M ^ d, by positivity, fun t τ θ ht => ?_⟩⟩
  have hd : 0 ≤ d := (abs_nonneg _).trans h
  have hs := size_pos t τ θ
  have h1 : Real.exp |τ| ≤ Real.exp M * size t τ θ := by
    have h2 := size_ge t τ θ
    have h3 : Real.exp |τ| ≤ 2 * Real.cosh τ := by
      rw [← Real.cosh_abs, Real.cosh_eq]; have := Real.exp_pos (-|τ|); linarith
    have h4 : 1 ≤ Real.exp M * Real.exp (-|t|) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc Real.exp |τ| ≤ 1 * (2 * Real.cosh τ) := by rw [one_mul]; exact h3
      _ ≤ Real.exp M * Real.exp (-|t|) * (2 * Real.cosh τ) := mul_le_mul_of_nonneg_right h4 (by have := Real.cosh_pos τ; positivity)
      _ = Real.exp M * (2 * Real.exp (-|t|) * Real.cosh τ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  dsimp only
  rw [← ofReal_mul, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.mul_rpow (Real.exp_pos _).le hs.le]
  calc Real.exp (ν * τ) ≤ Real.exp (|τ| * d) := Real.exp_le_exp.2 (by
        calc ν * τ ≤ |ν * τ| := le_abs_self _
          _ = |τ| * |ν| := by rw [abs_mul, mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _))
    _ = Real.exp |τ| ^ d := by rw [Real.exp_mul]
    _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le h1 hd

theorem nice_hh {ν : ℝ} {z : ℂ} (h : |ν| ≤ z.re - 1) (k : ℝ) : Nice (-1) (wt k z fun _ τ _ => cexp (ν * τ)) := by
  have := (nice_exp ν h).wt k z
  rwa [show z.re - 1 - z.re = -1 by ring] at this

theorem hh_deriv {ν : ℝ} (q : ℤ) {z : ℂ} (h : |ν| ≤ z.re - 1) (t : ℝ) : HasDerivAt (hh ν q z)
    (-z * (Real.sinh t * (hh (ν + 1) q (z + 1) t + hh (ν - 1) q (z + 1) t) + Real.cosh t * (hh ν (q - 1) (z + 1) t + hh ν (q + 1) (z + 1) t))) t := by
  have b0 : |ν| ≤ (z + 1).re - 1 := by rw [add_re, one_re]; linarith
  have b1 : |ν + 1| ≤ (z + 1).re - 1 := by rw [add_re, one_re]; have := abs_add_le ν 1; rw [abs_one] at this; linarith
  have b2 : |ν - 1| ≤ (z + 1).re - 1 := by rw [add_re, one_re]; have := abs_sub ν 1; rw [abs_one] at this; linarith
  have n1 := nice_hh b1 q
  have n2 := nice_hh b2 q
  have n3 := nice_hh b0 ((q - 1 : ℤ) : ℝ)
  have n4 := nice_hh b0 ((q + 1 : ℤ) : ℝ)
  have cs : Continuous fun t : ℝ => (Real.sinh t : ℂ) := by fun_prop
  have cc : Continuous fun t : ℝ => (Real.cosh t : ℂ) := by fun_prop
  have N := (((n1.add n2).scal cs).add ((n3.add n4).scal cc)).const_mul (-z)
  have hsz : ∀ t τ θ, HasDerivAt (fun t => (size t τ θ : ℂ)) ((2 * (Real.sinh t * Real.cosh τ + Real.cosh t * Real.cos θ) : ℝ) : ℂ) t := fun t τ θ =>
    ((((Real.hasDerivAt_cosh t).mul_const _).add ((Real.hasDerivAt_sinh t).mul_const _)).const_mul 2).ofReal_comp
  have D := hasDerivAt_sph (nice_hh h q) N (fun t τ θ => by
    refine (((hasDerivAt_const t (cexp (ν * τ))).mul (cpow_der (hsz t τ θ) (size_pos t τ θ) z)).const_mul (cexp (-(I * (q : ℝ) * θ)))).congr_deriv ?_
    simp only [wt]
    have e1 : cexp (((ν + 1 : ℝ) : ℂ) * τ) = cexp (ν * τ) * cexp τ := by rw [← exp_add]; congr 1; push_cast; ring
    have e2 : cexp (((ν - 1 : ℝ) : ℂ) * τ) = cexp (ν * τ) * cexp (-τ) := by rw [← exp_add]; congr 1; push_cast; ring
    have e3 : cexp (-(I * (((q - 1 : ℤ) : ℝ) : ℂ) * θ)) = cexp (-(I * (q : ℝ) * θ)) * cexp (θ * I) := by rw [← exp_add]; congr 1; push_cast; ring
    have e4 : cexp (-(I * (((q + 1 : ℤ) : ℝ) : ℂ) * θ)) = cexp (-(I * (q : ℝ) * θ)) * cexp (-θ * I) := by rw [← exp_add]; congr 1; push_cast; ring
    rw [e1, e2, e3, e4]
    push_cast
    rw [show Complex.cosh (τ : ℂ) = (cexp τ + cexp (-τ)) / 2 from rfl, show Complex.cos (θ : ℂ) = (cexp (θ * I) + cexp (-θ * I)) / 2 from rfl]
    ring) t
  refine D.congr_deriv ?_
  rw [sph_mul (fun _ => -z), sph_add ((n1.add n2).scal cs) ((n3.add n4).scal cc), sph_mul (fun t => (Real.sinh t : ℂ)), sph_mul (fun t => (Real.cosh t : ℂ)),
    sph_add n1 n2, sph_add n3 n4]
  rfl

/-- The value at `t = 0`. -/
theorem hh_zero {ν : ℝ} (q : ℤ) {z : ℂ} (h : |ν| ≤ z.re - 1) :
    hh ν q z 0 = if q = 0 then Real.pi * (Gamma ((z + ν) / 2) * Gamma ((z - ν) / 2) / Gamma z) else 0 := by
  have e : ∀ x : ℝ × ℝ, wt q z (fun _ τ _ => cexp (ν * τ)) 0 x.1 x.2 = (cexp (ν * x.1) * ((2 * Real.cosh x.1 : ℝ) : ℂ) ^ (-z)) * cexp (-(I * (q : ℝ) * x.2)) := fun x => by
    rw [wt, size]; simp only [Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul, add_zero]; ring
  rw [hh, sph, mu]
  simp only [e]
  rw [integral_prod_mul (fun τ : ℝ => cexp (ν * τ) * ((2 * Real.cosh τ : ℝ) : ℂ) ^ (-z)) (fun θ : ℝ => cexp (-(I * (q : ℝ) * θ))), beta_cosh (by linarith),
    ← intervalIntegral.integral_of_le (by positivity)]
  split_ifs with hq
  · subst hq; simp; ring
  · have hc : -(I * q) ≠ 0 := neg_ne_zero.2 (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 hq))
    have h1 : ∀ θ : ℝ, cexp (-(I * (q : ℝ) * θ)) = cexp (-(I * q) * θ) := fun θ => by congr 1; push_cast; ring
    simp only [h1]
    rw [integral_exp_mul_complex hc, show -(I * q) * ((2 * Real.pi : ℝ) : ℂ) = ((-q : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring, exp_int_mul_two_pi_mul_I]
    simp

theorem hh_bdd {ν : ℝ} (q : ℤ) {z : ℂ} (h : |ν| ≤ z.re - 1) : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖hh ν q z t‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_sph (nice_hh h q)).continuousOn
  exact ⟨K, (norm_nonneg _).trans (hK 0 (left_mem_Icc.2 zero_le_one)), hK⟩

/-- A bound for a function from a bound for its derivative. -/
theorem grow {f f' : ℝ → ℂ} {K : ℝ} (n : ℕ) (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0) (hK0 : 0 ≤ K) (hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t‖ ≤ K * t ^ n) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ K * t ^ (n + 1) := fun t ht => by
  have := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := K * t ^ n) (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => (hK x ⟨hx.1, hx.2.trans ht.2⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) hK0)) (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
  rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at this
  rwa [pow_succ, ← mul_assoc]

theorem sinh_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖(Real.sinh t : ℂ)‖ ≤ 2 * t ∧ ‖(Real.cosh t : ℂ)‖ ≤ 2 ∧ ‖(Real.cosh t : ℂ) - 1‖ ≤ 2 * t := by
  have h1 : Real.cosh t ≤ 2 := by
    have h2 := Real.cosh_le_cosh.2 (show |t| ≤ |(1 : ℝ)| by rw [abs_of_nonneg ht.1, abs_one]; exact ht.2)
    have := Real.exp_one_lt_d9
    have h3 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    rw [Real.cosh_eq 1] at h2; linarith
  have hs : ∀ x ∈ Icc (0 : ℝ) t, Real.cosh x ≤ 2 := fun x hx =>
    (Real.cosh_le_cosh.2 (show |x| ≤ |t| by rw [abs_of_nonneg hx.1, abs_of_nonneg ht.1]; exact hx.2)).trans h1
  have h4 : Real.sinh t ≤ 2 * t := by
    have := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sinh) (f' := Real.cosh) (C := 2)
      (fun x _ => (Real.hasDerivAt_sinh x).hasDerivWithinAt) (fun x hx => by rw [Real.norm_of_nonneg (Real.cosh_pos x).le]; exact hs x hx)
      (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
    rw [Real.sinh_zero, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at this
    exact (le_abs_self _).trans this
  refine ⟨by rwa [norm_real, Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 ht.1)], by rwa [norm_real, Real.norm_of_nonneg (Real.cosh_pos t).le], ?_⟩
  rw [show (Real.cosh t : ℂ) - 1 = ((Real.cosh t - 1 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by linarith [Real.one_le_cosh t])]
  have h5 : Real.cosh t - Real.sinh t = Real.exp (-t) := Real.cosh_sub_sinh t
  have h6 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
  linarith

/-- `hh ν q z = O(t^n)` for `n ≤ |q|`. -/
theorem hh_order (n : ℕ) : ∀ (ν : ℝ) (q : ℤ) (z : ℂ), |ν| ≤ z.re - 1 → n ≤ q.natAbs → ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖hh ν q z t‖ ≤ K * t ^ n := by
  induction n with
  | zero => intro ν q z h _; simpa using hh_bdd q h
  | succ n ih =>
    intro ν q z h hq
    have b0 : |ν| ≤ (z + 1).re - 1 := by rw [add_re, one_re]; linarith
    have b1 : |ν + 1| ≤ (z + 1).re - 1 := by rw [add_re, one_re]; have := abs_add_le ν 1; rw [abs_one] at this; linarith
    have b2 : |ν - 1| ≤ (z + 1).re - 1 := by rw [add_re, one_re]; have := abs_sub ν 1; rw [abs_one] at this; linarith
    obtain ⟨K1, k1, h1⟩ := ih (ν + 1) q (z + 1) b1 (by omega)
    obtain ⟨K2, k2, h2⟩ := ih (ν - 1) q (z + 1) b2 (by omega)
    obtain ⟨K3, k3, h3⟩ := ih ν (q - 1) (z + 1) b0 (by omega)
    obtain ⟨K4, k4, h4⟩ := ih ν (q + 1) (z + 1) b0 (by omega)
    refine ⟨‖z‖ * (2 * (K1 + K2) + 2 * (K3 + K4)), by positivity, grow n (hh_deriv q h) ?_ (by positivity) fun t ht => ?_⟩
    · rw [hh_zero q h, ite_eq_right (by omega)]
    · obtain ⟨s1, s2, -⟩ := sinh_le ht
      have s1' : ‖(Real.sinh t : ℂ)‖ ≤ 2 := s1.trans (by linarith [ht.2])
      have ht0 := ht.1
      rw [norm_mul, norm_neg, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, add_mul]
      refine add_le_add ?_ ?_
      · rw [mul_assoc]
        refine mul_le_mul s1' ((norm_add_le _ _).trans ?_) (norm_nonneg _) zero_le_two
        rw [add_mul]; exact add_le_add (h1 t ht) (h2 t ht)
      · rw [mul_assoc]
        refine mul_le_mul s2 ((norm_add_le _ _).trans ?_) (norm_nonneg _) zero_le_two
        rw [add_mul]; exact add_le_add (h3 t ht) (h4 t ht)

noncomputable def lead (n : ℕ) (ν : ℝ) (z : ℂ) : ℂ :=
  Real.pi * ((-1) ^ n / n.factorial) * (Gamma ((z + n + ν) / 2) * Gamma ((z + n - ν) / 2) / Gamma z)

theorem lead_succ (n : ℕ) (ν : ℝ) {z : ℂ} (hz : z ≠ 0) : -z * lead n ν (z + 1) = (n + 1) * lead (n + 1) ν z := by
  have h1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h2 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [lead, lead, Gamma_add_one z hz, Nat.factorial_succ, pow_succ, show z + 1 + n = z + (n + 1 : ℕ) by push_cast; ring]
  push_cast
  field_simp

/-- **The leading term.** -/
theorem hh_lead (n : ℕ) : ∀ (ν : ℝ) (q : ℤ) (z : ℂ), |ν| ≤ z.re - 1 → q.natAbs = n →
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖hh ν q z t - lead n ν z * t ^ n‖ ≤ K * t ^ (n + 1) := by
  have key : ∀ (n : ℕ) (ν : ℝ) (q : ℤ) (z : ℂ) (L A : ℂ), |ν| ≤ z.re - 1 → q.natAbs = n → hh ν q z 0 = L * 0 ^ n → -z * A * (if n = 0 then 0 else 1) = n * L →
      (∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖Real.cosh t * (hh ν (q - 1) (z + 1) t + hh ν (q + 1) (z + 1) t) - A * (if n = 0 then 0 else 1) * t ^ (n - 1)‖ ≤ K * t ^ n) →
      ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖hh ν q z t - L * t ^ n‖ ≤ K * t ^ (n + 1) := fun n ν q z L A h hq h0 hL ⟨K, hK0, hK⟩ => by
    have b1 : |ν + 1| ≤ (z + 1).re - 1 := by rw [add_re, one_re]; have := abs_add_le ν 1; rw [abs_one] at this; linarith
    have b2 : |ν - 1| ≤ (z + 1).re - 1 := by rw [add_re, one_re]; have := abs_sub ν 1; rw [abs_one] at this; linarith
    obtain ⟨K1, k1, h1⟩ := hh_order n (ν + 1) q (z + 1) b1 hq.ge
    obtain ⟨K2, k2, h2⟩ := hh_order n (ν - 1) q (z + 1) b2 hq.ge
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => L * (t : ℂ) ^ n) (L * (n * (t : ℂ) ^ (n - 1))) t := fun t => by
      have := ((hasDerivAt_id t).ofReal_comp.fun_pow n).const_mul L
      simpa using this
    refine ⟨‖z‖ * (2 * (K1 + K2) + K), by positivity, grow n (fun t => (hh_deriv q h t).fun_sub (hd t)) (by rw [h0]; simp) (by positivity) fun t ht => ?_⟩
    obtain ⟨s1, -, -⟩ := sinh_le ht
    have s1' : ‖(Real.sinh t : ℂ)‖ ≤ 2 := s1.trans (by linarith [ht.2])
    have ht0 := ht.1
    rw [show -z * (Real.sinh t * (hh (ν + 1) q (z + 1) t + hh (ν - 1) q (z + 1) t) + Real.cosh t * (hh ν (q - 1) (z + 1) t + hh ν (q + 1) (z + 1) t)) - L * (n * (t : ℂ) ^ (n - 1)) =
      -z * (Real.sinh t * (hh (ν + 1) q (z + 1) t + hh (ν - 1) q (z + 1) t) + (Real.cosh t * (hh ν (q - 1) (z + 1) t + hh ν (q + 1) (z + 1) t) -
        A * (if n = 0 then 0 else 1) * t ^ (n - 1))) by linear_combination (t : ℂ) ^ (n - 1) * hL, norm_mul, norm_neg, mul_assoc ‖z‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, add_mul]
    refine add_le_add ?_ (hK t ht)
    rw [mul_assoc]
    refine mul_le_mul s1' ((norm_add_le _ _).trans ?_) (norm_nonneg _) zero_le_two
    rw [add_mul]; exact add_le_add (h1 t ht) (h2 t ht)
  induction n with
  | zero =>
    intro ν q z h hq
    have hq0 : q = 0 := Int.natAbs_eq_zero.1 hq
    have b0 : |ν| ≤ (z + 1).re - 1 := by rw [add_re, one_re]; linarith
    refine key 0 ν q z _ 0 h hq ?_ (by simp) ?_
    · rw [hh_zero q h, ite_eq_left hq0, lead]; simp
    · obtain ⟨K1, k1, h1⟩ := hh_bdd (q - 1) b0
      obtain ⟨K2, k2, h2⟩ := hh_bdd (q + 1) b0
      refine ⟨2 * (K1 + K2), by positivity, fun t ht => ?_⟩
      simp only [zero_mul, sub_zero, pow_zero, mul_one]
      rw [norm_mul]
      exact mul_le_mul (sinh_le ht).2.1 ((norm_add_le _ _).trans (add_le_add (h1 t ht) (h2 t ht))) (norm_nonneg _) zero_le_two
  | succ n ih =>
    intro ν q z h hq
    have b0 : |ν| ≤ (z + 1).re - 1 := by rw [add_re, one_re]; linarith
    have hz : z ≠ 0 := fun h' => by rw [h', zero_re] at h; linarith [abs_nonneg ν]
    refine key (n + 1) ν q z _ (lead n ν (z + 1)) h hq ?_ ?_ ?_
    · rw [hh_zero q h, ite_eq_right (by omega)]; simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, mul_one]
      rw [lead_succ n ν hz]; push_cast; ring
    · -- one neighbour has the leading term, the other one is smaller
      obtain ⟨K1, k1, K2, k2, hl⟩ : ∃ K1, 0 ≤ K1 ∧ ∃ K2, 0 ≤ K2 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖hh ν (q - 1) (z + 1) t + hh ν (q + 1) (z + 1) t - lead n ν (z + 1) * t ^ n‖ ≤ (K1 + K2) * t ^ (n + 1) := by
        rcases le_or_gt 0 q with hs | hs
        · obtain ⟨K1, k1, h1⟩ := ih ν (q - 1) (z + 1) b0 (by omega)
          obtain ⟨K2, k2, h2⟩ := hh_order (n + 1) ν (q + 1) (z + 1) b0 (by omega)
          refine ⟨K1, k1, K2, k2, fun t ht => ?_⟩
          rw [add_sub_right_comm, add_mul]
          exact (norm_add_le _ _).trans (add_le_add (h1 t ht) (h2 t ht))
        · obtain ⟨K1, k1, h1⟩ := ih ν (q + 1) (z + 1) b0 (by omega)
          obtain ⟨K2, k2, h2⟩ := hh_order (n + 1) ν (q - 1) (z + 1) b0 (by omega)
          refine ⟨K1, k1, K2, k2, fun t ht => ?_⟩
          rw [add_comm (hh ν (q - 1) (z + 1) t), add_sub_right_comm, add_mul]
          exact (norm_add_le _ _).trans (add_le_add (h1 t ht) (h2 t ht))
      refine ⟨2 * (K1 + K2) + 2 * ‖lead n ν (z + 1)‖, by positivity, fun t ht => ?_⟩
      obtain ⟨-, s2, s3⟩ := sinh_le ht
      have ht0 := ht.1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, mul_one, Nat.add_sub_cancel]
      rw [show Real.cosh t * (hh ν (q - 1) (z + 1) t + hh ν (q + 1) (z + 1) t) - lead n ν (z + 1) * (t : ℂ) ^ n =
        Real.cosh t * (hh ν (q - 1) (z + 1) t + hh ν (q + 1) (z + 1) t - lead n ν (z + 1) * t ^ n) + (Real.cosh t - 1) * (lead n ν (z + 1) * t ^ n) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_real t, Real.norm_of_nonneg ht0]
      calc _ ≤ 2 * ((K1 + K2) * t ^ (n + 1)) + 2 * t * (‖lead n ν (z + 1)‖ * t ^ n) :=
            add_le_add (mul_le_mul s2 (hl t ht) (norm_nonneg _) zero_le_two) (mul_le_mul_of_nonneg_right s3 (by positivity))
        _ = _ := by ring

end TwoReflections.Right.Lead
