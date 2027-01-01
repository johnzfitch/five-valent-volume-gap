/-
One singular value of the strip for each record, close to the approximate level: the ratio of the growing coefficients changes its argument by more
than the error on a short interval around the approximate root, so it is real somewhere in the interval.
-/
import PhaseRule.Equation
import PhaseRule.RuleQ
import PhaseRule.RuleRoot

namespace PhaseRule.Rule

open Filter Topology Set FreeEnd HalfStrip
open scoped ComplexConjugate

/-- A singular value in the sense of a pair `(F, g)` is in the list of the positive singular values. -/
lemma mem_of_isSingular {G : Submodule ℝ (H × H)} {σ : ℕ → ℝ} (h : IsSingularList G σ) {s : ℝ} (hs : 0 < s) (hG : IsSingular G s) :
    ∃ i, σ i = s := by
  obtain ⟨-, hpos, -, f, g, -, -, hfg, hgf, hcompl⟩ := h
  obtain ⟨q, hq, hq0, h1⟩ := hG
  by_contra! hne
  have h2 : ∀ i, inner ℝ q.1 (f i) = 0 := fun i => by
    have h3 := h1 _ (hfg i)
    have h4 := hgf i q hq
    simp only [real_inner_smul_left] at h3
    rw [real_inner_comm, h4, real_inner_comm q.1 (f i)] at h3
    have h5 : (σ i - s) * (σ i + s) * inner ℝ q.1 (f i) = 0 := by linear_combination h3
    have h6 : σ i + s ≠ 0 := by linarith [hpos i] |> fun h : 0 < σ i + s => h.ne'
    exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero (sub_ne_zero.2 (hne i)) h6)
  have h3 := h1 q hq
  rw [hcompl q hq h2, inner_zero_left] at h3
  exact hq0 (inner_self_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero 2 hs.ne')))

lemma len_atTop : Tendsto len (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun c : ℝ => 1 / c ^ 2) (𝓝[>] 0) atTop := by
    simp only [one_div]
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Continuous fun c : ℝ => c ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with c hc using pow_pos (show (0 : ℝ) < c from hc) 2
  exact Real.tendsto_log_atTop.comp h1

lemma sq_eq_exp {c : ℝ} (hc : 0 < c) : c ^ 2 = Real.exp (-len c) := by
  rw [len, one_div, Real.log_inv, neg_neg, Real.exp_log (by positivity)]

/-- The sign of the imaginary part on one side of the root. -/
lemma sine_pos {ε u a b : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hu : 8 * ε ≤ u) (hu' : u ≤ 1) (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
    0 < Real.sin u * (1 + a) + Real.cos u * b := by
  have h0 : 0 < u := by linarith
  have h1 := Real.sin_gt_sub_cube h0
  have h2 : u / 2 ≤ Real.sin u := by nlinarith [mul_pos h0 h0, mul_nonneg h0.le (sub_nonneg.2 hu')]
  have h3 : |Real.cos u * b| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one u)).trans hb
  have h4 := (abs_le.1 h3).1
  have h5 := (abs_le.1 ha).1
  nlinarith

/-- If `A = e^{2iu} conj A`, then the imaginary part of `A (1 + η)` vanishes with the one of `e^{iu} (1 + η)`. -/
lemma im_zero {A η : ℂ} {u : ℝ} (hA : A = Complex.exp (2 * u * Complex.I) * conj A) (h : Real.sin u * (1 + η.re) + Real.cos u * η.im = 0) :
    (A * (1 + η)).im = 0 := by
  have h1 : conj (A * Complex.exp (-(u * Complex.I))) = A * Complex.exp (-(u * Complex.I)) := by
    rw [map_mul, ← Complex.exp_conj]
    conv_rhs => rw [hA, mul_right_comm, ← Complex.exp_add]
    rw [mul_comm]
    congr 2
    simp
    ring
  obtain ⟨w, hw⟩ := Complex.conj_eq_iff_real.1 h1
  have h2 : A = w * Complex.exp (u * Complex.I) := by
    rw [← hw, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [h2, mul_assoc, Complex.im_ofReal_mul, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [Complex.add_im, Complex.one_im, Complex.add_re, Complex.one_re, zero_add]
  rw [show Real.cos u * η.im + Real.sin u * (1 + η.re) = 0 by linarith, mul_zero]

/-- The zero of the imaginary part near the root `p₀`. -/
lemma exists_zero {φ : ℝ → ℝ} {M T L p₀ ε h : ℝ} {η : ℝ → ℂ} (hφc : Continuous φ)
    (hM : ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1, |φ p' - φ p| ≤ M * |p' - p|) (hh0 : 0 < h) (hhL : h * L = 16 * ε) (hMh : M * h ≤ 8 * ε)
    (hε : 0 < ε) (hε1 : ε < 1 / 24) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (h1 : p₀ * L + φ p₀ = T) (h01 : ∀ p ∈ Icc (p₀ - h) (p₀ + h), p ∈ Icc (0 : ℝ) 1)
    (hη : ContinuousOn η (Icc (p₀ - h) (p₀ + h))) (hηn : ∀ p ∈ Icc (p₀ - h) (p₀ + h), ‖η p‖ ≤ ε) :
    ∃ p ∈ Icc (p₀ - h) (p₀ + h), Real.sin (p * L + φ p - T) * (1 + (η p).re) + Real.cos (p * L + φ p - T) * (η p).im = 0 := by
  set u : ℝ → ℝ := fun p => p * L + φ p - T with hu
  have hu0 : ∀ p ∈ Icc (p₀ - h) (p₀ + h), |u p - (p - p₀) * L| ≤ M * |p - p₀| := fun p hp => by
    have h6 := hM p₀ ⟨hp₀.1.le, hp₀.2.le⟩ p (h01 p hp)
    rwa [show u p - (p - p₀) * L = φ p - φ p₀ by simp only [hu]; linarith]
  have hηb : ∀ p ∈ Icc (p₀ - h) (p₀ + h), |(η p).re| ≤ ε ∧ |(η p).im| ≤ ε := fun p hp =>
    ⟨(Complex.abs_re_le_norm _).trans (hηn p hp), (Complex.abs_im_le_norm _).trans (hηn p hp)⟩
  have hleft : p₀ - h ∈ Icc (p₀ - h) (p₀ + h) := ⟨le_rfl, by linarith⟩
  have hright : p₀ + h ∈ Icc (p₀ - h) (p₀ + h) := ⟨by linarith, le_rfl⟩
  set S : ℝ → ℝ := fun p => Real.sin (u p) * (1 + (η p).re) + Real.cos (u p) * (η p).im with hS
  have hSc : ContinuousOn S (Icc (p₀ - h) (p₀ + h)) := by
    have h7 : Continuous u := by fun_prop
    have h8 := Complex.continuous_re.comp_continuousOn hη
    have h9 := Complex.continuous_im.comp_continuousOn hη
    exact ((Real.continuous_sin.comp h7).continuousOn.mul (continuousOn_const.add h8)).add ((Real.continuous_cos.comp h7).continuousOn.mul h9)
  have hSr : 0 < S (p₀ + h) := by
    have h6 := hu0 _ hright
    rw [add_sub_cancel_left, abs_of_pos hh0, hhL] at h6
    obtain ⟨h7, h8⟩ := abs_le.1 h6
    exact sine_pos hε (by linarith) (by linarith) (by linarith) (hηb _ hright).1 (hηb _ hright).2
  have hSl : S (p₀ - h) < 0 := by
    have h6 := hu0 _ hleft
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh0, neg_mul, hhL] at h6
    obtain ⟨h7, h8⟩ := abs_le.1 h6
    have h9 := sine_pos (u := -u (p₀ - h)) hε (by linarith) (by linarith) (by linarith) (hηb _ hleft).1
      ((abs_neg (η (p₀ - h)).im).trans_le (hηb _ hleft).2)
    rw [Real.sin_neg, Real.cos_neg] at h9
    simp only [hS]
    linarith
  exact intermediate_value_Icc (by linarith : p₀ - h ≤ p₀ + h) hSc ⟨hSl.le, hSr.le⟩

lemma im_near {R : ℕ} {p ε : ℝ} {E : ℂ} (hE : ‖E - ((R : ℂ) / 2 + p * Complex.I) ^ 2 / 4‖ ≤ ε) : |E.im - R * p / 4| ≤ ε := by
  have h6 := (Complex.abs_im_le_norm _).trans hE
  have h7 : (((R : ℂ) / 2 + p * Complex.I) ^ 2 / 4).im = R * p / 4 := by
    have h8 : ((R : ℂ) / 2 + p * Complex.I) ^ 2 / 4 = (((R : ℝ) ^ 2 / 4 - p ^ 2) / 4 : ℝ) + (R * p / 4 : ℝ) * Complex.I := by
      push_cast
      linear_combination (p : ℂ) ^ 2 / 4 * Complex.I_sq
    rw [h8, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, zero_add, mul_one]
  rwa [Complex.sub_im, h7] at h6

variable {m dn : ℕ} {lam : ℤ}

/-- The number `e^{κL} Q(κ)` has the argument `pL + φ_r(p) - T` modulo `π`. -/
lemma ratio_reflect (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {q : ℕ × ℕ} (hq : IsRecord dn q) {p : ℝ} (hp : 0 < p) (L : ℝ) :
    Complex.exp (((q.1 : ℂ) / 2 + p * Complex.I) * L) * bigQ (triple m dn lam) ((q.1 : ℂ) / 2 + p * Complex.I) =
      Complex.exp (2 * (p * L + phase (triple m dn lam) (q.1 / 2) p - target m dn lam q : ℝ) * Complex.I) *
        conj (Complex.exp (((q.1 : ℂ) / 2 + p * Complex.I) * L) * bigQ (triple m dn lam) ((q.1 : ℂ) / 2 + p * Complex.I)) := by
  have h1 := bigQ_reflect hpar hmn hq.1 hq.2 hp
  have h2 : (-1 : ℂ) ^ delta m dn lam q.1 = Complex.exp (-(2 * target m dn lam q * Complex.I)) := by
    have h3 : -(2 * (target m dn lam q : ℂ) * Complex.I) =
        delta m dn lam q.1 * (Real.pi * Complex.I) + ((-(q.2 + 1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [target]
      push_cast
      ring
    rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  conv_lhs => rw [h1, h2]
  rw [map_mul, ← Complex.exp_conj]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp [map_ofNat]
  ring

theorem exact_level (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {q : ℕ × ℕ} (hq : IsRecord dn q) :
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ s > 0, IsSingular (stripGraph m (dn / 2) lam c (Even dn)) s ∧
      |s - approx m dn lam (len c) q| ≤ C * len c ^ N * Real.exp (-len c) := by
  have hT := target_pos (m := m) (dn := dn) (lam := lam) q
  set T := target m dn lam q with hTdef
  obtain ⟨-, hφc, M, hM0, hM⟩ := phase_facts (triple m dn lam) (q.1 / 2)
  obtain ⟨M', hM', hroot⟩ := approx_root (m := m) (dn := dn) (lam := lam) q
  obtain ⟨N, C, c₀, hc₀, hconn⟩ := connection hpar hmn hq.1 hq.2 (x₀ := T / 2) (x₁ := 2 * T) (half_pos hT)
  have hR1 : (1 : ℝ) ≤ q.1 := by exact_mod_cast hq.1
  refine ⟨N, (4 + 16 * q.1) * (|C| + 1), ?_⟩
  have hB : 0 < |C| + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hc₀, len_atTop.eventually hroot, len_atTop.eventually_ge_atTop 1, len_atTop.eventually_gt_atTop (2 * M),
    len_atTop.eventually_gt_atTop (4 * M' / T), len_atTop.eventually_gt_atTop (2 * T),
    len_atTop.eventually (eventually_small (|C| + 1) N 0 (show (0 : ℝ) < 1 / 24 by norm_num)),
    len_atTop.eventually (eventually_small (|C| + 1) N 0 (show (0 : ℝ) < T / 64 by positivity)),
    len_atTop.eventually (eventually_small (|C| + 1) N 1 (show (0 : ℝ) < T / 8 by positivity))]
    with c hc hs hL1 hLM hLM' hLT hε1 hε2 hε3
  obtain ⟨p₀, hp₀, hY, h1, h2⟩ := hs
  obtain ⟨E, η, hE, hη, hall⟩ := hconn c hc
  have hexp := sq_eq_exp hc.1
  set L := len c with hLdef
  have hL0 : 0 < L := by linarith
  set ε := (|C| + 1) * L ^ N * Real.exp (-L) with hεdef
  have hε : 0 < ε := by positivity
  have hCε : C * c ^ 2 * L ^ N ≤ ε := by
    rw [hexp, hεdef, show C * Real.exp (-L) * L ^ N = C * (L ^ N * Real.exp (-L)) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
  rw [pow_zero, div_one] at hε1 hε2
  rw [pow_one, lt_div_iff₀ hL0] at hε3
  -- the interval around the root
  set h := 16 * ε / L with hh
  have hhL : h * L = 16 * ε := div_mul_cancel₀ _ hL0.ne'
  have hh0 : 0 < h := by positivity
  have h3 : |p₀ * L - T| ≤ T / 4 := h2.trans (by rw [div_le_iff₀ hL0]; rw [div_lt_iff₀ hT] at hLM'; linarith)
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  have hsub : ∀ p ∈ Icc (p₀ - h) (p₀ + h), p ∈ Icc (T / 2 / L) (2 * T / L) := fun p hp => by
    constructor
    · rw [div_le_iff₀ hL0]
      nlinarith [mul_le_mul_of_nonneg_right hp.1 hL0.le]
    · rw [le_div_iff₀ hL0]
      nlinarith [mul_le_mul_of_nonneg_right hp.2 hL0.le]
  have h01 : ∀ p ∈ Icc (T / 2 / L) (2 * T / L), p ∈ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨(by positivity : 0 ≤ T / 2 / L).trans hp.1, hp.2.trans ((div_le_one hL0).2 hLT.le)⟩
  have hMh : M * h ≤ 8 * ε := by nlinarith
  obtain ⟨p, hp, hSp⟩ := exists_zero hφc hM hh0 hhL hMh hε hε1 hp₀ h1 (fun p hp => h01 p (hsub p hp)) (hη.mono hsub)
    fun p hp => (hall p (hsub p hp)).2.1.trans hCε
  have hp' := hsub p hp
  have hppos : 0 < p := lt_of_lt_of_le (by positivity) hp'.1
  obtain ⟨hE1, -, f, g, hf, hg, hf1, hg1, hf2, hg2, B, B', hB', hf3, hg3, hBB⟩ := hall p hp'
  -- the ratio is real
  have him : (B / B').im = 0 := by
    rw [hBB]
    exact im_zero (ratio_reflect hpar hmn hq hppos L) hSp
  have hBim : (B * conj B').im = 0 := by
    have h6 : B * conj B' = B / B' * (Complex.normSq B' : ℂ) := by
      rw [← Complex.mul_conj, ← mul_assoc, div_mul_cancel₀ _ hB']
    rw [h6, Complex.im_mul_ofReal, him, zero_mul]
  -- the number `4 Im E`
  have hEim : |(E p).im - q.1 * p / 4| ≤ ε := im_near (hE1.trans hCε)
  obtain ⟨h6, h7⟩ := abs_le.1 hEim
  have hpL : T / 2 ≤ p * L := (div_le_iff₀ hL0).1 hp'.1
  have h8 : ε < p / 4 := by
    refine lt_of_mul_lt_mul_right ?_ hL0.le
    linarith
  have hEpos : 0 < (E p).im := by nlinarith
  refine ⟨4 * (E p).im, by linarith, linear_test hpar hc.1 hq.1 hq.2 hppos hEpos hf hg hf1 hg1 hf2 hg2 hf3 hg3 hBim, ?_⟩
  have hhε : h ≤ 16 * ε := div_le_self (by positivity) hL1
  have h9 : |p - p₀| ≤ h := abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rw [hY, show 4 * (E p).im - q.1 * p₀ = 4 * ((E p).im - q.1 * p / 4) + q.1 * (p - p₀) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), Nat.abs_cast]
  have h10 := mul_le_mul_of_nonneg_left (h9.trans hhε) (by linarith : (0 : ℝ) ≤ q.1)
  calc _ ≤ 4 * ε + q.1 * (16 * ε) := by linarith
    _ = _ := by rw [hεdef]; ring

end PhaseRule.Rule
