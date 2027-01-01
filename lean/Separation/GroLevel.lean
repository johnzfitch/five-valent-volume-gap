/-
A pair with the known parameter for each record, close to the approximate level. The proof is the one of `Rule.exact_level`; only the last step keeps the pair and the parameter.
-/
import Separation.GroProf
import PhaseRule.RuleExact

namespace Separation.Weak

open Filter Topology Set FreeEnd HalfStrip PhaseRule PhaseRule.Rule
open scoped ComplexConjugate

variable {m dn : ℕ} {lam : ℤ}

lemma small_sq {p b r : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h2 : p ≤ b) (hr : 0 ≤ r) : p ^ 2 / 4 + r * p / 4 ≤ b * (r + 1) := by
  have a := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ r + 1)
  have b1 : p ^ 2 ≤ p := by nlinarith
  have b2 := mul_nonneg hr h0
  linarith

/-- **A pair for each record.** -/
theorem exact_pair (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {q : ℕ × ℕ} (hq : IsRecord dn q) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ > 0, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ E : ℂ, 0 < E.im ∧ |4 * E.im * len c - beta m dn lam q| ≤ δ + D / len c ∧ ‖E - (q.1 : ℂ) ^ 2 / 16‖ ≤ δ + D / len c ∧
      ∃ v : H × H, v ∈ Gro.ES m dn lam c (4 * E.im) ∧ v ≠ 0 ∧ WP m dn lam (c ^ 2) E (v.1, (4 * E.im)⁻¹ • v.2) := by
  have hT := target_pos (m := m) (dn := dn) (lam := lam) q
  set T := target m dn lam q with hTdef
  obtain ⟨-, hφc, M, hM0, hM⟩ := phase_facts (triple m dn lam) (q.1 / 2)
  obtain ⟨M', hM', hroot⟩ := approx_root (m := m) (dn := dn) (lam := lam) q
  obtain ⟨N, C, c₀, hc₀, hconn⟩ := connection hpar hmn hq.1 hq.2 (x₀ := T / 2) (x₁ := 2 * T) (half_pos hT)
  have hR1 : (1 : ℝ) ≤ q.1 := by exact_mod_cast hq.1
  refine ⟨q.1 * M' + 2 * T * (q.1 + 1), by positivity, fun δ hδ => ?_⟩
  have hB : 0 < |C| + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hc₀, len_atTop.eventually hroot, len_atTop.eventually_ge_atTop 1, len_atTop.eventually_gt_atTop (2 * M),
    len_atTop.eventually_gt_atTop (4 * M' / T), len_atTop.eventually_gt_atTop (2 * T),
    len_atTop.eventually (eventually_small (|C| + 1) N 0 (show (0 : ℝ) < 1 / 24 by norm_num)),
    len_atTop.eventually (eventually_small (|C| + 1) N 0 (show (0 : ℝ) < T / 64 by positivity)),
    len_atTop.eventually (eventually_small (|C| + 1) N 1 (show (0 : ℝ) < T / 8 by positivity)),
    len_atTop.eventually (eventually_small (|C| + 1) N 1 (show (0 : ℝ) < δ / (4 + 16 * q.1) by positivity)),
    len_atTop.eventually (eventually_small (|C| + 1) N 0 (show (0 : ℝ) < δ by positivity))]
    with c hc hs hL1 hLM hLM' hLT hε1 hε2 hε3 hε4 hε5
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
  rw [pow_zero, div_one] at hε1 hε2 hε5
  rw [pow_one, lt_div_iff₀ hL0] at hε3 hε4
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
  refine ⟨E p, hEpos, ?_, ?_, pair_of_solutions hpar hc.1 hq.2 hppos hEpos hf hg hf1 hg1 hf2 hg2 hf3 hg3 hBim⟩
  · -- the product with the length
    have h9 : |p - p₀| ≤ h := abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have a1 : |((E p).im - q.1 * p / 4) * L| ≤ ε * L := by
      rw [abs_mul, abs_of_pos hL0]; exact mul_le_mul_of_nonneg_right hEim hL0.le
    have a2 : |(p - p₀) * L| ≤ 16 * ε := by
      rw [abs_mul, abs_of_pos hL0, ← hhL]; exact mul_le_mul_of_nonneg_right h9 hL0.le
    have a3 : ε * L * (4 + 16 * q.1) < δ := (lt_div_iff₀ (by positivity)).1 hε4
    have a4 : ε ≤ ε * L := le_mul_of_one_le_right hε.le hL1
    rw [beta_eq, ← hTdef, show 4 * (E p).im * L - q.1 * T = 4 * (((E p).im - q.1 * p / 4) * L) + q.1 * ((p - p₀) * L) + q.1 * (p₀ * L - T) by ring]
    have b1 : |4 * (((E p).im - q.1 * p / 4) * L)| ≤ 4 * (ε * L) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have b2 : |q.1 * ((p - p₀) * L)| ≤ q.1 * (16 * (ε * L)) := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have b3 : |q.1 * (p₀ * L - T)| ≤ q.1 * (M' / L) := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have b4 : 0 ≤ 2 * T * (q.1 + 1) / L := by positivity
    have b5 : (q.1 * M' + 2 * T * (q.1 + 1)) / L = q.1 * (M' / L) + 2 * T * (q.1 + 1) / L := by ring
    rw [b5]
    refine (abs_add_three _ _ _).trans ?_
    linarith
  · -- the real part
    have hp1 := (h01 p hp').2
    have hpT : p ≤ 2 * T / L := hp'.2
    have e : E p - (q.1 : ℂ) ^ 2 / 16 = (E p - ((q.1 : ℂ) / 2 + p * Complex.I) ^ 2 / 4) + ((-(p ^ 2 / 4) : ℝ) + (q.1 * p / 4 : ℝ) * Complex.I) := by
      push_cast; linear_combination (p : ℂ) ^ 2 / 4 * Complex.I_sq
    have a1 : ‖((-(p ^ 2 / 4) : ℝ) : ℂ) + (q.1 * p / 4 : ℝ) * Complex.I‖ ≤ p ^ 2 / 4 + q.1 * p / 4 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have a2 : p ^ 2 / 4 + q.1 * p / 4 ≤ (2 * T / L) * (q.1 + 1) := small_sq hppos.le hp1 hpT (Nat.cast_nonneg _)
    have b5 : (q.1 * M' + 2 * T * (q.1 + 1)) / L = q.1 * M' / L + (2 * T / L) * (q.1 + 1) := by ring
    have b6 : 0 ≤ q.1 * M' / L := by positivity
    rw [b5, e]
    refine (norm_add_le _ _).trans ?_
    linarith [hE1.trans hCε]

end Separation.Weak
