/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): a singular value near each approximate level, together with the data of the
two solutions. This is the construction in `PhaseRule/RuleExact.lean` with all its data kept.
-/
import HearingSpins.ExpCalc
import PhaseRule.RuleExact

namespace HearingSpins.ExpLevel

open Complex Filter Topology Set FreeEnd HalfStrip PhaseRule PhaseRule.Rule PhaseRule.Connection
open scoped ComplexConjugate

/-- The data at one `c`. -/
structure Rec where
  p₀ : ℝ
  p : ℝ
  E : ℂ
  η : ℂ
  f : ℂ → ℂ
  g : ℂ → ℂ
  B : ℂ
  B' : ℂ

instance : Nonempty Rec := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩

variable {m dn : ℕ} {lam : ℤ}

/-- The properties of the data for the record `q`. -/
structure Ok (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) (N : ℕ) (C c : ℝ) (x : Rec) : Prop where
  p₀_mem : x.p₀ ∈ Ioo (0 : ℝ) 1
  root : x.p₀ * len c + phase (triple m dn lam) (q.1 / 2) x.p₀ = target m dn lam q
  p₀_low : target m dn lam q / 2 / len c ≤ x.p₀
  p_mem : x.p ∈ Ioo (0 : ℝ) 1
  p_low : target m dn lam q / 2 / len c ≤ x.p
  p_high : x.p ≤ 2 * target m dn lam q / len c
  near : |x.p - x.p₀| ≤ C * (c ^ 2 * len c ^ N)
  zero : Real.sin (x.p * len c + phase (triple m dn lam) (q.1 / 2) x.p - target m dn lam q) * (1 + x.η.re) +
    Real.cos (x.p * len c + phase (triple m dn lam) (q.1 / 2) x.p - target m dn lam q) * x.η.im = 0
  E_near : ‖x.E - kp (q.1 / 2) x.p ^ 2 / 4‖ ≤ C * (c ^ 2 * len c ^ N)
  η_near : ‖x.η‖ ≤ C * (c ^ 2 * len c ^ N)
  f_sol : IsSol m (dn / 2) lam (c ^ 2) x.E x.f
  g_sol : IsSol m (dn / 2) lam (c ^ 2) x.E x.g
  f_mult : HasMultiplier (mu (kp (q.1 / 2) x.p)) x.f
  g_mult : HasMultiplier (mu (-kp (q.1 / 2) x.p)) x.g
  f_sing : SingularAt m x.f 1
  g_sing : SingularAt m x.g 1
  B'_ne : x.B' ≠ 0
  f_grow : GrowsLike lam (c ^ 2) x.f x.B
  g_grow : GrowsLike lam (c ^ 2) x.g x.B'
  ratio : x.B / x.B' = exp (kp (q.1 / 2) x.p * len c) * bigQ (triple m dn lam) (kp (q.1 / 2) x.p) * (1 + x.η)
  E_pos : 0 < x.E.im
  sing : IsSingular (stripGraph m (dn / 2) lam c (Even dn)) (4 * x.E.im)

theorem exact_data (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {q : ℕ × ℕ} (hq : IsRecord dn q) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ x, Ok m dn lam q N C c x := by
  have hT := target_pos (m := m) (dn := dn) (lam := lam) q
  set T := target m dn lam q with hTdef
  obtain ⟨-, hφc, M, hM0, hM⟩ := phase_facts (triple m dn lam) (q.1 / 2)
  obtain ⟨M', hM', hroot⟩ := approx_root (m := m) (dn := dn) (lam := lam) q
  obtain ⟨N, C, c₀, hc₀, hconn⟩ := PhaseRule.connection hpar hmn hq.1 hq.2 (x₀ := T / 2) (x₁ := 2 * T) (half_pos hT)
  have hR1 : (1 : ℝ) ≤ q.1 := by exact_mod_cast hq.1
  refine ⟨N, 16 * (|C| + 1), by positivity, ?_⟩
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
  have hεe : ε = (|C| + 1) * (c ^ 2 * L ^ N) := by rw [hexp, hεdef]; ring
  have hCε : C * c ^ 2 * L ^ N ≤ ε := by
    rw [hexp, hεdef, show C * Real.exp (-L) * L ^ N = C * (L ^ N * Real.exp (-L)) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
  rw [pow_zero, div_one] at hε1 hε2
  rw [pow_one, lt_div_iff₀ hL0] at hε3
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
  obtain ⟨hE1, hη1, f, g, hf, hg, hf1, hg1, hf2, hg2, B, B', hB', hf3, hg3, hBB⟩ := hall p hp'
  have him : (B / B').im = 0 := by
    rw [hBB]
    exact im_zero (ratio_reflect hpar hmn hq hppos L) hSp
  have hBim : (B * conj B').im = 0 := by
    have h6 : B * conj B' = B / B' * (Complex.normSq B' : ℂ) := by
      rw [← Complex.mul_conj, ← mul_assoc, div_mul_cancel₀ _ hB']
    rw [h6, Complex.im_mul_ofReal, him, zero_mul]
  have hEim : |(E p).im - q.1 * p / 4| ≤ ε := im_near (hE1.trans hCε)
  obtain ⟨h6, h7⟩ := abs_le.1 hEim
  have hpL : T / 2 ≤ p * L := (div_le_iff₀ hL0).1 hp'.1
  have h8 : ε < p / 4 := by
    refine lt_of_mul_lt_mul_right ?_ hL0.le
    linarith
  have hEpos : 0 < (E p).im := by nlinarith
  have hhε : h ≤ 16 * ε := div_le_self (by positivity) hL1
  have h9 : |p - p₀| ≤ h := abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hk : kp ((q.1 : ℝ) / 2) p = (q.1 : ℂ) / 2 + p * I := by unfold Connection.kp; push_cast; rfl
  have hk' : exp (-(Real.pi * I * ((q.1 : ℂ) / 2 + p * I))) = mu (-((q.1 : ℂ) / 2 + p * I)) := by unfold mu; congr 1; ring
  have hbig : ε ≤ 16 * (|C| + 1) * (c ^ 2 * L ^ N) := by rw [mul_assoc, ← hεe]; linarith
  have hp1 : p < 1 := lt_of_le_of_lt hp'.2 (by rw [div_lt_one hL0]; exact hLT)
  exact ⟨⟨p₀, p, E p, η p, f, g, B, B'⟩,
    { p₀_mem := hp₀
      root := h1
      p₀_low := (hsub p₀ ⟨by linarith, by linarith⟩).1
      p_mem := ⟨hppos, hp1⟩
      p_low := hp'.1
      p_high := hp'.2
      near := (h9.trans hhε).trans (by rw [mul_assoc, ← hεe])
      zero := hSp
      E_near := by simp only [hk]; exact (hE1.trans hCε).trans hbig
      η_near := (hη1.trans hCε).trans hbig
      f_sol := hf
      g_sol := hg
      f_mult := by simp only [hk]; exact hf1
      g_mult := by simp only [hk]; rw [← hk']; exact hg1
      f_sing := hf2
      g_sing := hg2
      B'_ne := hB'
      f_grow := hf3
      g_grow := hg3
      ratio := by simp only [hk]; exact hBB
      E_pos := hEpos
      sing := PhaseRule.linear_test hpar hc.1 hq.1 hq.2 hppos hEpos hf hg hf1 hg1 hf2 hg2 hf3 hg3 hBim }⟩

end HearingSpins.ExpLevel
