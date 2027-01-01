/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.4, part 10: the local equation of a state: against a test vector in a window of the pair `(1, 2)`, the half sum acts as the number
`L + tauP` (`state_local`).
-/
import ConservedQuantity.DigamCoord
import ConservedQuantity.DigamSplit
import ConservedQuantity.DigamWinB

namespace ConservedQuantity.Digam

open Matrix Finset VolumeGap ThreePairings PairingMeasurements PairingMeasurements.Radial PairingMeasurements.State PairingMeasurements.StateSite SectorRow SectorDat Filter Topology
open PairingMeasurements.Wave (mm mm_mono)

/-- The bound of the constant. -/
lemma tauP_bound (r : ℕ × ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ Set.Ioo (0 : ℝ) 1, |tauP r p| ≤ B := by
  have hq : 0 < (1 + (r.1 : ℝ) / 2) / 2 := by positivity
  refine ⟨|mm ((1 + (r.1 : ℝ) / 2) / 2) 0| + |mm ((1 + (r.1 : ℝ) / 2) / 2) 1|, by positivity, fun p hp => ?_⟩
  rw [← (mm_tau (r := r) rfl).1]
  have h1 := mm_mono hq le_rfl hp.1.le
  have h2 := mm_mono hq hp.1.le hp.2.le
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (mm ((1 + (r.1 : ℝ) / 2) / 2) 0), abs_nonneg (mm ((1 + (r.1 : ℝ) / 2) / 2) 1)]
  · linarith [le_abs_self (mm ((1 + (r.1 : ℝ) / 2) / 2) 1), abs_nonneg (mm ((1 + (r.1 : ℝ) / 2) / 2) 0)]

/-- `K - τ` on a state, `K` the half sum. -/
noncomputable def resid (a : Fin 5 → ℕ) (τ : ℝ) (ψ : EuclideanSpace ℂ (SpinIndex a)) : EuclideanSpace ℂ (SpinIndex a) :=
  op a 1 2 (fun l => dg (1 + l)) ψ + op a 2 3 (fun l => dg (1 + l)) ψ - (τ : ℂ) • ψ

lemma resid_sum {ι : Type*} (a : Fin 5 → ℕ) (τ : ℝ) (s : Finset ι) (f : ι → EuclideanSpace ℂ (SpinIndex a)) : resid a τ (∑ j ∈ s, f j) = ∑ j ∈ s, resid a τ (f j) := by
  unfold resid op
  simp only [map_sum, smul_sum, sum_add_distrib, sum_sub_distrib]

/-- One sector. -/
lemma local_sec {S i : ℕ} {r : ℕ × ℕ} (hS : 0 < S) (hS2 : Even S) (hR0 : 0 < r.1) (hR : r.1 ≤ S) (hR2 : r.1 % 2 = S % 2) {Cg : ℝ} (hCg : 0 ≤ Cg) {p : ℕ → ℝ} (hg : ∀ᶠ b in atTop, GridWave S i r Cg b (p b))
    {H : ℤ} (hH : H ∈ sectors S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b : ℕ in atTop, ∀ u : ℝ, 2 ≤ u → u ^ 8 ≤ (b : ℝ) + 1 → ∀ ψ, IsState S 0 b i ψ → ∀ φ ∈ invariantSpace (spins S 0 b), ‖φ‖ ≤ 1 →
      op (spins S 0 b) 1 2 (win (u ^ 4 / (1 + S)) ((1 + S) * ((b : ℝ) + 1) / u ^ 4)) φ = φ →
        ‖inner ℂ φ (resid (spins S 0 b) (bigL 0 b + tauP r (p b)) (pr (spins S 0 b) (yy 0 b H) ψ))‖ ≤ C * (4 + bigL 0 b) ^ 3 / u := by
  obtain ⟨al, be, Δ, C₀, K, hbe, hsum, hK, hc⟩ := sec_coords hS hS2 hR0 hR hR2 hCg hg hH
  obtain ⟨B, hB, hBt⟩ := tauP_bound r
  have hS0 : (0 : ℝ) ≤ S := S.cast_nonneg
  obtain ⟨C, hC, h⟩ := sector_win al be Δ C₀ (K + √K) (1 + |C₀| + B) (1 + S) hbe hsum (by positivity) (by positivity) (by linarith)
  refine ⟨C, hC, ?_⟩
  have hL : Tendsto (bigL 0) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto 0)
  filter_upwards [hc, hg, hL.eventually_ge_atTop (1 + K ^ 2), eventually_ge_atTop 1] with b hb hgb hLb hb1 u hu huM ψ hψ φ hφ hφ1 hw
  obtain ⟨m, P, P', hP, hD, hLn, hn1, hn2, hst⟩ := hb
  obtain ⟨t, c, ρ, ht, hct, hcm, hρ0, hρ, hz⟩ := hst ψ hψ
  have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hψi : ψ ∈ invariantSpace (spins S 0 b) := by rcases hψ with h | h <;> exact h.1
  have hψn : ‖ψ‖ = 1 := by rcases hψ with h | h <;> exact h.2.1
  generalize hDD : dat _ _ _ _ m.F = D at *
  have hn : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hl : 0 ≤ Real.log D.n := Real.log_nonneg hn
  have hu0 : 0 < u := by linarith
  have hL1 : 1 ≤ bigL 0 b := by nlinarith [sq_nonneg K]
  have hsL : 1 ≤ √(bigL 0 b) := by rw [Real.one_le_sqrt]; exact hL1
  have hKL : K ≤ √(bigL 0 b) := Real.le_sqrt_of_sq_le (by linarith)
  have hu4 : u ^ 4 ≤ (b : ℝ) + 1 := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans huM
  have hLe : bigL 0 b = Real.log ((b : ℝ) + 1) := by unfold bigL; rw [bigM_zero]
  have hlog : Real.log D.n ≤ 1 + bigL 0 b := by
    have h1 : Real.log D.n ≤ Real.log (2 * ((b : ℝ) + 1)) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul two_ne_zero (by positivity), ← hLe] at h1
    linarith [Real.log_two_lt_d9]
  have hτ : |bigL 0 b + tauP r (p b)| ≤ (1 + |C₀| + B) * (2 + Real.log D.n) := by
    have h1 := hBt _ hgb.1.1
    have h2 : C₀ / D.n ≤ |C₀| := (div_le_div_of_nonneg_right (le_abs_self C₀) (by linarith)).trans (div_le_self (abs_nonneg _) hn)
    have h3 := (abs_le.1 hLn).2
    have h4 : |bigL 0 b| = bigL 0 b := abs_of_nonneg (by linarith)
    have h5 := abs_add_le (bigL 0 b) (tauP r (p b))
    nlinarith [mul_nonneg (abs_nonneg C₀) hl, mul_nonneg hB hl, abs_nonneg C₀]
  have hρ' : √(∑ i ∈ range D.n, ρ i ^ 2) ≤ (K + √K) / u := by
    have h1 : bigM 0 b ^ (-(1 / 4) : ℝ) ≤ (1 / u) ^ 2 := by
      rw [bigM_zero]
      have h2 : ((b : ℝ) + 1) ^ (-(1 / 4) : ℝ) ≤ (u ^ 8) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) huM (by norm_num)
      refine h2.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast u 8, ← Real.rpow_mul hu0.le, show ((8 : ℕ) : ℝ) * (-(1 / 4)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast, one_div, inv_pow]
    refine (Real.sqrt_le_sqrt (hρ.trans (mul_le_mul_of_nonneg_left h1 hK))).trans ?_
    rw [Real.sqrt_mul hK, Real.sqrt_sq (by positivity), mul_one_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hK) hu0.le
  have key := h (spins S 0 b) (yy 0 b H) D _ P P' m.e hP hD ((b : ℝ) + 1) u (bigL 0 b) (bigL 0 b + tauP r (p b)) t c ρ (co m.e ψ) φ (le_of_eq ?_) hu hu4 (by linarith) hLn ht
    (hct.trans ((div_le_one (by linarith)).2 hKL)) hτ (hcm.imp id fun h => by rw [h]) hρ0 hρ' (fun i hi => (hz i hi).trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (er_nonneg _ _)) _))
    (hψn ▸ nr_co hP.frame hψi) hφ hφ1 hw
  · unfold resid
    rw [form_sec hP _ φ hψi]
    refine key.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) hC) hu0.le)
  · change ((b : ℝ) + 1) ^ 2 = (((b + 0 : ℕ) : ℝ) + 1) * (((b + 0 : ℕ) : ℝ) + 1)
    rw [add_zero]; ring
  · exact (div_le_self hK hsL).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

/-- **The local equation of a state.** -/
theorem state_local {S i : ℕ} {r : ℕ × ℕ} (hS : 0 < S) (hS2 : Even S) (hR0 : 0 < r.1) (hR : r.1 ≤ S) (hR2 : r.1 % 2 = S % 2) {Cg : ℝ} (hCg : 0 ≤ Cg) {p : ℕ → ℝ} (hg : ∀ᶠ b in atTop, GridWave S i r Cg b (p b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b : ℕ in atTop, ∀ u : ℝ, 2 ≤ u → u ^ 8 ≤ (b : ℝ) + 1 → ∀ ψ, IsState S 0 b i ψ → ∀ φ ∈ invariantSpace (spins S 0 b), ‖φ‖ ≤ 1 →
      op (spins S 0 b) 1 2 (win (u ^ 4 / (1 + S)) ((1 + S) * ((b : ℝ) + 1) / u ^ 4)) φ = φ → ‖inner ℂ φ (resid (spins S 0 b) (bigL 0 b + tauP r (p b)) ψ)‖ ≤ C * (4 + bigL 0 b) ^ 3 / u := by
  have h : ∀ H ∈ sectors S, _ := fun H hH => local_sec (i := i) hS hS2 hR0 hR hR2 hCg hg hH
  choose! C hC h using h
  refine ⟨∑ H ∈ sectors S, C H, sum_nonneg hC, ?_⟩
  filter_upwards [(eventually_all_finset _).2 h, eventually_ge_atTop S] with b hb hbS u hu huM ψ hψ φ hφ hφ1 hw
  conv_lhs => rw [← pr_sum hbS ψ, resid_sum, inner_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun H hH => hb H hH u hu huM ψ hψ φ hφ hφ1 hw).trans (le_of_eq ?_))
  rw [sum_mul, sum_div]

end ConservedQuantity.Digam
