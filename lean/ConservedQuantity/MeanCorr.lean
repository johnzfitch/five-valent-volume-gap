/-
"The Other Conserved Quantity" (`conserved.tex`), Corollary 6.1: the first correction to the mean of `D`, from the value of the digamma sum and the limits of the shares.
-/
import ConservedQuantity.MeanSum
import PairingMeasurements.WaveDigamma

namespace ConservedQuantity.MeanC

open Finset VolumeGap ThreePairings PairingMeasurements Filter Topology

lemma gap_bound {l : ℝ} (hl : 0 ≤ l) : 0 ≤ gap l ∧ gap l ≤ 1 / (1 + l) := by
  have h0 : 0 < 1 + l := by linarith
  have h1 := PhaseRule.PhaseAux.psi_le_log h0
  have h2 := PhaseRule.PhaseAux.log_le_psi h0
  rw [ConstNum.psi_succ h0] at h2
  unfold gap psi
  exact ⟨by linarith, by linarith⟩

/-- The frequency of a record is `O(1 / log M)`. -/
lemma freq_bound (S m dn : ℕ) (lam : ℤ) (r : ℕ × ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ M p, IsFrequency S m dn lam M r p → p * Real.log M ≤ A := by
  obtain ⟨h0, -, K, hK0, hK⟩ := PhaseRule.Rule.phase_facts (PhaseRule.triple m dn lam) (r.1 / 2)
  obtain ⟨h0', -, K', hK0', hK'⟩ := TwoReflections.Prediction.primitive_facts (TwoReflections.Prediction.continuous_rate (J := (S / 2 : ℝ)) (by positivity))
  refine ⟨|Real.pi * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2)| + 2 * K' + K, by positivity, fun M p ⟨hp, h⟩ => ?_⟩
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have h1 := hK 0 m0 p m1
  have h2 := hK' 0 m0 p m1
  rw [h0, sub_zero, sub_zero, abs_of_pos hp.1] at h1
  rw [h0', sub_zero, sub_zero, abs_of_pos hp.1] at h2
  have h3 : TwoReflections.gammaPhase (S / 2) p ≤ K' := by
    have h4 := (le_abs_self _).trans h2
    unfold TwoReflections.gammaPhase
    exact h4.trans (by nlinarith [hp.2])
  have h5 := (neg_abs_le (PhaseRule.phase (PhaseRule.triple m dn lam) (r.1 / 2) p))
  have h6 : K * p ≤ K := by nlinarith [hp.2]
  linarith [le_abs_self (Real.pi * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2))]

/-- The digamma function near the real axis. -/
lemma mm_near {q : ℝ} (hq : 0 < q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Set.Ioo (0 : ℝ) 1, |(logDeriv Complex.Gamma (q + Complex.I * p / 2)).re - psi q| ≤ C * p ^ 2 := by
  obtain ⟨C, hC, h⟩ := Wave.mm_small hq
  refine ⟨|Wave.cq q| + C, by positivity, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := h p
  have e : (logDeriv Complex.Gamma (q + Complex.I * p / 2)).re - psi q = Wave.mm q p - Radial.dg q := by
    unfold Wave.mm Radial.dg psi Complex.digamma
    congr 4
    push_cast; ring
  have h3 : p ^ 4 ≤ p ^ 2 := pow_le_pow_of_le_one hp.1.le hp.2.le (by norm_num)
  have h4 : 0 ≤ p ^ 2 := sq_nonneg p
  rw [e, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h3 hC, mul_le_mul_of_nonneg_right (neg_abs_le (Wave.cq q)) h4]
  · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (Wave.cq q)) h4, mul_nonneg hC h4]

/-- The sum over the shares converges. -/
lemma sum_limit {U : ℕ → ℝ} (h0 : ∀ l, 0 ≤ U l) (hs : Summable fun l : ℕ => U l / (1 + l)) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) : ∃ (l₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (b : ℕ) (s : ℕ → ℝ), l₀ ≤ b →
    (∀ l, 0 ≤ s l) → (∀ l < l₀, |s l - U l| < δ) → ∑ l ∈ range (b + 1) with l₀ ≤ l, s l / (1 + l) ≤ C / (1 + l₀) →
      |∑ l ∈ range (b + 1), gap l * s l - ∑' l : ℕ, U l * gap l| < ε := by
  have hg : ∀ l : ℕ, 0 ≤ gap l ∧ gap l ≤ 1 / (1 + l) := fun l => gap_bound l.cast_nonneg
  have hs' : Summable fun l : ℕ => U l * gap l := Summable.of_nonneg_of_le (fun l => mul_nonneg (h0 l) (hg l).1)
    (fun l => by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (hg l).2 (h0 l)) hs
  have h1 := Metric.tendsto_atTop.1 hs'.hasSum.tendsto_sum_nat (ε / 4) (by linarith)
  obtain ⟨N, hN⟩ := h1
  obtain ⟨N', hN'⟩ := exists_nat_gt (4 * C / ε)
  set l₀ := max N N' with hl0
  refine ⟨l₀, ε / (4 * (l₀ + 1)), by positivity, fun b s hb hs0 hclose htail => ?_⟩
  have h2 := hN l₀ (le_max_left _ _)
  rw [Real.dist_eq] at h2
  have h3 : C / (1 + (l₀ : ℝ)) < ε / 4 := by
    have h4 : (N' : ℝ) ≤ l₀ := by exact_mod_cast le_max_right N N'
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN'
    nlinarith
  have h5 : ∑ l ∈ range (b + 1), gap l * s l = ∑ l ∈ range l₀, gap l * s l + ∑ l ∈ range (b + 1) with l₀ ≤ l, gap l * s l := by
    rw [← sum_filter_add_sum_filter_not (range (b + 1)) (fun l => l < l₀)]
    congr 1
    · refine sum_congr ?_ fun _ _ => rfl
      ext l; simp only [mem_filter, mem_range]; omega
    · exact sum_congr (by ext l; simp only [mem_filter, mem_range, not_lt]) fun _ _ => rfl
  have h6 : |∑ l ∈ range (b + 1) with l₀ ≤ l, gap l * s l| ≤ C / (1 + l₀) := by
    rw [abs_of_nonneg (sum_nonneg fun l _ => mul_nonneg (hg l).1 (hs0 l))]
    refine le_trans (sum_le_sum fun l _ => ?_) htail
    rw [div_eq_mul_one_div, mul_comm (s l)]
    exact mul_le_mul_of_nonneg_right (hg l).2 (hs0 l)
  have h7 : |∑ l ∈ range l₀, gap l * s l - ∑ l ∈ range l₀, U l * gap l| ≤ ε / 4 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => ε / (4 * (l₀ + 1))) fun l hl => ?_).trans ?_
    · rw [show gap l * s l - U l * gap l = gap l * (s l - U l) by ring, abs_mul, abs_of_nonneg (hg l).1]
      have h8 : gap l ≤ 1 := (hg l).2.trans (by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
      exact (mul_le_of_le_one_left (abs_nonneg _) h8).trans (hclose l (mem_range.1 hl)).le
    · rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  rw [h5]
  have h9 := abs_le.1 h6
  have h10 := abs_le.1 h7
  have h11 := abs_lt.1 h2
  rw [abs_lt]
  constructor <;> linarith

/-- **Corollary 6.1.** -/
theorem mean_correction {S : ℕ} (hS : 0 < S) (hS2 : Even S) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S 0 0 0 0 i r) :
    ∃ U : ℕ → ℝ, (∀ l, ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ → |pairShare S b l ψ - U l| < ε) ∧
      Summable (fun l : ℕ => U l * (Real.log (1 + l) - psi (1 + l))) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ →
        |bigL 0 b * ((inner ℂ ψ (act (opD (spins S 0 b) (bigL 0 b) 0) ψ)).re - psi ((1 + (r.1 / 2 : ℝ)) / 2)) -
          ∑' l : ℕ, U l * (Real.log (1 + l) - psi (1 + l))| < ε := by
  obtain ⟨r1, r2, r3⟩ := hr.1
  obtain ⟨U, u0, -, u1, u2⟩ := Share.share_limits hS hS2 r1 r2 (Nat.even_iff.2 (r3.trans (Nat.even_iff.1 hS2)))
  obtain ⟨u3, C, hC, u4⟩ := u2 i r.2 hr
  have hg : ∀ l : ℕ, 0 ≤ gap l ∧ gap l ≤ 1 / (1 + l) := fun l => gap_bound l.cast_nonneg
  refine ⟨U, fun l ε hε => (u3 l ε hε).mono fun _ h ψ hψ => (h ψ hψ).1, Summable.of_nonneg_of_le (fun l => mul_nonneg (u0 l) (hg l).1)
    (fun l => by rw [div_eq_mul_one_div (U l)]; exact mul_le_mul_of_nonneg_left (hg l).2 (u0 l)) u1, fun ε hε => ?_⟩
  obtain ⟨l₀, δ, hδ, hlim⟩ := sum_limit u0 u1 hC (half_pos hε)
  obtain ⟨η, hη, C₁, hval⟩ := digamma_value hS hS2 hr
  obtain ⟨A, hA, hfreq⟩ := freq_bound S 0 0 0 r
  have hq : (0 : ℝ) < (1 + (r.1 / 2 : ℝ)) / 2 := by positivity
  obtain ⟨C₂, hC₂, hmm⟩ := mm_near hq
  have hcast : Tendsto (fun b : ℕ => (b : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hLt : Tendsto (fun b : ℕ => Real.log ((b : ℝ) + 1)) atTop atTop := Real.tendsto_log_atTop.comp hcast
  have hsmall : Tendsto (fun b : ℕ => |C₁| / 2 * (Real.log ((b : ℝ) + 1) * ((b : ℝ) + 1) ^ (-η)) + C₂ * A ^ 2 / Real.log ((b : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x * x ^ (-η)) atTop (𝓝 0) := by
      refine (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.rpow_neg hx.le, div_eq_mul_inv]
    have h2 := ((h1.comp hcast).const_mul (|C₁| / 2)).add (hLt.const_div_atTop (C₂ * A ^ 2))
    simpa using h2
  have hall : ∀ᶠ b in atTop, ∀ l < l₀, ∀ ψ, IsState S 0 b i ψ → |pairShare S b l ψ - U l| < δ ∧ |Share.pairShare34 S b l ψ - U l| < δ := by
    have := (eventually_all_finset (range l₀)).2 fun l _ => u3 l δ hδ
    exact this.mono fun b h l hl => h l (mem_range.2 hl)
  filter_upwards [hall, u4 l₀, hval, hsmall.eventually (gt_mem_nhds (half_pos hε)), state_simple hS hS2 i, eventually_ge_atTop (max l₀ 1)] with b b1 b2 b3 b4 b5 b6 ψ hψ
  obtain ⟨p, hp, hval⟩ := b3
  have hb1 : (1 : ℝ) < (b : ℝ) + 1 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast (le_max_right l₀ 1).trans b6
    linarith
  set L := Real.log ((b : ℝ) + 1) with hL
  have hLpos : 0 < L := Real.log_pos hb1
  have hbL : bigL 0 b = L := Share.bigL_eq b
  obtain ⟨s, hs, hsψ⟩ : ∃ s ∈ ({1, -1} : Set ℝ), IsUnitEigen (spins S 0 b) (s * q S 0 b i) ψ := by
    rcases hψ with h | h
    · exact ⟨1, by simp, by rwa [one_mul]⟩
    · exact ⟨-1, by simp, by rwa [neg_one_mul]⟩
  obtain ⟨e, he, hee⟩ := hval s hs ψ hsψ
  have hmean := mean_eq (L := L) hsψ (b5 s hs ψ hsψ) he hbL.symm
  have hpos : ∀ l : ℕ, 0 ≤ pairShare S b l ψ ∧ 0 ≤ Share.pairShare34 S b l ψ := fun l => by
    unfold pairShare Share.pairShare34; rw [hbL]; exact ⟨by positivity, by positivity⟩
  have hT := hlim b (fun l => (pairShare S b l ψ + Share.pairShare34 S b l ψ) / 2) ((le_max_left _ _).trans b6) (fun l => by linarith [(hpos l).1, (hpos l).2])
    (fun l hl => by
      obtain ⟨h1, h2⟩ := b1 l hl ψ hψ
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    (by
      obtain ⟨h1, h2⟩ := b2 ψ hψ
      have : ∀ l ∈ (range (b + 1)).filter (fun l => l₀ ≤ l), (pairShare S b l ψ + Share.pairShare34 S b l ψ) / 2 / (1 + (l : ℝ)) =
          1 / 2 * (pairShare S b l ψ / (1 + l)) + 1 / 2 * (Share.pairShare34 S b l ψ / (1 + l)) := fun l _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith)
  -- the value of the digamma sum
  have h1 := hmm p hp.1
  have e1 : ((1 + (r.1 / 2 : ℝ) + Complex.I * p) / 2 : ℂ) = (((1 + (r.1 / 2 : ℝ)) / 2 : ℝ) : ℂ) + Complex.I * p / 2 := by push_cast; ring
  rw [e1] at hee
  set m := (logDeriv Complex.Gamma ((((1 + (r.1 / 2 : ℝ)) / 2 : ℝ) : ℂ) + Complex.I * p / 2)).re with hm
  set d := psi ((1 + (r.1 / 2 : ℝ)) / 2) with hd
  have hpL : p * L ≤ A := hfreq _ _ hp
  have h2 : L * (C₂ * p ^ 2) ≤ C₂ * A ^ 2 / L := by
    rw [le_div_iff₀ hLpos]
    have h3 : (p * L) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (mul_nonneg hp.1.1.le hLpos.le) hpL 2
    calc L * (C₂ * p ^ 2) * L = C₂ * (p * L) ^ 2 := by ring
      _ ≤ C₂ * A ^ 2 := mul_le_mul_of_nonneg_left h3 hC₂
  have h4 : |L * (e / 2 - L - d)| ≤ |C₁| / 2 * (L * ((b : ℝ) + 1) ^ (-η)) + C₂ * A ^ 2 / L := by
    rw [abs_mul, abs_of_pos hLpos]
    have h5 : |e / 2 - L - d| ≤ |C₁| / 2 * ((b : ℝ) + 1) ^ (-η) + C₂ * p ^ 2 := by
      have h6 : 0 ≤ ((b : ℝ) + 1) ^ (-η) := Real.rpow_nonneg (by linarith) _
      have h7 := abs_le.1 hee
      have h8 := abs_le.1 h1
      have h9 := mul_le_mul_of_nonneg_right (le_abs_self C₁) h6
      rw [abs_le]
      constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]
    calc L * |e / 2 - L - d| ≤ L * (|C₁| / 2 * ((b : ℝ) + 1) ^ (-η) + C₂ * p ^ 2) := mul_le_mul_of_nonneg_left h5 hLpos.le
      _ = |C₁| / 2 * (L * ((b : ℝ) + 1) ^ (-η)) + L * (C₂ * p ^ 2) := by ring
      _ ≤ _ := by linarith
  have e2 : (∑' l : ℕ, U l * (Real.log (1 + l) - psi (1 + l))) = ∑' l : ℕ, U l * gap l := rfl
  rw [e2, hbL, mul_sub, hmean]
  have h10 := abs_lt.1 hT
  have h11 := abs_le.1 h4
  rw [abs_lt]
  constructor <;> nlinarith [h10.1, h10.2, h11.1, h11.2, b4]

end ConservedQuantity.MeanC
