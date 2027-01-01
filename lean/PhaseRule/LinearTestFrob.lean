/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: the regular solution at a corner. The equation
`h'' + (1 + 2ν) h' / w = r h` with an even holomorphic `r` has an even holomorphic solution with `h(0) = 1`, by a power series.
-/
import Mathlib

namespace PhaseRule.LinearTest

open Filter Topology Set Metric

/-- The derivative of a power series, term by term. -/
theorem hasDerivAt_series {a : ℕ → ℂ} {C K : ℝ} (hK : 0 < K) (ha : ∀ j, ‖a j‖ ≤ C * K ^ j) {w : ℂ} (hw : ‖w‖ < 1 / K) :
    HasDerivAt (fun w => ∑' j, a j * w ^ j) (∑' j : ℕ, (j + 1) * a (j + 1) * w ^ j) w := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hw
  have hρ : 0 < ρ := (norm_nonneg w).trans_lt h1
  have hKρ : K * ρ < 1 := by rw [lt_div_iff₀ hK] at h2; linarith
  have hn : ‖K * ρ‖ < 1 := by rwa [Real.norm_of_nonneg (mul_pos hK hρ).le]
  have hu0 : Summable fun j : ℕ => (j : ℝ) ^ 1 * (K * ρ) ^ j := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hu : Summable fun j : ℕ => C / ρ * ((j : ℝ) ^ 1 * (K * ρ) ^ j) := hu0.mul_left (C / ρ)
  have hb : ∀ (j : ℕ) (y : ℂ), y ∈ ball (0 : ℂ) ρ → ‖a j * (j * y ^ (j - 1))‖ ≤ C / ρ * ((j : ℝ) ^ 1 * (K * ρ) ^ j) := fun j y hy => by
    rw [mem_ball_zero_iff] at hy
    rcases j with _ | j
    · simp
    · rw [norm_mul, norm_mul, norm_pow, Nat.add_sub_cancel, Complex.norm_natCast]
      calc ‖a (j + 1)‖ * (((j + 1 : ℕ) : ℝ) * ‖y‖ ^ j) ≤ C * K ^ (j + 1) * (((j + 1 : ℕ) : ℝ) * ρ ^ j) := by
            have h3 := ha (j + 1)
            have h4 : ‖y‖ ^ j ≤ ρ ^ j := pow_le_pow_left₀ (norm_nonneg y) hy.le j
            exact mul_le_mul h3 (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)) (by positivity) ((norm_nonneg _).trans h3)
        _ = C / ρ * (((j + 1 : ℕ) : ℝ) ^ 1 * (K * ρ) ^ (j + 1)) := by
            rw [mul_pow, pow_succ ρ, div_mul_eq_mul_div, eq_div_iff hρ.ne']; ring
  have hs : Summable fun j : ℕ => a j * (0 : ℂ) ^ j := summable_of_ne_finset_zero (s := {0}) fun j hj => by
    have : j ≠ 0 := by simpa using hj
    simp [this]
  have h0 : HasDerivAt (fun w => ∑' j, a j * w ^ j) (∑' j, a j * (j * w ^ (j - 1))) w :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected
      (fun j y _ => (hasDerivAt_pow j y).const_mul (a j)) hb (mem_ball_self hρ) hs (mem_ball_zero_iff.2 h1)
  have hs' : Summable fun j : ℕ => a j * (j * w ^ (j - 1)) := Summable.of_norm_bounded hu fun j => hb j w (mem_ball_zero_iff.2 h1)
  have e : (∑' j : ℕ, a j * (j * w ^ (j - 1))) = ∑' j : ℕ, (j + 1) * a (j + 1) * w ^ j := by
    rw [hs'.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    exact tsum_congr fun j => by push_cast; ring
  rwa [e] at h0

theorem summable_series {a : ℕ → ℂ} {C K : ℝ} (hK : 0 < K) (ha : ∀ j, ‖a j‖ ≤ C * K ^ j) {w : ℂ} (hw : ‖w‖ < 1 / K) :
    Summable fun j => ‖a j * w ^ j‖ := by
  have hKρ : K * ‖w‖ < 1 := by rw [lt_div_iff₀ hK] at hw; linarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((summable_geometric_of_lt_one (by positivity) hKρ).mul_left C)
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha j) (by positivity)

theorem shifted_bound {a : ℕ → ℂ} {C K : ℝ} (ha : ∀ j, ‖a j‖ ≤ C * K ^ j) (j : ℕ) :
    ‖((j : ℂ) + 1) * a (j + 1)‖ ≤ C * K * (2 * K) ^ j := by
  have h1 : ((j : ℝ) + 1) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j))
  have h2 : ‖((j : ℂ) + 1)‖ = j + 1 := by exact_mod_cast Complex.norm_natCast (j + 1)
  rw [norm_mul, h2, mul_pow]
  calc ((j : ℝ) + 1) * ‖a (j + 1)‖ ≤ 2 ^ j * (C * K ^ (j + 1)) := mul_le_mul h1 (ha _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The coefficients of the regular solution. -/
noncomputable def co (r : ℕ → ℂ) (ν : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | j + 2 => (∑ i : Fin (j + 1), r i * co r ν (j - i)) / ((j + 2) * (j + 2 + 2 * ν))
decreasing_by omega

theorem co_rec (r : ℕ → ℂ) {ν : ℝ} (hν : 0 ≤ ν) (j : ℕ) :
    ((j : ℂ) + 2) * (j + 2 + 2 * ν) * co r ν (j + 2) = ∑ i ∈ Finset.range (j + 1), r i * co r ν (j - i) := by
  have h1 : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (j : ℝ) + 2 ≠ 0)
  have h2 : ((j : ℂ) + 2 + 2 * ν) ≠ 0 := by exact_mod_cast (by positivity : (j : ℝ) + 2 + 2 * ν ≠ 0)
  rw [co, Finset.sum_range]
  field_simp

theorem co_bound {r : ℕ → ℂ} {ν M K : ℝ} (hν : 0 ≤ ν) (hK : 0 < K) (hr : ∀ i, ‖r i‖ ≤ M * K ^ i) (hM : M ≤ K ^ 2) :
    ∀ j, ‖co r ν j‖ ≤ 1 * K ^ j := by
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hr 0)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | j
    · simp [co]
    · simp [co]; positivity
    · have h1 : ‖((j : ℂ) + 2) * (j + 2 + 2 * ν)‖ = ((j : ℝ) + 2) * (j + 2 + 2 * ν) := by
        rw [show ((j : ℂ) + 2) * (j + 2 + 2 * ν) = (((j + 2) * (j + 2 + 2 * ν) : ℝ) : ℂ) by push_cast; ring, Complex.norm_of_nonneg (by positivity)]
      have h2 : ‖∑ i ∈ Finset.range (j + 1), r i * co r ν (j - i)‖ ≤ (j + 1) * (M * K ^ j) := by
        refine (norm_sum_le_of_le (n := fun _ => M * K ^ j) _ fun i hi => ?_).trans (by simp)
        have hi : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [norm_mul]
        calc ‖r i‖ * ‖co r ν (j - i)‖ ≤ (M * K ^ i) * (1 * K ^ (j - i)) :=
              mul_le_mul (hr i) (ih _ (by omega)) (norm_nonneg _) (by positivity)
          _ = M * K ^ j := by rw [one_mul, mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
      rw [← co_rec r hν, norm_mul, h1] at h2
      have h3 : ((j : ℝ) + 1) ≤ (j + 2) * (j + 2 + 2 * ν) := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have h4 : 0 < ((j : ℝ) + 2) * (j + 2 + 2 * ν) := by positivity
      have h5 : ((j : ℝ) + 2) * (j + 2 + 2 * ν) * ‖co r ν (j + 2)‖ ≤ (j + 2) * (j + 2 + 2 * ν) * (M * K ^ j) :=
        h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
      calc _ ≤ M * K ^ j := le_of_mul_le_mul_left h5 h4
        _ ≤ K ^ 2 * K ^ j := by gcongr
        _ = _ := by ring

theorem co_odd {r : ℕ → ℂ} {ν : ℝ} (hr : ∀ i, Odd i → r i = 0) : ∀ j, Odd j → co r ν j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases j with _ | _ | j
    · simp at hj
    · simp [co]
    · have hj' : Odd j := by rw [Nat.odd_iff] at hj ⊢; omega
      rw [co, Finset.sum_eq_zero, zero_div]
      intro i _
      rcases Nat.even_or_odd (i : ℕ) with h | h
      · rw [ih (j - i) (by omega) (by rw [Nat.odd_iff] at hj' ⊢; rw [Nat.even_iff] at h; omega), mul_zero]
      · rw [hr i h, zero_mul]

/-- The regular solution without its power. -/
theorem exists_regular {r : ℂ → ℂ} {R ν : ℝ} (hR : 0 < R) (hν : 0 ≤ ν) (hr : DifferentiableOn ℂ r (ball 0 R)) (he : ∀ w, r (-w) = r w) :
    ∃ δ > 0, δ ≤ R ∧ ∃ h h' h'' : ℂ → ℂ, h 0 = 1 ∧ (∀ w, h (-w) = h w) ∧ (∀ w ∈ ball (0 : ℂ) δ, HasDerivAt h (h' w) w) ∧
      (∀ w ∈ ball (0 : ℂ) δ, HasDerivAt h' (h'' w) w) ∧
      ∀ w ∈ ball (0 : ℂ) δ, w ^ 2 * h'' w + (1 + 2 * ν) * w * h' w = w ^ 2 * (r w * h w) := by
  let t : ℕ → ℂ := fun n => ((n.factorial : ℂ))⁻¹ * iteratedDeriv n r 0
  have ht : ∀ w ∈ ball (0 : ℂ) R, HasSum (fun n => t n * w ^ n) (r w) := fun w hw => by
    have := Complex.hasSum_taylorSeries_on_ball hr hw
    simp only [sub_zero, smul_eq_mul] at this
    exact this.congr_fun fun n => by simp only [t]; ring
  have hodd : ∀ i, Odd i → t i = 0 := fun i hi => by
    have h1 := iteratedDeriv_comp_neg i r 0
    simp only [he, neg_zero, hi.neg_one_pow, neg_smul, one_smul] at h1
    simp only [t, self_eq_neg.1 h1, mul_zero]
  obtain ⟨M, hM⟩ : ∃ M, ∀ n, ‖t n * ((R / 2 : ℝ) : ℂ) ^ n‖ ≤ M := by
    have h1 := (ht ((R / 2 : ℝ) : ℂ) (by simp [abs_of_pos hR]; linarith)).summable.tendsto_atTop_zero.norm
    obtain ⟨M, hM⟩ := h1.bddAbove_range
    exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set K : ℝ := 2 / R + M + 1 with hKdef
  have hRK : 2 / R ≤ K := by linarith
  have hR2 : 0 < 2 / R := by positivity
  have hK : 0 < K := by linarith
  have hMK : M ≤ K ^ 2 := by nlinarith
  have hb : ∀ i, ‖t i‖ ≤ M * K ^ i := fun i => by
    have h1 := hM i
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by positivity)] at h1
    have h2 : ‖t i‖ ≤ M * (2 / R) ^ i := by
      calc ‖t i‖ = ‖t i‖ * (R / 2) ^ i * (2 / R) ^ i := by
            rw [mul_assoc, ← mul_pow, show R / 2 * (2 / R) = 1 by field_simp, one_pow, mul_one]
        _ ≤ _ := by gcongr
    exact h2.trans (by gcongr)
  have ha := co_bound hν hK hb hMK
  have ha' := shifted_bound ha
  have ha'' := shifted_bound ha'
  have hK2 : 1 / (2 * (2 * K)) ≤ 1 / (2 * K) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hK1 : 1 / (2 * K) ≤ 1 / K := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hKR : 1 / K ≤ R := by
    rw [div_le_iff₀ hK]
    have : R * (2 / R) = 2 := by field_simp
    nlinarith
  refine ⟨1 / (2 * (2 * K)), by positivity, (hK2.trans hK1).trans hKR, fun w => ∑' j, co t ν j * w ^ j,
    fun w => ∑' j : ℕ, ((j : ℂ) + 1) * co t ν (j + 1) * w ^ j,
    fun w => ∑' j : ℕ, ((j : ℂ) + 1) * (((j + 1 : ℕ) : ℂ) + 1) * co t ν (j + 1 + 1) * w ^ j, ?_, fun w => ?_,
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · simp only
    rw [tsum_eq_single 0 fun j hj => by simp [hj]]
    simp [co]
  · refine tsum_congr fun j => ?_
    rcases Nat.even_or_odd j with h | h
    · rw [h.neg_pow]
    · rw [co_odd hodd j h, zero_mul, zero_mul]
  · rw [mem_ball_zero_iff] at hw
    exact hasDerivAt_series hK ha (hw.trans_le (hK2.trans hK1))
  · rw [mem_ball_zero_iff] at hw
    have h1 := hasDerivAt_series (by positivity) ha' (hw.trans_le hK2)
    beta_reduce
    rwa [tsum_congr fun j : ℕ => show ((j : ℂ) + 1) * (((j + 1 : ℕ) : ℂ) + 1) * co t ν (j + 1 + 1) * w ^ j =
      ((j : ℂ) + 1) * ((((j + 1 : ℕ) : ℂ) + 1) * co t ν (j + 1 + 1)) * w ^ j by ring]
  · beta_reduce
    rw [mem_ball_zero_iff] at hw
    have s0 := (summable_series hK ha (hw.trans_le (hK2.trans hK1)))
    have s1 := (summable_series (by positivity) ha' (hw.trans_le hK2)).of_norm
    have s2 := (summable_series (by positivity) ha'' hw).of_norm
    have sr := summable_series hK hb (hw.trans_le (hK2.trans hK1))
    have hr1 := (ht w (by rw [mem_ball_zero_iff]; exact hw.trans_le ((hK2.trans hK1).trans hKR))).tsum_eq
    rw [← hr1, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm sr s0]
    have e1 : ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), t i * w ^ i * (co t ν (j - i) * w ^ (j - i)) =
        ((j : ℂ) + 2) * (j + 2 + 2 * ν) * co t ν (j + 2) * w ^ j := fun j => by
      rw [co_rec t hν, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [← Nat.add_sub_cancel' hi, pow_add, Nat.add_sub_cancel_left]; ring
    rw [tsum_congr e1]
    have s1' := s1
    rw [Summable.tsum_eq_zero_add s1]
    have e2 : co t ν 1 = 0 := by simp [co]
    simp only [Nat.cast_zero, zero_add, e2, mul_zero, zero_mul]
    have s2' : Summable fun j : ℕ => ((j : ℂ) + 1) * (((j + 1 : ℕ) : ℂ) + 1) * co t ν (j + 1 + 1) * w ^ j :=
      s2.congr fun j => by push_cast; ring
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (s2'.mul_left _) (((summable_nat_add_iff 1).2 s1').mul_left _)]
    refine tsum_congr fun j => ?_
    push_cast
    ring

end PhaseRule.LinearTest
