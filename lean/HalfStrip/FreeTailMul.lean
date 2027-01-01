/-
The multiplier statements of `FreeTail.lean`: `lipschitz_multiplier`, `flat_lipschitz` and `mean_bound`.
-/
import HalfStrip.FreeTailMulLip
import HalfStrip.FreeTailMulInt
import HalfStrip.FreeTailMulSum

namespace HalfStrip.FreeTail.Mul

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal

/-- Bounded Lipschitz symbols act on `L²(⟨U⟩ dU)`. -/
theorem lipschitz_multiplier : ∃ C : ℝ, ∀ (a : ℝ → ℂ) (M : NNReal), (∀ ξ, ‖a ξ‖ ≤ M) → LipschitzWith M a → ∀ g u : ℝ → ℝ, IsMul a g u →
    ∫⁻ U, ENNReal.ofReal (bra U * u U ^ 2) ≤ ENNReal.ofReal (C * M ^ 2) * ∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2) := by
  refine ⟨3 + 20 * cinv, fun a M hM hL g u h => ?_⟩
  refine (mul_bound (R := 10 * (M * M)) hL.continuous.measurable hM (by positivity) h fun B hB => ?_).trans (le_of_eq ?_)
  · have hv : ∀ η, var a η ≤ ENNReal.ofReal (10 * (M * M)) := fun η => by
      rcases eq_or_ne M 0 with rfl | h0
      · have : ∀ ξ, a ξ = 0 := fun ξ => by simpa using hM ξ
        simp [var, this]
      · have : (0 : ℝ) < M := by exact_mod_cast pos_iff_ne_zero.2 h0
        refine var_le this this hM (fun ξ η => ?_) η
        simpa [dist_eq_norm] using hL.dist_le_mul ξ η
    refine le_trans ?_ (mul_le_mul_right (mass_le hB) _)
    have := L2.meas (𝓕 B : L2)
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun η => ?_
    rw [mul_comm]
    exact mul_le_mul_left (hv η) _
  · congr 2; ring

/-- The symbols of the flattening operator and of its outer part are Lipschitz, uniformly in `w`. -/
theorem flat_lipschitz (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ M : NNReal, ∀ w ∈ Icc 0 c,
    (∀ ξ, ‖flat δ w ξ‖ ≤ M) ∧ LipschitzWith M (flat δ w) ∧ LipschitzWith M (outer w (flat δ w)) := by
  refine ⟨Real.toNNReal (max 1 (24 * Real.pi * (δ + c) / δ ^ 2)), fun w hw => ?_⟩
  have h0 : 0 ≤ max 1 (24 * Real.pi * (δ + c) / δ ^ 2) := le_max_of_le_left zero_le_one
  have h1 : 24 * Real.pi * (δ + w) / δ ^ 2 ≤ max 1 (24 * Real.pi * (δ + c) / δ ^ 2) :=
    le_max_of_le_right (by have := hw.2; gcongr)
  refine ⟨fun ξ => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · rw [Real.coe_toNNReal _ h0]; exact (flat_norm hδ w ξ).trans (le_max_left _ _)
  · rw [Real.coe_toNNReal _ h0, dist_eq_norm, Real.dist_eq]
    exact (flat_lip hw.1 hδ x y).trans (by gcongr)
  · rw [Real.coe_toNNReal _ h0, dist_eq_norm, Real.dist_eq]
    exact (outer_lip hw.1 hδ x y).trans (by gcongr)

theorem pow_bound (N : ℕ) : (4 * (N : ℝ) + 1) ^ 2 ≤ 50 * 2 ^ N := by
  have key : ∀ N : ℕ, 16 * ((N : ℝ) + 1) ^ 2 + 40 * ((N : ℝ) + 1) + 41 ≤ 50 * 2 ^ (N + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rw [pow_succ (2 : ℝ) (N + 1)]; push_cast; nlinarith
  rcases N with _ | N
  · norm_num
  · have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have := key N
    push_cast; nlinarith

/-- The variation of the mean near a critical frequency is at most a constant times the weight. -/
theorem var_near {L b c b' y : ℝ} (hL : 1 ≤ L) (hb : 0 ≤ b) (hc : 4 * Real.pi * b ≤ c) (hr : |(|y| - b)| = |y - b'|) (h1 : |y - b'| < 1) :
    var (meanSym L (4 * Real.pi * b)) y ≤ ENNReal.ofReal (140800000 + 24000 * Real.pi * (1 + c)) * wt b' y := by
  have hpi := Real.pi_pos
  have hL0 : 0 < L := by linarith
  have hw : 0 ≤ 4 * Real.pi * b := by positivity
  have hc0 : 0 ≤ c := hw.trans hc
  have hN := Nat.le_ceil L
  have hN2 := Nat.ceil_lt_add_one hL0.le
  set N := ⌈L⌉₊
  rcases le_or_gt |y - b'| ((1 / 2) ^ (4 * N)) with h | h
  · refine le_trans ?_ (mul_le_mul_right (wt_ge h) _)
    refine (var_le (A := 2) (Q := 24 * Real.pi * (1 + c) * Real.exp (2 * L)) (by norm_num) (by positivity) (mean_norm hL0 _) (fun ξ η => ?_) y).trans ?_
    · refine (mean_lip hL0 hw ξ η).trans ?_
      gcongr
    · rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have e1 : Real.exp (2 * L) ≤ 8 ^ N := by
        calc _ ≤ Real.exp (N * 2) := Real.exp_le_exp.2 (by linarith)
          _ = Real.exp 2 ^ N := Real.exp_nat_mul 2 N
          _ ≤ _ := by
            refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ N
            have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            rw [this]
            nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have e2 : (8 : ℝ) ^ N ≤ 50 * (2 ^ (4 * N) / (((4 * N : ℕ) : ℝ) + 1) ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have : (2 : ℝ) ^ (4 * N) = 8 ^ N * 2 ^ N := by rw [pow_mul, ← mul_pow]; norm_num
        rw [this]; push_cast
        have := mul_le_mul_of_nonneg_left (pow_bound N) (by positivity : (0 : ℝ) ≤ 8 ^ N)
        linarith
      set W := (2 : ℝ) ^ (4 * N) / (((4 * N : ℕ) : ℝ) + 1) ^ 2
      have hW : 0 ≤ W := by positivity
      calc _ ≤ 10 * (2 * (24 * Real.pi * (1 + c) * (50 * W))) := by gcongr; exact e1.trans e2
        _ ≤ _ := by nlinarith
  · have h0 : 0 < |y - b'| := lt_trans (by positivity) h
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one h0 h1.le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hn : n < 4 * N := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).1 (h.trans_le hn2)
    have hn' : (n : ℝ) + 1 ≤ 8 * L := by
      have : ((n + 1 : ℕ) : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by exact_mod_cast hn
      push_cast at this; linarith
    refine le_trans ?_ (mul_le_mul_right (wt_ge hn2) _)
    refine (var_mean hL0 hb (by rw [hr]; exact h0)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), hr]
    apply ENNReal.ofReal_le_ofReal
    have hW : (0 : ℝ) ≤ 2 ^ n / ((n : ℝ) + 1) ^ 2 := by positivity
    have f1 : 1 ≤ |y - b'| * (2 * 2 ^ n) := by
      have := mul_le_mul_of_nonneg_right hn1.le (by positivity : (0 : ℝ) ≤ 2 * 2 ^ n)
      refine le_trans (le_of_eq ?_) this
      rw [pow_succ, one_div, inv_pow]; field_simp
    have f2 : ((n : ℝ) + 1) ^ 2 ≤ 64 * L ^ 2 := by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    calc 1100000 / (L ^ 2 * |y - b'|) ≤ 140800000 * (2 ^ n / ((n : ℝ) + 1) ^ 2) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          calc 1100000 * ((n : ℝ) + 1) ^ 2 ≤ 1100000 * (64 * L ^ 2) * 1 := by linarith
            _ ≤ 1100000 * (64 * L ^ 2) * (|y - b'| * (2 * 2 ^ n)) := by gcongr
            _ = _ := by ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ 24000 * Real.pi * (1 + c) by positivity]

theorem var_all {L b c : ℝ} (hL : 1 ≤ L) (hb : 0 ≤ b) (hc : 4 * Real.pi * b ≤ c) (y : ℝ) :
    var (meanSym L (4 * Real.pi * b)) y ≤ ENNReal.ofReal (140800000 + 24000 * Real.pi * (1 + c)) * (1 + (wt b y + wt (-b) y)) := by
  have hpi := Real.pi_pos
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  rcases le_or_gt 1 |(|y| - b)| with h | h
  · refine (var_mean (by linarith) hb (by linarith)).trans ?_
    refine le_trans ?_ (mul_le_mul_right le_self_add _)
    rw [mul_one]
    apply ENNReal.ofReal_le_ofReal
    have : 1 ≤ L ^ 2 * |(|y| - b)| := by nlinarith
    have := div_le_self (by norm_num : (0 : ℝ) ≤ 1100000) this
    linarith [show 0 ≤ 24000 * Real.pi * (1 + c) by positivity]
  · rcases le_total 0 y with h0 | h0
    · have e : |(|y| - b)| = |y - b| := by rw [abs_of_nonneg h0]
      refine (var_near hL hb hc e (e ▸ h)).trans (mul_le_mul_right ?_ _)
      exact le_self_add.trans le_add_self
    · have e : |(|y| - b)| = |y - -b| := by rw [abs_of_nonpos h0, ← abs_neg]; congr 1; ring
      refine (var_near hL hb hc e (e ▸ h)).trans (mul_le_mul_right ?_ _)
      exact le_add_self.trans le_add_self

/-- The logarithmic means are bounded on `L²(⟨U⟩ dU)`, uniformly in `L` and `w`, for functions that vanish for `U < 1`. -/
theorem mean_bound (c : ℝ) : ∃ C : ℝ, ∀ w ∈ Icc 0 c, ∀ L : ℝ, 1 ≤ L → ∀ g u : ℝ → ℝ, (∀ᵐ U, U < 1 → g U = 0) → IsMul (meanSym L w) g u →
    ∫⁻ U, ENNReal.ofReal (bra U * u U ^ 2) ≤ ENNReal.ofReal C * ∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2) := by
  set K := 140800000 + 24000 * Real.pi * (1 + c) with hK
  refine ⟨3 * 2 ^ 2 + 2 * cinv * (K * 105), fun w hw L hL g u hg h => ?_⟩
  have hpi := Real.pi_pos
  have hc0 : 0 ≤ c := hw.1.trans hw.2
  have hK0 : 0 ≤ K := by positivity
  have hL0 : 0 < L := by linarith
  have hb : 0 ≤ w / (4 * Real.pi) := div_nonneg hw.1 (by positivity)
  have hwb : 4 * Real.pi * (w / (4 * Real.pi)) = w := by field_simp
  have hcont : Continuous (meanSym L w) := by
    have hq : 0 ≤ 24 * Real.pi * (1 + w) * Real.exp (2 * L) := by have := hw.1; positivity
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (24 * Real.pi * (1 + w) * Real.exp (2 * L))) fun x y => ?_).continuous
    rw [Real.coe_toNNReal _ hq, dist_eq_norm, Real.dist_eq]
    exact mean_lip hL0 hw.1 x y
  refine mul_bound hcont.measurable (mean_norm hL0 w) (by positivity) h fun B hB => ?_
  have hB1 : ∀ᵐ U, U < 1 → B U = 0 := by
    filter_upwards [hB, hg] with U e e' hU
    rw [e, e' hU]; simp
  have hG : ∫⁻ U, ‖U‖ₑ * ‖B U‖ₑ ^ 2 ≤ ∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hB] with U e
    rw [e, enorm_sq_real, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [abs_le_bra U, sq_nonneg (g U)]
  have mF := L2.meas (𝓕 B : L2)
  have mw : ∀ b, Measurable (wt b) := fun b => by
    refine Measurable.tsum fun n => ?_
    exact (measurable_one.indicator Metric.isClosed_closedBall.measurableSet).const_mul _
  have mw1 := mw (w / (4 * Real.pi))
  have mw2 := mw (-(w / (4 * Real.pi)))
  set G := ∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2)
  calc _ ≤ ∫⁻ η, ENNReal.ofReal K * (‖(𝓕 B : L2) η‖ₑ ^ 2 +
        (‖(𝓕 B : L2) η‖ₑ ^ 2 * wt (w / (4 * Real.pi)) η + ‖(𝓕 B : L2) η‖ₑ ^ 2 * wt (-(w / (4 * Real.pi))) η)) := by
        refine lintegral_mono fun η => ?_
        have := var_all hL hb (hwb.le.trans hw.2) η
        rw [hwb] at this
        refine (mul_le_mul_right this _).trans (le_of_eq ?_)
        ring
    _ ≤ ENNReal.ofReal K * (G + (ENNReal.ofReal 52 * G + ENNReal.ofReal 52 * G)) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
        refine mul_le_mul_right (add_le_add (mass_le hB) (add_le_add ?_ ?_)) _
        · exact (hardy B hB1 _).trans (mul_le_mul_right hG _)
        · exact (hardy B hB1 _).trans (mul_le_mul_right hG _)
    _ = _ := by
        have : G + (ENNReal.ofReal 52 * G + ENNReal.ofReal 52 * G) = ENNReal.ofReal 105 * G := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          nth_rw 1 [← one_mul G]
          rw [← ENNReal.ofReal_one, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        rw [this, ENNReal.ofReal_mul hK0, mul_assoc]

end HalfStrip.FreeTail.Mul
