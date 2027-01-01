/-
**The frame bound**: a vector of bounded energy with little mass at the two ends is seen by the sine waves with bounded frequencies.
-/
import PairingMeasurements.FrameCore
import PairingMeasurements.FrameEnergy

namespace PairingMeasurements.Frame

open Finset Radial SectorRow Box Wave

lemma csq (I : Finset ℕ) (a : ℕ → ℝ) (v : ℕ → ℂ) : (∑ i ∈ I, |a i| * ‖v i‖) ^ 2 ≤ (∑ i ∈ I, a i ^ 2) * ∑ i ∈ I, ‖v i‖ ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun i => |a i|) fun i => ‖v i‖
  simpa only [sq_abs] using h

/-- One wave. -/
lemma one_wave {D : Dat} {y Y C₂ Cw Cm μ₀ H ε A : ℝ} {I : Finset ℕ} (hI : I ⊆ range D.n) (hC₂ : 0 ≤ C₂) (hCw : 0 ≤ Cw) (hCm : 0 ≤ Cm) (hμ : 0 ≤ μ₀)
    (h1 : ∀ i < D.n, |us D y (pha D y) i - Real.exp (lr D y D.n) * (w0 D i * Real.sin (2 * y * Real.log (1 + (i : ℝ))))| ≤ C₂ * (|w0 D i| / (1 + i)) ∧ |lr D y D.n| ≤ 4 * Y ^ 2)
    (h2 : ∀ i < D.n, md D y i ^ 2 ≤ Cm / (1 + i)) (h3 : ∀ i ∈ I, w0 D i ^ 2 ≤ Cw * (1 / (1 + (i : ℝ)))) (h4 : ∀ i ∈ I, 1 / (1 + (i : ℝ)) ≤ μ₀) (h5 : ∑ i ∈ range D.n \ I, 1 / (1 + (i : ℝ)) ≤ H)
    {v : ℕ → ℂ} (h6 : ∑ i ∈ range D.n \ I, ‖v i‖ ^ 2 ≤ ε * A) (h7 : ∑ i ∈ I, ‖v i‖ ^ 2 ≤ A) (hn : 0 < D.n) :
    ‖∑ i ∈ I, (Real.sin (2 * y * Real.log (1 + (i : ℝ))) : ℂ) * (w0 D i * v i)‖ ^ 2 ≤
      3 * Real.exp (8 * Y ^ 2) * (‖∑ i ∈ range D.n, (us D y (pha D y) i : ℂ) * v i‖ ^ 2 + (Cm * H * ε + 2 * C₂ ^ 2 * Cw * μ₀) * A) := by
  set lam := Real.exp (lr D y D.n) with hlam
  have hl : 0 < lam := Real.exp_pos _
  have hH : 0 ≤ H := (sum_nonneg fun _ _ => by positivity).trans h5
  let T := ∑ i ∈ range D.n, (us D y (pha D y) i : ℂ) * v i
  let b := ∑ i ∈ range D.n \ I, (us D y (pha D y) i : ℂ) * v i
  let e := ∑ i ∈ I, ((us D y (pha D y) i - lam * (w0 D i * Real.sin (2 * y * Real.log (1 + (i : ℝ)))) : ℝ) : ℂ) * v i
  set Z := ∑ i ∈ I, (Real.sin (2 * y * Real.log (1 + (i : ℝ))) : ℂ) * (w0 D i * v i) with hZ
  have hT : (lam : ℂ) * Z = T - b - e := by
    have a1 : T = b + ∑ i ∈ I, (us D y (pha D y) i : ℂ) * v i := (sum_sdiff hI).symm
    rw [a1, add_sub_cancel_left, hZ, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by push_cast; ring
  have hb : ‖b‖ ^ 2 ≤ Cm * H * ε * A := by
    have a1 : ‖b‖ ≤ ∑ i ∈ range D.n \ I, |us D y (pha D y) i| * ‖v i‖ := (norm_sum_le _ _).trans (sum_le_sum fun i _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 2).trans ((csq _ _ _).trans ?_)
    have a2 : ∑ i ∈ range D.n \ I, us D y (pha D y) i ^ 2 ≤ Cm * H := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 hCm)
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have a3 := h2 i (mem_range.1 (mem_sdiff.1 hi).1)
      unfold us
      rw [mul_pow, mul_one_div]
      exact (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _)).trans a3
    calc _ ≤ Cm * H * (ε * A) := mul_le_mul a2 h6 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have he : ‖e‖ ^ 2 ≤ 2 * C₂ ^ 2 * Cw * μ₀ * A := by
    have a1 : ‖e‖ ≤ ∑ i ∈ I, |C₂ * (|w0 D i| / (1 + i))| * ‖v i‖ := (norm_sum_le _ _).trans (sum_le_sum fun i hi => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ C₂ * (|w0 D i| / (1 + i)) by positivity)]
      exact mul_le_mul_of_nonneg_right (h1 i (mem_range.1 (hI hi))).1 (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 2).trans ((csq _ _ _).trans ?_)
    have a2 : ∑ i ∈ I, (C₂ * (|w0 D i| / (1 + (i : ℝ)))) ^ 2 ≤ 2 * C₂ ^ 2 * Cw * μ₀ := by
      have a3 : ∀ i ∈ I, (C₂ * (|w0 D i| / (1 + (i : ℝ)))) ^ 2 ≤ C₂ ^ 2 * Cw * μ₀ * (1 / ((i : ℝ) + 1) ^ 2) := fun i hi => by
        rw [mul_pow, div_pow, sq_abs]
        have b1 := h3 i hi
        have b2 := h4 i hi
        have b3 : w0 D i ^ 2 ≤ Cw * μ₀ := b1.trans (mul_le_mul_of_nonneg_left b2 hCw)
        rw [add_comm 1 (i : ℝ)]
        calc _ ≤ C₂ ^ 2 * (Cw * μ₀ / ((i : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b3 (by positivity)) (sq_nonneg _)
          _ = _ := by ring
      refine (sum_le_sum a3).trans ?_
      rw [← mul_sum]
      have a4 : ∑ i ∈ I, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 := (sum_le_sum_of_subset_of_nonneg hI fun _ _ _ => by positivity).trans (sum_sq D.n)
      calc _ ≤ C₂ ^ 2 * Cw * μ₀ * 2 := mul_le_mul_of_nonneg_left a4 (by positivity)
        _ = _ := by ring
    exact mul_le_mul a2 h7 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hln : lam ^ 2 * ‖Z‖ ^ 2 ≤ 3 * (‖T‖ ^ 2 + (Cm * H * ε + 2 * C₂ ^ 2 * Cw * μ₀) * A) := by
    have a1 : lam * ‖Z‖ ≤ ‖T‖ + ‖b‖ + ‖e‖ := by
      have : lam * ‖Z‖ = ‖(lam : ℂ) * Z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
      rw [this, hT]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have a2 := (pow_le_pow_left₀ (by positivity) a1 2).trans (sq3 _ _ _)
    rw [mul_pow] at a2; linarith
  have hlow : 1 ≤ Real.exp (8 * Y ^ 2) * lam ^ 2 := by
    have a1 := neg_abs_le (lr D y D.n)
    have a2 := (h1 0 hn).2
    rw [hlam, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.one_le_exp ?_
    push_cast; linarith
  calc ‖Z‖ ^ 2 ≤ Real.exp (8 * Y ^ 2) * lam ^ 2 * ‖Z‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hlow
    _ = Real.exp (8 * Y ^ 2) * (lam ^ 2 * ‖Z‖ ^ 2) := by ring
    _ ≤ Real.exp (8 * Y ^ 2) * (3 * (‖T‖ ^ 2 + (Cm * H * ε + 2 * C₂ ^ 2 * Cw * μ₀) * A)) := mul_le_mul_of_nonneg_left hln (Real.exp_pos _).le
    _ = _ := by ring

end PairingMeasurements.Frame
