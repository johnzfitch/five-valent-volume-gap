/-
The overlaps of the standing waves.
-/
import PairingMeasurements.SpecFlat

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

/-- The overlap of two waves. -/
noncomputable def gr (D : Dat) (L : ℝ) (s s' : ℕ) : ℝ := ∑ i ∈ range D.n, us D (ys L s) (pha D (ys L s)) i * us D (ys L s') (pha D (ys L s')) i

lemma inner_wavs (s s' : ℕ) : inner ℂ (wav D L s) (wav D L s') = (gr D L s s' : ℂ) := by
  rw [inner_wav]
  unfold Tr gr
  push_cast
  exact sum_congr rfl fun i hi => by congr 1; unfold ex; rw [dite_eq_left (mem_range.1 hi)]; rfl

lemma prod_near {a b a₀ b₀ w t E C : ℝ} (hw : 0 ≤ w) (ht0 : 0 ≤ t) (ht : t ≤ 1) (hC : 0 ≤ C) (ha : |a - a₀| ≤ C * (w * t)) (hb : |b - b₀| ≤ C * (w * t)) (ha₀ : |a₀| ≤ E * w) (hb₀ : |b₀| ≤ E * w) :
    |a * b - a₀ * b₀| ≤ (C * (2 * E + C)) * (w ^ 2 * t) := by
  have e : a * b - a₀ * b₀ = (a - a₀) * (b - b₀) + (a - a₀) * b₀ + a₀ * (b - b₀) := by ring
  have h1 := mul_le_mul ha hb (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul ha hb₀ (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul ha₀ hb (abs_nonneg _) ((abs_nonneg _).trans ha₀)
  rw [← abs_mul] at h1 h2 h3
  have h4 : C * (w * t) * (C * (w * t)) ≤ C * C * (w ^ 2 * t) := by
    have : C * C * (w ^ 2 * t) * t ≤ C * C * (w ^ 2 * t) := mul_le_of_le_one_right (by positivity) ht
    linarith [show C * (w * t) * (C * (w * t)) = C * C * (w ^ 2 * t) * t by ring]
  rw [e]
  have := (abs_add_le ((a - a₀) * (b - b₀) + (a - a₀) * b₀) (a₀ * (b - b₀))).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [show C * (w * t) * (E * w) = C * E * (w ^ 2 * t) by ring, show E * w * (C * (w * t)) = C * E * (w ^ 2 * t) by ring]

set_option maxHeartbeats 800000 in
/-- **The overlaps.** -/
theorem overlap (al be Δ C₀ Ct Y : ℝ) (hbe : |be| ≤ al) (hY : 0 ≤ Y) (hC₀ : 0 ≤ C₀) : ∃ (c C : ℝ) (n₀ : ℕ), 0 < c ∧ 0 ≤ C ∧ ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n → 1 ≤ L → ∀ s s' : ℕ, 1 ≤ s → 1 ≤ s' → |ys L s| ≤ Y → |ys L s'| ≤ Y →
    (s ≠ s' → |gr D L s s'| ≤ C) ∧ c * L - C ≤ gr D L s s ∧ gr D L s s ≤ C * (L + 1) := by
  obtain ⟨c, Cw, K, n₀, hc, hCw, hK, h1⟩ := flat al be Δ hbe
  obtain ⟨c', C', -, hC', h2⟩ := w0_bounds al be Δ hbe
  obtain ⟨C₂, hC₂, h3⟩ := us_sine al be Y
  obtain ⟨G, dG⟩ : ∃ G, G = Real.exp (4 * Y ^ 2) := ⟨_, rfl⟩
  have hG : 1 ≤ G := by rw [dG]; exact Real.one_le_exp (by positivity)
  obtain ⟨X, dX⟩ : ∃ X, X = (C₂ * (2 * G + C₂)) * C' * 2 + G ^ 2 * K + G ^ 2 * Cw * (2 * (4 * Y + 1) + 2 * (C₀ + 1) + 1) := ⟨_, rfl⟩
  have hX : 0 ≤ X := by rw [dX]; positivity
  refine ⟨G⁻¹ ^ 2 * c / 2, X + G ^ 2 * Cw, n₀, by positivity, by positivity, fun D D' P P' L hs hn hL => ?_⟩
  have hn1 : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hw := hs.two.sys.weight
  obtain ⟨W, hW1, hW2, hflat⟩ := h1 D hs.par hw hn
  have hLn : |L - Real.log (1 + (D.n : ℝ))| ≤ C₀ + 1 := by
    have a1 := hs.hL.trans (div_le_self hC₀ hn1)
    have a2 := log_ratio (show (0 : ℝ) < D.n by linarith) (show (0 : ℝ) < 1 + D.n by linarith)
    rw [min_eq_left (by linarith), show (D.n : ℝ) - (1 + D.n) = -1 by ring, abs_neg, abs_one] at a2
    have a3 : 1 / (D.n : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hn1
    have := abs_add_le (L - Real.log D.n) (Real.log D.n - Real.log (1 + (D.n : ℝ)))
    rw [sub_add_sub_cancel] at this; linarith
  let F : ℕ → ℝ := fun s => Real.exp (lr D (ys L s) D.n)
  have hF : ∀ s, |ys L s| ≤ Y → G⁻¹ ≤ F s ∧ F s ≤ G := fun s hy => by
    have := abs_le.1 (h3 D hs.par.al hs.par.be _ hy 0 D.hn).2
    rw [dG, ← Real.exp_neg]
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 this.2⟩
  have main : ∀ s s' : ℕ, 1 ≤ s → 1 ≤ s' → |ys L s| ≤ Y → |ys L s'| ≤ Y → |gr D L s s' - F s * F s' * W * (if s = s' then L / 2 else 0)| ≤ X := fun s s' p1 p1' p2 p2' => by
    obtain ⟨f1, f2⟩ := hF s p2
    obtain ⟨f1', f2'⟩ := hF s' p2'
    have f0 : 0 < F s := Real.exp_pos _
    have f0' : 0 < F s' := Real.exp_pos _
    have ff : F s * F s' ≤ G ^ 2 := by rw [sq]; exact mul_le_mul f2 f2' f0'.le (by linarith)
    let S : ℕ → ℕ → ℝ := fun s i => Real.sin (2 * ys L s * Real.log (1 + (i : ℝ)))
    have hS : ∀ s i, |S s i| ≤ 1 := fun s i => Real.abs_sin_le_one _
    have r1 : |gr D L s s' - ∑ i ∈ range D.n, F s * (w0 D i * S s i) * (F s' * (w0 D i * S s' i))| ≤ (C₂ * (2 * G + C₂)) * C' * 2 := by
      unfold gr
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i ∈ range D.n, |us D (ys L s) (pha D (ys L s)) i * us D (ys L s') (pha D (ys L s')) i - F s * (w0 D i * S s i) * (F s' * (w0 D i * S s' i))| ≤ (C₂ * (2 * G + C₂)) * C' * (1 / ((i : ℝ) + 1) ^ 2) := fun i hi => by
        have hi' := mem_range.1 hi
        have hi0 : (0 : ℝ) < 1 + i := by positivity
        have w1 := w0_pos D hw hi'
        have q1 := (h3 D hs.par.al hs.par.be _ p2 i hi').1
        have q2 := (h3 D hs.par.al hs.par.be _ p2' i hi').1
        rw [abs_of_pos w1, div_eq_mul_one_div] at q1 q2
        have bd : ∀ s, 0 < F s → F s ≤ G → |F s * (w0 D i * S s i)| ≤ G * w0 D i := fun s g0 g1 => by
          rw [abs_mul, abs_mul, abs_of_pos g0, abs_of_pos w1]
          exact mul_le_mul g1 (mul_le_of_le_one_right w1.le (hS s i)) (by positivity) (by linarith)
        refine (prod_near w1.le (by positivity) ((div_le_one hi0).2 (by linarith)) hC₂ q1 q2 (bd s f0 f2) (bd s' f0' f2')).trans ?_
        rw [mul_assoc _ C']
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_right (h2 D hs.par i hi').1 (show (0 : ℝ) ≤ 1 / (1 + i) by positivity)
        refine this.trans (le_of_eq ?_)
        field_simp; ring
      refine (sum_le_sum this).trans ?_
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (Box.sum_sq D.n) (by positivity)
    have r2 : |∑ i ∈ range D.n, F s * (w0 D i * S s i) * (F s' * (w0 D i * S s' i)) - F s * F s' * W * ∑ i ∈ range D.n, S s i * S s' i / (1 + i)| ≤ G ^ 2 * K := by
      rw [mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i ∈ range D.n, |F s * (w0 D i * S s i) * (F s' * (w0 D i * S s' i)) - F s * F s' * W * (S s i * S s' i / (1 + i))| ≤ G ^ 2 * |w0 D i ^ 2 - W / (1 + i)| := fun i _ => by
        have e : F s * (w0 D i * S s i) * (F s' * (w0 D i * S s' i)) - F s * F s' * W * (S s i * S s' i / (1 + i)) = (F s * F s') * (w0 D i ^ 2 - W / (1 + i)) * (S s i * S s' i) := by ring
        rw [e, abs_mul, abs_mul, abs_of_pos (mul_pos f0 f0'), abs_mul (S s i)]
        refine (mul_le_of_le_one_right (by positivity) ((mul_le_mul (hS s i) (hS s' i) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))).trans ?_
        exact mul_le_mul_of_nonneg_right ff (abs_nonneg _)
      refine (sum_le_sum this).trans ?_
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hflat (by positivity)
    have r3 := sine_sum (n := D.n) p1 p1' (by linarith) hLn p2 p2'
    have hW0 : 0 ≤ W := hc.le.trans hW1
    have r4 : |F s * F s' * W * ∑ i ∈ range D.n, S s i * S s' i / (1 + i) - F s * F s' * W * (if s = s' then L / 2 else 0)| ≤ G ^ 2 * Cw * (2 * (4 * Y + 1) + 2 * (C₀ + 1) + 1) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul ff hW2 hW0 (by positivity)) r3 (abs_nonneg _) (by positivity)
    have t1 := abs_sub_le (gr D L s s') (∑ i ∈ range D.n, F s * (w0 D i * S s i) * (F s' * (w0 D i * S s' i))) (F s * F s' * W * ∑ i ∈ range D.n, S s i * S s' i / (1 + i))
    have t2 := abs_sub_le (gr D L s s') (F s * F s' * W * ∑ i ∈ range D.n, S s i * S s' i / (1 + i)) (F s * F s' * W * (if s = s' then L / 2 else 0))
    rw [dX]; linarith
  intro s s' p1 p1' p2 p2'
  have hGC : 0 ≤ G ^ 2 * Cw := by positivity
  refine ⟨fun hne => ?_, ?_⟩
  · have := main s s' p1 p1' p2 p2'
    rw [ite_eq_right hne, mul_zero, sub_zero] at this; linarith
  · have := abs_le.1 (main s s p1 p1 p2 p2)
    rw [ite_eq_left rfl] at this
    obtain ⟨f1, f2⟩ := hF s p2
    have hGi : 0 < G⁻¹ := by positivity
    have w1 : G⁻¹ ^ 2 * c ≤ F s * F s * W := by rw [sq]; exact mul_le_mul (mul_le_mul f1 f1 hGi.le (hGi.le.trans f1)) hW1 hc.le (mul_self_nonneg _)
    have w2 : F s * F s * W ≤ G ^ 2 * Cw := by rw [sq]; exact mul_le_mul (mul_le_mul f2 f2 (hGi.le.trans f1) (by linarith)) hW2 (hc.le.trans hW1) (by positivity)
    have w3 := mul_le_mul_of_nonneg_right w1 (show 0 ≤ L / 2 by linarith)
    have w4 := mul_le_mul_of_nonneg_right w2 (show 0 ≤ L / 2 by linarith)
    constructor
    · linarith [this.1]
    · nlinarith [this.2, mul_nonneg hX (show 0 ≤ L by linarith)]

end PairingMeasurements.Spec
