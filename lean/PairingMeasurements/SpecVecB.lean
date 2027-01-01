/-
"What the Three Pairings Measure" (`digammas.tex`), the theorem on the first levels: an eigenvector of the level `s` is the standing wave with the number `s + 1`, up to a small error
(`vec_limit`).
-/
import PairingMeasurements.SpecVec

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

/-- The size of a standing wave with a fixed number. -/
lemma wav_size (al be Δ C₀ Ct : ℝ) (hbe : |be| ≤ al) (hC₀ : 0 ≤ C₀) (s : ℕ) : ∃ (c C : ℝ) (n₀ : ℕ), 0 < c ∧ 0 ≤ C ∧ ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n →
    1 ≤ L ∧ |ys L (s + 1)| ≤ Real.pi * (s + 1) / 2 / L ∧ c * L ≤ ‖wav D L (s + 1)‖ ^ 2 ∧ ‖wav D L (s + 1)‖ ^ 2 ≤ C * L := by
  obtain ⟨c, C, n₁, hc, hC, hov⟩ := overlap al be Δ C₀ Ct (Real.pi * (s + 1) / 2) hbe (by positivity) hC₀
  obtain ⟨n₂, hn₂⟩ := large_L al be Δ C₀ Ct hC₀ (1 + 2 * C / c)
  refine ⟨c / 2, 2 * C, max n₁ n₂, by positivity, by positivity, fun D D' P P' L h hn => ?_⟩
  obtain ⟨hL, -⟩ := hn₂ D D' P P' L h ((le_max_right _ _).trans hn)
  have hz : 0 ≤ 2 * C / c := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hy : |ys L (s + 1)| ≤ Real.pi * (s + 1) / 2 / L := by
    unfold ys
    rw [abs_of_nonneg (by positivity)]
    refine le_of_eq ?_
    push_cast; field_simp
  have hy1 : |ys L (s + 1)| ≤ Real.pi * (s + 1) / 2 := hy.trans (div_le_self (by positivity) hL1)
  obtain ⟨-, k1, k2⟩ := hov D D' P P' L h ((le_max_left _ _).trans hn) hL1 _ _ (Nat.le_add_left 1 s) (Nat.le_add_left 1 s) hy1 hy1
  refine ⟨hL1, hy, ?_, ?_⟩
  · rw [norm_wav]
    have e : 2 * C / c * c = 2 * C := by field_simp
    nlinarith
  · rw [norm_wav]; nlinarith

/-- **The energy of one standing wave.** -/
theorem ray (al be Δ C₀ Ct : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hC₀ : 0 ≤ C₀) (s : ℕ) : ∃ n₀ : ℕ, ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n →
    (inner ℂ (wav D L (s + 1)) (opT D P L (wav D L (s + 1)))).re ≤ (mm ((al - be + 1) / 2) 0 + (xs ((al - be + 1) / 2) s + 1) / L ^ 2) * ‖wav D L (s + 1)‖ ^ 2 := by
  have hq : 0 < (al - be + 1) / 2 := by have := (abs_le.1 hbe).2; linarith
  obtain ⟨c₁, C₁, n₁, hc₁, hC₁, hsz⟩ := wav_size al be Δ C₀ Ct hbe hC₀ s
  obtain ⟨Y, dY⟩ : ∃ Y, Y = Real.pi * (s + 1) / 2 := ⟨_, rfl⟩
  have hY : 0 ≤ Y := by rw [dY]; positivity
  obtain ⟨C, n₂, hC, hres⟩ := wav_resid al be Δ C₀ Ct Y hbe hΔ hY hC₀
  obtain ⟨n₃, hn₃⟩ := small_n al be Δ C₀ Ct hC₀
  obtain ⟨c, C₃, hc, hC₃, hcoer⟩ := coer al be Δ C₀ Ct
  obtain ⟨q, dq⟩ : ∃ q, q = (al - be + 1) / 2 := ⟨_, rfl⟩
  rw [← dq] at hq hres hcoer ⊢
  have hX : 0 ≤ xs q s := by have := (xs_step hq s).2; have := eta_pos hq; linarith
  obtain ⟨L₀, hL₀, hreal⟩ := ray_real (c := c) (C := C) (Y := Y) (X := xs q s) (C₁ := C₁) (C₃ := C₃) (c₁ := c₁) (η := 1) hc hC hY hX hC₁ hC₃ hc₁ one_pos
  obtain ⟨n₄, hn₄⟩ := large_L al be Δ C₀ Ct hC₀ L₀
  refine ⟨max (max n₁ n₂) (max n₃ n₄), fun D D' P P' L h hn => ?_⟩
  obtain ⟨hL1, hy, k1, k2⟩ := hsz D D' P P' L h (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
  obtain ⟨t1, t2⟩ := hn₃ D D' P P' L h (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  obtain ⟨hL, -⟩ := hn₄ D D' P P' L h (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hL0 : 0 < L := by linarith
  rw [← dY] at hy
  have hv := hres D D' P P' L h (((le_max_right _ _).trans (le_max_left _ _)).trans hn) (s + 1) (hy.trans (div_le_self hY hL1)) (wav D L (s + 1))
  have hco := hcoer D D' P P' L h (ex (wav D L (s + 1)))
  rw [← opT_form, nsq_ex] at hco
  rw [nsq_ex] at hv
  have hE := (ends_le h.two.sys (ex (wav D L (s + 1)))).1
  have hlev : lev q L (s + 1) - mm q 0 ≤ xs q s / L ^ 2 := by
    obtain ⟨Cm, -, hm⟩ := mm_small hq
    have := (hm (Real.pi * ((s + 1 : ℕ) : ℝ) / L)).1
    unfold lev xs
    rw [mm_zero hq]
    refine this.trans (le_of_eq ?_)
    push_cast; field_simp
  have hre := (abs_le.1 ((Complex.abs_re_le_norm _).trans hv)).2
  rw [Complex.sub_re, inner_self_eq_norm_sq_to_K] at hre
  have e1 : ((lev q L (s + 1) : ℂ) * (((‖wav D L (s + 1)‖ : ℝ) : ℂ)) ^ 2).re = lev q L (s + 1) * ‖wav D L (s + 1)‖ ^ 2 := by rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre' : (inner ℂ (wav D L (s + 1)) (opT D P L (wav D L (s + 1)))).re - lev q L (s + 1) * ‖wav D L (s + 1)‖ ^ 2 ≤
      C * |ys L (s + 1)| * √(ends D P (ex (wav D L (s + 1)))) + C * √(Real.log D.n) / D.n * √(‖wav D L (s + 1)‖ ^ 2) := by rw [← e1]; exact hre
  generalize (inner ℂ (wav D L (s + 1)) (opT D P L (wav D L (s + 1)))).re = G at *
  generalize ‖wav D L (s + 1)‖ ^ 2 = N at *
  generalize ends D P (ex (wav D L (s + 1))) = E at *
  have hN : 0 ≤ N := le_trans (by positivity) k1
  have fin := hreal L hL N (√E) (G - mm q 0 * N) k1 k2 (Real.sqrt_nonneg _) (by
    have a1 := mul_le_mul_of_nonneg_right hlev hN
    have a2 : C * |ys L (s + 1)| * √E ≤ C * (Y / L) * √E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hC) (Real.sqrt_nonneg _)
    have a3 : C * √(Real.log D.n) / D.n * √N ≤ C / L ^ 3 * √N := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [mul_div_assoc, div_eq_mul_one_div C]; exact mul_le_mul_of_nonneg_left t1 hC
    linarith) (by
    have a1 : C₃ / D.n * N ≤ C₃ / L ^ 3 * N := by
      refine mul_le_mul_of_nonneg_right ?_ hN
      rw [div_eq_mul_one_div, div_eq_mul_one_div C₃ (L ^ 3)]; exact mul_le_mul_of_nonneg_left t2 hC₃
    rw [Real.sq_sqrt hE]
    linarith)
  linarith

/-- The eigenvectors of the other low levels have a small overlap with the wave. -/
lemma low_other (al be Δ C₀ Ct : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hC₀ : 0 ≤ C₀) (s : ℕ) {X : ℝ} (hX : 0 ≤ X) : ∃ (K : ℝ) (n₀ : ℕ), 0 ≤ K ∧ ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n →
    ∀ (v : EuclideanSpace ℂ (Fin D.n)) (x : ℝ), ‖v‖ = 1 → opT D P L v = (x : ℂ) • v → x ≤ mm ((al - be + 1) / 2) 0 + X / L ^ 2 →
      eta ((al - be + 1) / 2) / L ^ 2 < |x - (mm ((al - be + 1) / 2) 0 + xs ((al - be + 1) / 2) s / L ^ 2)| → ‖inner ℂ (wav D L (s + 1)) v‖ ≤ K := by
  have hq : 0 < (al - be + 1) / 2 := by have := (abs_le.1 hbe).2; linarith
  obtain ⟨c₁, C₁, n₁, hc₁, hC₁, hsz⟩ := wav_size al be Δ C₀ Ct hbe hC₀ s
  obtain ⟨Y, dY⟩ : ∃ Y, Y = Real.pi * (s + 1) / 2 := ⟨_, rfl⟩
  have hY : 0 ≤ Y := by rw [dY]; positivity
  obtain ⟨C, n₂, hC, hres⟩ := wav_resid al be Δ C₀ Ct Y hbe hΔ hY hC₀
  obtain ⟨n₃, hn₃⟩ := small_n al be Δ C₀ Ct hC₀
  obtain ⟨Ce, hCe, hends⟩ := ends_low al be Δ C₀ Ct
  obtain ⟨q, dq⟩ : ∃ q, q = (al - be + 1) / 2 := ⟨_, rfl⟩
  rw [← dq] at hq hres hends ⊢
  have hη := eta_pos hq
  obtain ⟨Cm, hCm, hm⟩ := mm_small hq
  obtain ⟨B, dB⟩ : ∃ B, B = Cm * (Real.pi * (s + 1)) ^ 4 := ⟨_, rfl⟩
  have hB : 0 ≤ B := by rw [dB]; positivity
  obtain ⟨n₄, hn₄⟩ := large_L al be Δ C₀ Ct hC₀ (1 + 2 * B / eta q)
  obtain ⟨Q, dQ⟩ : ∃ Q, Q = Ce * (X + 1) := ⟨_, rfl⟩
  have hQ : 0 ≤ Q := by rw [dQ]; positivity
  refine ⟨2 * (C * Y * √Q + C) / eta q, max (max n₁ n₂) (max n₃ n₄), by positivity, fun D D' P P' L h hn v x hv1 hv hx hfar => ?_⟩
  obtain ⟨hL1, hy, -, -⟩ := hsz D D' P P' L h (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
  obtain ⟨t1, t2⟩ := hn₃ D D' P P' L h (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  obtain ⟨hL, -⟩ := hn₄ D D' P P' L h (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hL0 : 0 < L := by linarith
  rw [← dY] at hy
  have r := hres D D' P P' L h (((le_max_right _ _).trans (le_max_left _ _)).trans hn) (s + 1) (hy.trans (div_le_self hY hL1)) v
  have hen : ends D P (ex v) ≤ Q / L ^ 2 := by
    have h1 : En D P L (ex v) ≤ (mm q 0 + X / L ^ 2) * nsq D (ex v) := by
      rw [← opT_form, hv, inner_smul_right, inner_self_eq_norm_sq_to_K, nsq_ex, hv1]
      simpa using hx
    have h2 := hends D D' P P' L h (ex v) (X / L ^ 2) (by positivity) h1
    rw [nsq_ex, hv1, one_pow, mul_one] at h2
    refine h2.trans ?_
    rw [dQ, mul_div_assoc, add_div]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (t2.trans ?_)) hCe
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
  have hen2 : √(ends D P (ex v)) ≤ √Q / L := by
    refine (Real.sqrt_le_sqrt hen).trans (le_of_eq ?_)
    rw [Real.sqrt_div hQ, Real.sqrt_sq hL0.le]
  have hlev : |lev q L (s + 1) - (mm q 0 + xs q s / L ^ 2)| ≤ eta q / 2 / L ^ 2 := by
    obtain ⟨g1, g2⟩ := hm (Real.pi * ((s + 1 : ℕ) : ℝ) / L)
    have e1 : cq q * (Real.pi * ((s + 1 : ℕ) : ℝ) / L) ^ 2 = xs q s / L ^ 2 := by unfold xs; push_cast; field_simp
    have e2 : Cm * (Real.pi * ((s + 1 : ℕ) : ℝ) / L) ^ 4 = B / L ^ 4 := by rw [dB]; push_cast; field_simp
    have e3 : B / L ^ 4 ≤ eta q / 2 / L ^ 2 := by
      have k1 : 2 * B / eta q ≤ L ^ 2 := by nlinarith [show 0 ≤ 2 * B / eta q by positivity]
      rw [div_le_iff₀ hη] at k1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right k1 (sq_nonneg L)]
    have e4 : 0 ≤ eta q / 2 / L ^ 2 := by positivity
    rw [e1] at g1 g2
    rw [e2] at g2
    unfold lev
    rw [mm_zero hq, abs_le]
    constructor <;> linarith
  have hgap : eta q / 2 / L ^ 2 ≤ |x - lev q L (s + 1)| := by
    have h1 := abs_sub_le x (lev q L (s + 1)) (mm q 0 + xs q s / L ^ 2)
    have e : eta q / L ^ 2 = eta q / 2 / L ^ 2 + eta q / 2 / L ^ 2 := by ring
    linarith
  have hlhs : ‖inner ℂ (wav D L (s + 1)) (opT D P L v) - (lev q L (s + 1) : ℂ) * inner ℂ (wav D L (s + 1)) v‖ = |x - lev q L (s + 1)| * ‖inner ℂ (wav D L (s + 1)) v‖ := by
    rw [hv, inner_smul_right, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hlhs, nsq_ex, hv1, one_pow, Real.sqrt_one, mul_one] at r
  have hrhs : C * |ys L (s + 1)| * √(ends D P (ex v)) + C * √(Real.log D.n) / D.n ≤ (C * Y * √Q + C) / L ^ 2 := by
    have a1 : C * |ys L (s + 1)| * √(ends D P (ex v)) ≤ C * (Y / L) * (√Q / L) := mul_le_mul (mul_le_mul_of_nonneg_left hy hC) hen2 (Real.sqrt_nonneg _) (by positivity)
    have a2 : C * √(Real.log D.n) / D.n ≤ C * (1 / L ^ 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (t1.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL1 (by norm_num)))) hC
    refine (add_le_add a1 a2).trans (le_of_eq ?_)
    field_simp
  have h1 := (mul_le_mul_of_nonneg_right hgap (norm_nonneg (inner ℂ (wav D L (s + 1)) v))).trans (r.trans hrhs)
  rw [le_div_iff₀ hη]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * L ^ 2 by positivity)
  have e1 : eta q / 2 / L ^ 2 * ‖inner ℂ (wav D L (s + 1)) v‖ * (2 * L ^ 2) = ‖inner ℂ (wav D L (s + 1)) v‖ * eta q := by field_simp
  have e2 : (C * Y * √Q + C) / L ^ 2 * (2 * L ^ 2) = 2 * (C * Y * √Q + C) := by field_simp
  rw [e1, e2] at h2
  exact h2

end PairingMeasurements.Spec
