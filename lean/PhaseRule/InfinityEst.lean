/-
The a priori estimate for `d'' = 2 ψ d' + r d + s`, `ψ = e^w / 8 + (k+1)/2`, on the rectangle `X ≤ Re w ≤ n`, `|Im w| ≤ π`, with small
data at the point `n` of the real axis. The function `H = d' + (r d + s) / (2ψ)` satisfies `H' = 2ψ H + O(e^(-Re w))`, so that no decay of the
integrating factor is needed.
-/
import PhaseRule.InfinityPath

namespace PhaseRule.InfinityAux

open Complex Set

/-- `2 ψ`, the logarithmic derivative of the square of `outFactor`. -/
noncomputable def lam (k : ℝ) (w : ℂ) : ℂ := exp w / 4 + (k + 1)

/-- The integrating factor for `lam`. -/
noncomputable def decay (k : ℝ) (w : ℂ) : ℂ := exp (-(exp w / 4 + (k + 1) * w))

theorem hasDerivAt_lam (k : ℝ) (w : ℂ) : HasDerivAt (lam k) (exp w / 4) w :=
  ((hasDerivAt_exp w).div_const 4).add_const _

theorem hasDerivAt_decay (k : ℝ) (w : ℂ) : HasDerivAt (decay k) (-lam k w * decay k w) w := by
  have h := ((((hasDerivAt_exp w).div_const 4).fun_add ((hasDerivAt_id w).const_mul ((k : ℂ) + 1))).fun_neg).cexp
  convert! h using 1
  simp only [lam, decay, id]; ring

theorem decay_ne (k : ℝ) (w : ℂ) : decay k w ≠ 0 := exp_ne_zero _

theorem norm_decay (k : ℝ) (w : ℂ) : ‖decay k w‖ = Real.exp (-(Real.exp w.re * Real.cos w.im / 4 + (k + 1) * w.re)) := by
  rw [decay, norm_exp]
  congr 1
  have : ((k : ℂ) + 1) * w = ((k + 1 : ℝ) : ℂ) * w := by push_cast; ring
  rw [this, neg_re, add_re, re_ofReal_mul, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, div_ofReal_re, exp_re]

theorem decay_vertical (k : ℝ) (z z' : ℂ) (h : z'.re = z.re) (h1 : |z'.im| ≤ |z.im|) (h2 : |z.im| ≤ Real.pi) : ‖decay k z'‖ ≤ ‖decay k z‖ := by
  rw [norm_decay, norm_decay, h, ← Real.cos_abs z.im, ← Real.cos_abs z'.im]
  have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h2 h1
  gcongr

theorem decay_real {k X : ℝ} (hX : 8 * |k + 1| ≤ Real.exp X) (x t : ℝ) (hx : X ≤ x) (ht : x ≤ t) : ‖decay k t‖ ≤ ‖decay k x‖ := by
  rw [norm_decay, norm_decay]
  simp only [ofReal_re, ofReal_im, Real.cos_zero, mul_one]
  have h1 : Real.exp X ≤ Real.exp x := Real.exp_le_exp.2 hx
  have h2 : Real.exp x * (t - x) ≤ Real.exp t - Real.exp x := by
    have := Real.add_one_le_exp (t - x)
    have h3 : Real.exp t = Real.exp x * Real.exp (t - x) := by rw [← Real.exp_add]; congr 1; ring
    rw [h3]; nlinarith [Real.exp_pos x]
  have h4 : -(k + 1) ≤ Real.exp x / 8 := by linarith [neg_abs_le (k + 1)]
  have h5 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 ht)
  have h6 := mul_nonneg (Real.exp_pos x).le (sub_nonneg.2 ht)
  apply Real.exp_le_exp.2
  nlinarith

theorem norm_lam {k X : ℝ} (hX : 8 * |k + 1| ≤ Real.exp X) {w : ℂ} (hw : X ≤ w.re) : Real.exp w.re / 8 ≤ ‖lam k w‖ := by
  have h1 : Real.exp X ≤ Real.exp w.re := Real.exp_le_exp.2 hw
  have h2 : ‖exp w / 4‖ = Real.exp w.re / 4 := by rw [norm_div, norm_exp]; norm_num
  have h3 : ‖((k : ℂ) + 1)‖ = |k + 1| := by
    rw [show ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs]
  have h4 := norm_sub_le_norm_add (exp w / 4) ((k : ℂ) + 1)
  rw [h2, h3] at h4
  rw [lam]
  linarith

/-- **The a priori estimate.** -/
theorem apriori {k X n M σ ε : ℝ} (hX : 8 * |k + 1| ≤ Real.exp X) (hX' : 1632 * M ≤ Real.exp X) (hn : X ≤ n) (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    {d D r r₁ s s₁ : ℂ → ℂ} (hd : ∀ z ∈ Rect X n, HasDerivAt d (D z) z)
    (hD : ∀ z ∈ Rect X n, HasDerivAt D (lam k z * D z + r z * d z + s z) z) (hr : ∀ z ∈ Rect X n, HasDerivAt r (r₁ z) z)
    (hs : ∀ z ∈ Rect X n, HasDerivAt s (s₁ z) z) (br : ∀ z ∈ Rect X n, ‖r z‖ ≤ M) (br₁ : ∀ z ∈ Rect X n, ‖r₁ z‖ ≤ M)
    (bs : ∀ z ∈ Rect X n, ‖s z‖ ≤ σ) (bs₁ : ∀ z ∈ Rect X n, ‖s₁ z‖ ≤ σ) (h0 : ‖d n‖ ≤ ε) (h1 : ‖D n‖ * (n - X + 4) ≤ ε) {w : ℂ}
    (hw : w ∈ Rect X n) : ‖d w‖ ≤ 5 * ε + 1360 * σ * Real.exp (-w.re) ∧ ‖D w‖ ≤ 5 * ε + 1360 * σ * Real.exp (-w.re) := by
  -- the maximum of `‖d‖ + ‖D‖`
  have hcompact : IsCompact (Rect X n) := by
    have : Rect X n = Icc X n ×ℂ Icc (-Real.pi) Real.pi := by
      ext z; simp [Rect, mem_reProdIm, abs_le, and_assoc]
    rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨z₀, hz₀, hmax⟩ := hcompact.exists_isMaxOn ⟨w, hw⟩ (f := fun z => ‖d z‖ + ‖D z‖)
    (fun z hz => ((hd z hz).continuousAt.norm.add (hD z hz).continuousAt.norm).continuousWithinAt)
  set N := ‖d z₀‖ + ‖D z₀‖ with hN
  have hmax' : ∀ z ∈ Rect X n, ‖d z‖ + ‖D z‖ ≤ N := fun z hz => hmax hz
  have hN0 : 0 ≤ N := by positivity
  set T := M * N + σ with hT
  have hT0 : 0 ≤ T := by positivity
  have hnn : (n : ℂ) ∈ Rect X n := ⟨by simpa using hn, by simp, by simp [Real.pi_pos.le]⟩
  have hlam : ∀ z ∈ Rect X n, Real.exp z.re / 8 ≤ ‖lam k z‖ := fun z hz => norm_lam hX hz.1
  have hlam0 : ∀ z ∈ Rect X n, lam k z ≠ 0 := fun z hz => norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hlam z hz))
  -- the inhomogeneous part and its derivative
  let u : ℂ → ℂ := fun z => (r z * d z + s z) / lam k z
  let u₁ : ℂ → ℂ := fun z => ((r₁ z * d z + r z * D z + s₁ z) * lam k z - (r z * d z + s z) * (exp z / 4)) / lam k z ^ 2
  have hu : ∀ z ∈ Rect X n, HasDerivAt u (u₁ z) z := fun z hz =>
    (((hr z hz).fun_mul (hd z hz)).fun_add (hs z hz)).fun_div (hasDerivAt_lam k z) (hlam0 z hz)
  have bA : ∀ z ∈ Rect X n, ‖r z * d z + s z‖ ≤ T := by
    intro z hz
    have h2 := mul_le_mul (br z hz) (show ‖d z‖ ≤ N by linarith [hmax' z hz, norm_nonneg (D z)]) (norm_nonneg _) hM
    calc _ ≤ ‖r z‖ * ‖d z‖ + ‖s z‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ _ := add_le_add h2 (bs z hz)
  have bA₁ : ∀ z ∈ Rect X n, ‖r₁ z * d z + r z * D z + s₁ z‖ ≤ T := by
    intro z hz
    have h2 := mul_le_mul_of_nonneg_right (br₁ z hz) (norm_nonneg (d z))
    have h3 := mul_le_mul_of_nonneg_right (br z hz) (norm_nonneg (D z))
    have h4 := mul_le_mul_of_nonneg_left (hmax' z hz) hM
    calc _ ≤ ‖r₁ z‖ * ‖d z‖ + ‖r z‖ * ‖D z‖ + ‖s₁ z‖ := by rw [← norm_mul, ← norm_mul]; exact norm_add₃_le
      _ ≤ _ := by linarith [bs₁ z hz]
  have hinv : ∀ z ∈ Rect X n, ‖lam k z‖⁻¹ ≤ 8 * Real.exp (-z.re) := by
    intro z hz
    calc _ ≤ (Real.exp z.re / 8)⁻¹ := inv_anti₀ (by positivity) (hlam z hz)
      _ = _ := by rw [Real.exp_neg, inv_div]; rfl
  have bu : ∀ z ∈ Rect X n, ‖u z‖ ≤ 8 * T * Real.exp (-z.re) := by
    intro z hz
    rw [norm_div, div_eq_mul_inv]
    calc _ ≤ T * (8 * Real.exp (-z.re)) := mul_le_mul (bA z hz) (hinv z hz) (by positivity) hT0
      _ = _ := by ring
  have bu₁ : ∀ z ∈ Rect X n, ‖u₁ z‖ ≤ 0 + 24 * T * Real.exp (-z.re) := by
    intro z hz
    have h2 : u₁ z = (r₁ z * d z + r z * D z + s₁ z) * (lam k z)⁻¹ - (r z * d z + s z) * (exp z / 4) * ((lam k z)⁻¹ * (lam k z)⁻¹) := by
      have := hlam0 z hz
      simp only [u₁]; field_simp
    have h3 : ‖exp z / 4‖ = Real.exp z.re / 4 := by rw [norm_div, norm_exp]; norm_num
    have h4 : Real.exp z.re * Real.exp (-z.re) = 1 := by rw [← Real.exp_add]; simp
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, h3, norm_inv]
    calc _ ≤ T * (8 * Real.exp (-z.re)) + T * (Real.exp z.re / 4) * ((8 * Real.exp (-z.re)) * (8 * Real.exp (-z.re))) := by
          gcongr
          exacts [bA₁ z hz, hinv z hz, bA z hz, hinv z hz, hinv z hz]
      _ = 8 * T * Real.exp (-z.re) + 16 * T * (Real.exp z.re * Real.exp (-z.re)) * Real.exp (-z.re) := by ring
      _ = _ := by rw [h4]; ring
  have hH : ∀ z ∈ Rect X n, HasDerivAt (fun z => D z + u z) (lam k z * (D z + u z) + u₁ z) z := by
    intro z hz
    convert! (hD z hz).fun_add (hu z hz) using 1
    have : lam k z * u z = r z * d z + s z := mul_div_cancel₀ _ (hlam0 z hz)
    rw [mul_add, this]; ring
  have hexp : ∀ z ∈ Rect X n, Real.exp (-n) ≤ Real.exp (-z.re) := fun z hz => Real.exp_le_exp.2 (by linarith [hz.2.1])
  have bD : ∀ z ∈ Rect X n, ‖D z‖ ≤ ‖D n‖ + 136 * T * Real.exp (-z.re) := by
    intro z hz
    have h2 := damped_path (decay_ne k) (hasDerivAt_decay k) (decay_vertical k) (decay_real hX) hH le_rfl (by positivity) bu₁ hz
    have h3 := bu n hnn
    have h4 := bu z hz
    have h5 := norm_add_le (D n) (u n)
    have h6 := norm_sub_le (D z + u z) (u z)
    rw [add_sub_cancel_right] at h6
    have h7 := mul_le_mul_of_nonneg_left (hexp z hz) (show 0 ≤ 8 * T by positivity)
    simp only [ofReal_re] at h3
    simp only [zero_mul, add_zero] at h2
    linarith
  have bd : ∀ z ∈ Rect X n, ‖d z - d n‖ ≤ ‖D n‖ * (n - z.re + 4) + 680 * T * Real.exp (-z.re) := by
    intro z hz
    have h2 := damped_path (X := X) (n := n) (J := fun z => d z - d n) (e := D) (lam := fun _ => 0) (E := fun _ => 1) (by simp)
      (fun z => by simpa using hasDerivAt_const z (1 : ℂ)) (by simp) (by simp) (fun z hz => by simpa using (hd z hz).sub_const (d n))
      (norm_nonneg (D n)) (by positivity) bD hz
    simp only [sub_self, norm_zero, zero_add] at h2
    linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans h0
  have hDn : ‖D n‖ ≤ ε := by nlinarith [norm_nonneg (D n)]
  have hrow : ∀ z ∈ Rect X n, ‖d z‖ ≤ 2 * ε + 680 * T * Real.exp (-z.re) ∧ ‖D z‖ ≤ ε + 136 * T * Real.exp (-z.re) := by
    intro z hz
    refine ⟨?_, by linarith [bD z hz]⟩
    have h2 := bd z hz
    have h3 : ‖D n‖ * (n - z.re + 4) ≤ ‖D n‖ * (n - X + 4) := mul_le_mul_of_nonneg_left (by linarith [hz.1]) (norm_nonneg _)
    have h4 := norm_le_norm_add_norm_sub' (d z) (d n)
    linarith
  -- close the estimate for `N`
  have hMe : ∀ z ∈ Rect X n, 1632 * M * Real.exp (-z.re) ≤ 1 := by
    intro z hz
    have h2 : 1632 * M ≤ Real.exp z.re := hX'.trans (Real.exp_le_exp.2 hz.1)
    calc _ ≤ Real.exp z.re * Real.exp (-z.re) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have hT2 : T ≤ 6 * M * ε + 2 * σ := by
    have h2 := (hrow z₀ hz₀).1
    have h3 := (hrow z₀ hz₀).2
    have h4 : N ≤ 3 * ε + 816 * T * Real.exp (-z₀.re) := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hM
    have h6 := mul_le_mul_of_nonneg_left (hMe z₀ hz₀) hT0
    linarith
  have h2 := mul_le_mul_of_nonneg_right hT2 (Real.exp_pos (-w.re)).le
  have h3 := mul_le_mul_of_nonneg_left (hMe w hw) hε
  have h4 := hrow w hw
  have h5 : 0 ≤ T * Real.exp (-w.re) := by positivity
  constructor <;> nlinarith

end PhaseRule.InfinityAux
