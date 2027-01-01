/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: the algebra of `K = Im (f ḡ)`. A combination
`a₁ f + a₂ g` has a real ratio if `Im (a₁ ā₂) = 0`; then the square of any other solution drops out of `K`.
-/
import Mathlib

namespace PhaseRule.LinearTest

open Complex ComplexConjugate

theorem im_mul_conj_swap (a b : ℂ) : (b * conj a).im = -(a * conj b).im := by simp; ring

theorem im_self (a : ℂ) : (a * conj a).im = 0 := by simp; ring

/-- One combination with a real ratio. -/
theorem cross_one {a₁ a₂ : ℂ} (h : (a₁ * conj a₂).im = 0) (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0) :
    ∃ D, 0 ≤ D ∧ ∀ F G : ℂ, |(F * conj G).im| ≤ D * (‖a₁ * F + a₂ * G‖ * (‖F‖ + ‖G‖)) := by
  have hb : ∀ {N x y : ℝ} {a : ℂ}, a ≠ 0 → 0 ≤ y → N ≤ y → ‖a‖ ^ 2 * |x| ≤ ‖a‖ * N → |x| ≤ ‖a‖⁻¹ * y := fun {N x y a} ha hy hN hx => by
    have h1 : 0 < ‖a‖ := norm_pos_iff.2 ha
    have h2 : ‖a‖ * |x| ≤ N := le_of_mul_le_mul_left (by linarith [show ‖a‖ * (‖a‖ * |x|) = ‖a‖ ^ 2 * |x| by ring]) h1
    rw [inv_mul_eq_div, le_div_iff₀ h1]; linarith
  rcases h0 with h0 | h0
  · refine ⟨‖a₁‖⁻¹, by positivity, fun F G => hb (N := ‖a₁ * F + a₂ * G‖ * ‖G‖) h0 (by positivity) (by gcongr; linarith [norm_nonneg F]) ?_⟩
    have e : ‖a₁‖ ^ 2 * (F * conj G).im = ((a₁ * F + a₂ * G) * conj (a₁ * G)).im := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [mul_im, mul_re, add_re, add_im, conj_re, conj_im, map_mul] at h ⊢
      linear_combination (G.re ^ 2 + G.im ^ 2) * h
    calc ‖a₁‖ ^ 2 * |(F * conj G).im| = |‖a₁‖ ^ 2 * (F * conj G).im| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a₁‖ ^ 2)]
      _ ≤ ‖(a₁ * F + a₂ * G) * conj (a₁ * G)‖ := by rw [e]; exact abs_im_le_norm _
      _ = _ := by rw [norm_mul, norm_conj, norm_mul]; ring
  · refine ⟨‖a₂‖⁻¹, by positivity, fun F G => hb (N := ‖a₁ * F + a₂ * G‖ * ‖F‖) h0 (by positivity) (by gcongr; linarith [norm_nonneg G]) ?_⟩
    have e : ‖a₂‖ ^ 2 * (F * conj G).im = -((a₁ * F + a₂ * G) * conj (a₂ * F)).im := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [mul_im, mul_re, add_re, add_im, conj_re, conj_im, map_mul] at h ⊢
      linear_combination (F.re ^ 2 + F.im ^ 2) * h
    calc ‖a₂‖ ^ 2 * |(F * conj G).im| = |‖a₂‖ ^ 2 * (F * conj G).im| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a₂‖ ^ 2)]
      _ ≤ ‖(a₁ * F + a₂ * G) * conj (a₂ * F)‖ := by rw [e, abs_neg]; exact abs_im_le_norm _
      _ = _ := by rw [norm_mul, norm_conj, norm_mul]; ring

/-- Two independent combinations with real ratios. -/
theorem cross_two {a₁ a₂ b₁ b₂ : ℂ} (ha : (a₁ * conj a₂).im = 0) (hb : (b₁ * conj b₂).im = 0) (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    ∃ D, 0 ≤ D ∧ ∀ F G : ℂ, |(F * conj G).im| ≤ D * (‖a₁ * F + a₂ * G‖ * ‖b₁ * F + b₂ * G‖) := by
  have h1 : 0 < ‖a₁ * b₂ - a₂ * b₁‖ := norm_pos_iff.2 hD
  refine ⟨(‖a₁‖ * ‖b₂‖ + ‖a₂‖ * ‖b₁‖) / ‖a₁ * b₂ - a₂ * b₁‖ ^ 2, by positivity, fun F G => ?_⟩
  set Y := a₁ * F + a₂ * G with hY
  set Z := b₁ * F + b₂ * G with hZ
  have eF : (a₁ * b₂ - a₂ * b₁) * F = b₂ * Y - a₂ * Z := by rw [hY, hZ]; ring
  have eG : (a₁ * b₂ - a₂ * b₁) * G = a₁ * Z - b₁ * Y := by rw [hY, hZ]; ring
  have e : ‖a₁ * b₂ - a₂ * b₁‖ ^ 2 * (F * conj G).im = (b₂ * conj a₁ * (Y * conj Z) + a₂ * conj b₁ * (Z * conj Y)).im := by
    have e1 : ((‖a₁ * b₂ - a₂ * b₁‖ ^ 2 : ℝ) : ℂ) * (F * conj G) = (b₂ * Y - a₂ * Z) * conj (a₁ * Z - b₁ * Y) := by
      rw [← eF, ← eG, map_mul, ← normSq_eq_norm_sq, ← mul_conj]; ring
    rw [← im_ofReal_mul, e1]
    simp only [mul_im, mul_re, add_im, sub_re, sub_im, conj_re, conj_im, map_mul, map_sub] at ha hb ⊢
    linear_combination (Z.re ^ 2 + Z.im ^ 2) * ha + (Y.re ^ 2 + Y.im ^ 2) * hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc |(F * conj G).im| * ‖a₁ * b₂ - a₂ * b₁‖ ^ 2 = |‖a₁ * b₂ - a₂ * b₁‖ ^ 2 * (F * conj G).im| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a₁ * b₂ - a₂ * b₁‖ ^ 2), mul_comm]
    _ ≤ ‖b₂ * conj a₁ * (Y * conj Z) + a₂ * conj b₁ * (Z * conj Y)‖ := by rw [e]; exact abs_im_le_norm _
    _ ≤ ‖b₂ * conj a₁ * (Y * conj Z)‖ + ‖a₂ * conj b₁ * (Z * conj Y)‖ := norm_add_le _ _
    _ = _ := by simp only [norm_mul, norm_conj]; ring

/-- The two half-turns: the parameter `h` of the first one is real, and the regular solution at the second corner has a real ratio. Here
`μ = ω s`, `ω² = 1/e = ±1`, and `ω t` is the product of the two half-turn factors. -/
theorem real_ratio {a₁ a₂ h : ℂ} {s t e : ℝ} (hs : s ≠ 0) (hs1 : s ^ 2 ≠ 1) (ht : t ^ 2 = 1) (he : e ^ 2 = 1) (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0)
    (h1 : a₁ * (s * (1 - h)) - a₂ * (e / s * h) = t * a₁) (h2 : a₁ * (s * h) + a₂ * (e / s * (1 + h)) = t * a₂) :
    h.im = 0 ∧ (a₁ * conj a₂).im = 0 := by
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have heC : (e : ℂ) ^ 2 = 1 := by exact_mod_cast he
  have htC : (t : ℂ) ^ 2 = 1 := by exact_mod_cast ht
  have hse : s ^ 2 - e ≠ 0 := fun h => by
    rcases mul_eq_zero.1 (show (e - 1) * (e + 1) = 0 by linear_combination he) with h' | h'
    all_goals first | exact hs1 (by linarith) | nlinarith [sq_nonneg s]
  have hdet : h * (t * (s ^ 2 - e)) = t * s ^ 2 + t * e - (e + 1) * s := by
    have h3 : (s * (1 - h) - t) * (e / s * (1 + h) - t) + e / s * h * (s * h) = (0 : ℂ) := by
      rcases h0 with h0 | h0
      · refine mul_left_cancel₀ h0 ?_
        linear_combination (e / s * (1 + h) - t : ℂ) * h1 + (e / s * h : ℂ) * h2
      · refine mul_left_cancel₀ h0 ?_
        linear_combination (s * (1 - h) - t : ℂ) * h2 - (s * h : ℂ) * h1
    field_simp at h3
    linear_combination h3 - (s : ℂ) * htC
  have hh : h = (((t * s ^ 2 + t * e - (e + 1) * s) / (t * (s ^ 2 - e)) : ℝ) : ℂ) := by
    have ht0 : t ≠ 0 := fun h => by rw [h] at ht; norm_num at ht
    have h4 : ((t * (s ^ 2 - e) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_ne_zero ht0 hse)
    rw [ofReal_div, eq_div_iff h4]
    push_cast; exact hdet
  have hhr : h.im = 0 := by rw [hh]; exact ofReal_im _
  refine ⟨hhr, ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, h = x := ⟨_, hh⟩
  have e0 : e ≠ 0 := fun h => by rw [h] at he; norm_num at he
  by_cases hx : x = 0
  · subst hx
    have h5 : a₁ * ((s - t : ℝ) : ℂ) = 0 := by push_cast; push_cast at h1; linear_combination h1
    have h6 : s - t ≠ 0 := fun h => hs1 (by rw [sub_eq_zero.1 h, ht])
    rw [(mul_eq_zero.1 h5).resolve_right (ofReal_ne_zero.2 h6), zero_mul, zero_im]
  · have h5 : a₂ = ((s * (s * (1 - x) - t) / (e * x) : ℝ) : ℂ) * a₁ := by
      have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
      have e0C : (e : ℂ) ≠ 0 := ofReal_ne_zero.2 e0
      push_cast
      field_simp at h1 ⊢
      linear_combination -h1
    rw [h5, map_mul, conj_ofReal, show a₁ * (((s * (s * (1 - x) - t) / (e * x) : ℝ) : ℂ) * conj a₁) =
      ((s * (s * (1 - x) - t) / (e * x) : ℝ) : ℂ) * (a₁ * conj a₁) by ring, im_ofReal_mul, im_self, mul_zero]

/-- A half-turn with a real parameter does not change `K`. -/
theorem turn_im {α h F G : ℂ} (hα : normSq α = 1) (hh : h.im = 0) :
    (α * ((1 + h) * F - h * G) * conj (α * (h * F + (1 - h) * G))).im = (F * conj G).im := by
  have e : α * ((1 + h) * F - h * G) * conj (α * (h * F + (1 - h) * G)) = (α * conj α) * (((1 + h) * F - h * G) * conj (h * F + (1 - h) * G)) := by
    rw [map_mul]; ring
  rw [e, mul_conj, hα, ofReal_one, one_mul]
  simp only [mul_im, mul_re, add_re, add_im, sub_re, sub_im, one_re, one_im, conj_re, conj_im, hh]
  ring

end PhaseRule.LinearTest
