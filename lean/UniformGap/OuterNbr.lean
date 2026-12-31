/-
"A Uniform Volume Gap at Equal Weights", Section 8.3 (the neighbour bound), the part on real variables: the profiles at a
neighbouring source, equation (out-next), and the negative part of the weight there, equation (out-sharpN).
-/
import UniformGap.OuterSite
import UniformGap.CornerReal

namespace UniformGap
namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R : ℝ}
variable {z' w' : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
include H

lemma P1' : 3 / 2 ≤ P := H.z32.trans H.zP

lemma sig_pos' (h' : h ≤ A) : σ = 1 := by
  rcases H.hσ with hs | hs
  · exact hs
  · have h1 := H.hc; have h2 := H.cA; have := H.Q1; rw [hs] at h1; linarith

/-- Equation (out-next), first coordinate. -/
lemma next_X (hz' : 3 / 2 ≤ z') (h1 : z - 1 ≤ z') (h2 : z' ≤ z + 1) : |profile P z'| ≤ 61 * (X + 1) := by
  have hz := H.z32; have hp := H.p1; have hpz := H.hp; have hzP := H.zP; have hd := H.del0; have hX := H.X0
  have hdz := H.del_eq
  rw [abs_le]
  constructor
  · rcases le_or_gt P z' with h | h
    · have := neg_profile_le hz' (by linarith : 0 ≤ P) h
      linarith
    · linarith [profile_nonneg (by linarith : 1 < z') h.le]
  · have hκ : P ≤ 5 / 3 * p * z' := by
      have : p * z ≤ p * (5 / 3 * z') := by gcongr; linarith
      linarith
    have h3 := profile_le (by linarith : 0 ≤ P) hz' hκ (by linarith : 0 ≤ del + 1) (by linarith)
    have h4 : (1 + 5 / 3 * p) * (1 + 9 / 5 * (5 / 3 * p) ^ 2) ≤ 25 / 3 * ((1 + p) * (1 + p ^ 2)) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ p - 1) (sq_nonneg p), sq_nonneg p]
    have h5 : profile P z' ≤ (del + 1) * (25 / 3 * ((1 + p) * (1 + p ^ 2))) :=
      h3.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
    have h6 : del * ((1 + p) * (1 + p ^ 2)) ≤ X := by
      have := H.X_ge_fz; rw [H.hfz] at this; linarith
    rcases le_or_gt (1 / 3) del with h7 | h7
    · have : 0 ≤ (3 * del - 1) * ((1 + p) * (1 + p ^ 2)) := mul_nonneg (by linarith) (by positivity)
      linarith
    · have h8 : p ≤ 11 / 9 := by
        by_contra h9; push Not at h9
        have := H.pz
        nlinarith
      have h9 : (1 + p) * (1 + p ^ 2) ≤ (1 + 11 / 9) * (1 + (11 / 9) ^ 2) := by gcongr
      linarith

/-- The neighbour is on the same side of `Q`. -/
lemma next_w (h1 : w - 1 ≤ w') (h2 : w' ≤ w + 1) : 0 ≤ σ * (Q - w') ∧ σ * (Q - w') ≤ 2 * et ∧ 1 < w' ∨ w' = 1 ∧ σ = 1 := by
  have h3 := H.et1; have h4 := H.het; have h5 := H.w2; have hQ := H.Q1
  rcases H.hσ with hs | hs
  · rw [hs] at h4 ⊢
    rcases (by linarith : 1 ≤ w').eq_or_lt with h | h
    · right; exact ⟨h.symm, rfl⟩
    · left; exact ⟨by linarith, by linarith, h⟩
  · rw [hs] at h4 ⊢; left; exact ⟨by linarith, by linarith, by linarith⟩

/-- Equation (out-next), second coordinate. -/
lemma next_Y (hw' : 3 / 2 ≤ w') (h1 : w - 1 ≤ w') (h2 : w' ≤ w + 1) :
    0 ≤ σ * profile Q w' ∧ σ * profile Q w' ≤ 29 * Y := by
  have h3 := H.et1; have h4 := H.het; have h5 := H.w2; have hQ := H.Q1; have hq := H.q0; have hqw := H.hq
  have hYb : et * ((1 + q) * (1 + q ^ 2)) ≤ Y := by
    have h6 : 0 ≤ e₂ / w := by have := H.e₂0; positivity
    rw [H.hY, H.hb]; linarith
  rcases H.hσ with hs | hs
  · rw [hs] at h4 ⊢
    refine ⟨by linarith [profile_nonneg (by linarith : 1 < w') (by linarith : w' ≤ Q)], ?_⟩
    have hκ : Q ≤ 2 * q * w' := by
      have : q * w ≤ q * (2 * w') := by gcongr; linarith
      linarith
    have h7 := profile_le (by linarith : 0 ≤ Q) hw' hκ (by linarith : 0 ≤ 2 * et) (by linarith)
    have h8 : (1 + 2 * q) * (1 + 9 / 5 * (2 * q) ^ 2) ≤ 29 / 2 * ((1 + q) * (1 + q ^ 2)) := by
      nlinarith [mul_pos hq hq, mul_pos (mul_pos hq hq) hq]
    have := mul_le_mul_of_nonneg_left h8 (by linarith : 0 ≤ 2 * et)
    linarith
  · rw [hs] at h4 ⊢
    refine ⟨by linarith [profile_nonpos (by linarith : 1 < w') (by linarith : 0 ≤ Q) (by linarith : Q ≤ w')], ?_⟩
    have := neg_profile_le hw' (by linarith : 0 ≤ Q) (by linarith : Q ≤ w')
    have := H.Y_b; have := H.et_le_b
    linarith

omit H in
/-- `(U²/t - t)²` and the correction against the profile, for `t ≤ U`. -/
lemma first_split {U t : ℝ} (ht : 3 / 2 ≤ t) (hU : t ≤ U) :
    2 * (t ^ 2 - U ^ 2) + t * profile U t ≤ (U ^ 2 / t - t) ^ 2 + profile U t / t ∧
      0 ≤ U ^ 2 / t - t ∧ (U ^ 2 / t - t) * (1 + U ^ 2 / t ^ 2) ≤ profile U t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t ^ 2 - 1 := by nlinarith
  have hUt : t ^ 2 ≤ U ^ 2 := by gcongr
  have e0 : (U ^ 2 / t - t) * (1 + U ^ 2 / t ^ 2) = (U ^ 4 - t ^ 4) / t ^ 3 := by field_simp; ring
  have e1 : profile U t - (U ^ 4 - t ^ 4) / t ^ 3 = U ^ 2 * (U ^ 2 - t ^ 2) / (t ^ 3 * (t ^ 2 - 1)) := by
    unfold profile; field_simp; ring
  have h0 : 0 ≤ U ^ 2 * (U ^ 2 - t ^ 2) / (t ^ 3 * (t ^ 2 - 1)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  refine ⟨?_, ?_, by rw [e0]; linarith⟩
  · rw [square_identity (by linarith)]
    have e2 : U ^ 2 * (U ^ 2 - t ^ 2) / (t ^ 2 * (t ^ 2 - 1)) ≤ profile U t / t := by
      have e3 : profile U t / t - U ^ 2 * (U ^ 2 - t ^ 2) / (t ^ 2 * (t ^ 2 - 1)) = (U ^ 2 - t ^ 2) / t ^ 2 := by
        unfold profile; field_simp; ring
      have : 0 ≤ (U ^ 2 - t ^ 2) / t ^ 2 := div_nonneg (by linarith) (by positivity)
      linarith
    have : (t - U ^ 2 / t) ^ 2 = (U ^ 2 / t - t) ^ 2 := by ring
    linarith
  · have : t ≤ U ^ 2 / t := by rw [le_div_iff₀ ht0]; nlinarith
    linarith

/-- The first coordinate of `𝒟'` beyond the cut. -/
lemma first_beyond (h : P < z') (h1 : z' ≤ P + 1) : 2 * (z' ^ 2 - P ^ 2) + z' * profile P z' ≤ 4 := by
  have hP : 0 < P := by linarith [H.z32, H.zP]
  have hz : 3 / 2 ≤ z' := by linarith [H.z32, H.zP]
  rw [square_identity (by linarith), sq_sub_factor (by linarith)]
  have h2 : P / z' ≤ 1 := by rw [div_le_one (by linarith)]; exact h.le
  have h3 : 0 ≤ P / z' := by positivity
  have h4 : P ^ 2 * (P ^ 2 - z' ^ 2) / (z' ^ 2 * (z' ^ 2 - 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith))
      (mul_nonneg (sq_nonneg _) (by nlinarith))
  have h5 : (P - z') ^ 2 ≤ 1 ^ 2 := by
    rw [← neg_sub, neg_sq]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h6 : (1 + P / z') ^ 2 ≤ 2 ^ 2 := by gcongr; linarith
  have : (P - z') ^ 2 * (1 + P / z') ^ 2 ≤ 1 ^ 2 * 2 ^ 2 := by gcongr
  linarith
end OutSite

end UniformGap
