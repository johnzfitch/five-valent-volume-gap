/-
"A Uniform Volume Gap at Equal Weights", Section 7.1: Lemma 7.2, the quadratic multiplier and its positive terms.
-/
import UniformGap.MiddleSite

namespace UniformGap.MidSite

variable {A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ}
variable (H : MidSite A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂)
include H

/-- Equation (34): the exact value of `2W₀` for `F₀(t) = t - a_* t²`, `G(t) = t`. -/
lemma quad_exact :
    (1 + (1 - 2 * a * r)) * D + (r - a * (r ^ 2 + 1) + s) * X + σ * (s - (r - a * (r ^ 2 + 1))) * Y =
      ds * (M + X₂ / 2) + 4 * (1 - a * R) * ((R - r) ^ 2 + 2 * r * del) + a * (r * s - 1) * X₂ +
        (Cy + σ * a) * Y₂ - 4 * a * (del - et) := by
  have hY : Y = Y₂ + 4 * (Q - w) := by linarith [H.hY₂]
  have hX : X = X₂ + 4 * del := by linarith [H.hX₂]
  have h2 := H.ha
  have hc := H.hc
  rw [H.D_lin, hY, hX, H.hCy, H.hds, H.hr, H.hs, H.het, H.hR, H.hdel]
  rw [H.hR] at h2
  rcases H.hσ with h' | h' <;> rw [h'] at hc ⊢
  · have hQ : Q = h + c := by linarith
    subst hQ
    linear_combination 4 * (A + c - (x + w - h)) * h2
  · have hQ : Q = h - c := by linarith
    subst hQ
    linear_combination 4 * (A + c - (x - w + h)) * h2

/-- The middle term of (34) is at least `4eδ + 2eη²/A`. -/
lemma quad_square : 4 * (e * del) + 2 * (e * et ^ 2 / A) ≤ 4 * (1 - a * R) * ((R - r) ^ 2 + 2 * r * del) := by
  have h1 := H.aR; have h2 := H.RA; have h3 := H.R2A; have h4 := H.A2; have h5 := H.e0; have h6 := H.del0
  have hR : 0 < R := by linarith
  have h7 : 1 - a * R = e / R := by rw [eq_div_iff hR.ne']; exact h1
  have h8 : (R - r) ^ 2 + 2 * r * del = et ^ 2 + 2 * R * del - del ^ 2 := by
    have : r = R - (del + et) := by linarith [H.Rr]
    rw [this]; ring
  have h9 : del ≤ R := by linarith [H.hdel, H.x2]
  rw [h7, h8]
  have h10 : et ^ 2 + R * del ≤ et ^ 2 + 2 * R * del - del ^ 2 := by nlinarith
  calc 4 * (e * del) + 2 * (e * et ^ 2 / A) = 4 * (e / R) * (R * del) + 4 * (e * et ^ 2 / (2 * A)) := by
        field_simp; ring
    _ ≤ 4 * (e / R) * (R * del) + 4 * (e * et ^ 2 / R) := by gcongr
    _ = 4 * (e / R) * (et ^ 2 + R * del) := by ring
    _ ≤ _ := by gcongr

/-- The last term of (34). -/
lemma quad_last : 4 * a * (del - et) ≤ e * del + e * et ^ 2 / (2 * A) + 2 * ds := by
  have h1 := H.s_eq; have h2 := H.s1; have h3 := H.aA; have h4 := H.A2; have h5 := H.a0
  have h6 := H.e0; have h7 := H.del0; have h8 := H.ds_ge
  have hA : 0 < A := by linarith
  have h10 : 0 ≤ e * et ^ 2 / (2 * A) := by positivity
  have h11 : 0 ≤ e * del := by positivity
  rcases le_total del et with h | h
  · nlinarith [H.ds0]
  have he : 1 ≤ e := by linarith
  have h12 : 4 * a * (del - et) ≤ 2 * (del - et) / A := by
    rw [le_div_iff₀ hA]; nlinarith
  have h13 : 2 * (del - et) / A ≤ del + (et ^ 2 / (2 * A) + 2 / A) := by
    rw [← sub_nonneg]
    have : del + (et ^ 2 / (2 * A) + 2 / A) - 2 * (del - et) / A =
        (del * (A - 2) + (et + 2) ^ 2 / 2) / A := by field_simp; ring
    rw [this]
    have : 0 ≤ del * (A - 2) := mul_nonneg h7 (by linarith)
    positivity
  have h14 : 2 / A ≤ 2 * ds := by rw [div_le_iff₀ hA]; nlinarith
  have h15 : del ≤ e * del := by nlinarith
  have h16 : et ^ 2 / (2 * A) ≤ e * et ^ 2 / (2 * A) := by
    gcongr; nlinarith [sq_nonneg et]
  linarith

/-- `C_y + σ a_* ≥ C_y / 2`. -/
lemma Cy_half : Cy / 2 ≤ Cy + σ * a := by
  have h0 := H.a0; have h1 := H.Cy0
  rcases H.hσ with h' | h'
  · rw [h']; linarith
  rw [h']
  have h2 := H.Cy_neg h'; have h3 := H.w_s h'; have h4 := H.s1; have h5 := H.del0; have h6 := H.h1
  have h7 := H.g0
  have h8 : 0 ≤ 4 * h * a * del := by positivity
  have h9 : 0 ≤ 2 * h * (1 - 2 * A * a) := by positivity
  suffices 2 * a ≤ Cy by linarith
  rcases H.hc₂ with ⟨hw, -⟩ | ⟨hw, hQ, -⟩
  · have : 3 ≤ s * (2 * w - s) := by nlinarith
    nlinarith
  · -- `w = 1`: `s = 1`, `h = x`, and `2hg ≥ a_*`
    have hs : s = 1 := by linarith
    have hc := H.hc; rw [h', hQ] at hc
    have het := H.het; rw [hw, hQ, sub_self, mul_zero] at het
    have he : 1 ≤ e := by linarith [H.s_eq]
    have hg := H.g_eq
    have hR : 0 < R ^ 2 := pow_pos (by linarith [H.RA, H.A2]) 2
    have : a ≤ 2 * h * (1 - 2 * A * a) := by
      have h10 : a * R ^ 2 ≤ 2 * h * (1 - 2 * A * a) * R ^ 2 := by
        have : 2 * h * (1 - 2 * A * a) * R ^ 2 = 2 * h * e ^ 2 := by rw [← hg]; ring
        rw [this, H.ha]
        have h11 : h * 1 ≤ h * e ^ 2 := by gcongr; nlinarith
        linarith
      exact le_of_mul_le_mul_right h10 hR
    rw [hs, hw] at h2; linarith

/-- `Y₂ ≥ V`, except for `0 < w - Q < w/(w² - 1)`, `w ≥ 2`, where the loss is at most `1/w³`. -/
lemma Y₂_V : V ≤ Y₂ ∨ (2 ≤ w ∧ Q < w ∧ (w - Q) * (w ^ 2 - 1) < w ∧ V ≤ Y₂ + 1 / w ^ 3 ∧ 0 ≤ Y₂ + 1 / w ^ 3) := by
  have hq := H.hq; have hq0 := H.q0
  rcases H.hc₂ with ⟨hw, hc⟩ | ⟨hw, hQ, hc⟩
  swap
  · left; rw [H.hV, H.hY₂, H.hY, hw, hQ]; norm_num; exact hc
  have hw0 : 0 < w := by linarith
  have hw1 : 0 < w ^ 2 - 1 := by nlinarith
  -- `Y₂ - V` in the variable `v = w - Q`
  have key : (Y₂ - V) * w * (w ^ 2 - 1) = (Q - w) ^ 2 * (2 + 2 * q) * (w ^ 2 - 1) + q ^ 2 * (Q - w) * w * (q + 1) := by
    have h1 : Y₂ * w = (Q - w) * w * ((1 + q) * (1 + q ^ 2)) + c₂ - 4 * (Q - w) * w := by
      rw [H.hY₂, H.hY]; field_simp
    have h2 : V * w = (Q - w) ^ 2 * (1 + q ^ 2) := by rw [H.hV]; field_simp
    have h3 : (Y₂ - V) * w * (w ^ 2 - 1) = (Y₂ * w) * (w ^ 2 - 1) - (V * w) * (w ^ 2 - 1) := by ring
    rw [h3, h1, h2, ← hq]
    linear_combination hc
  by_cases hv : 0 ≤ (Y₂ - V) * w * (w ^ 2 - 1)
  · left
    have : 0 ≤ (Y₂ - V) * (w * (w ^ 2 - 1)) := by linarith
    have := nonneg_of_mul_nonneg_left this (by positivity)
    linarith
  right
  push Not at hv
  have hQw : Q < w := by
    by_contra h; push Not at h
    have : 0 ≤ q ^ 2 * (Q - w) * w * (q + 1) := by have := sub_nonneg.2 h; positivity
    have : 0 ≤ (Q - w) ^ 2 * (2 + 2 * q) * (w ^ 2 - 1) := by positivity
    linarith
  have hq1 : q < 1 := by
    by_contra h; push Not at h; nlinarith
  have hsm : (w - Q) * (w ^ 2 - 1) < w := by
    by_contra h; push Not at h
    have h1 : (Y₂ - V) * w * (w ^ 2 - 1) =
        (w - Q) * (1 + q) * (2 * ((w - Q) * (w ^ 2 - 1)) - q ^ 2 * w) := by rw [key]; ring
    have h2 : 0 ≤ 2 * ((w - Q) * (w ^ 2 - 1)) - q ^ 2 * w := by nlinarith
    have h3 : 0 ≤ w - Q := by linarith
    rw [h1] at hv
    have : 0 ≤ (w - Q) * (1 + q) * (2 * ((w - Q) * (w ^ 2 - 1)) - q ^ 2 * w) := by positivity
    linarith
  have hb : -1 / w ^ 3 ≤ Y₂ - V := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : 0 ≤ ((Y₂ - V) * w ^ 3 + 1) * (w ^ 2 - 1) := by
      have h5 : ((Y₂ - V) * w ^ 3 + 1) * (w ^ 2 - 1) = ((Y₂ - V) * w * (w ^ 2 - 1)) * w ^ 2 + (w ^ 2 - 1) := by ring
      have hvw : Q - w = -(w - Q) := by ring
      have hv0 : 0 < w - Q := by linarith
      rw [h5, key, hvw]
      obtain ⟨v, hv⟩ : ∃ v, w - Q = v := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, w ^ 2 - 1 = k := ⟨_, rfl⟩
      rw [hv] at hv0 ⊢
      rw [hk] at hw1 ⊢
      have hk4 : w ^ 4 ≤ 4 * k ^ 2 := by rw [← hk]; nlinarith [sq_nonneg (w ^ 2 - 2)]
      have hG : -(k / 2) ≤ 2 * v ^ 2 * k * w ^ 2 - v * w ^ 3 := by
        have h6 : 0 ≤ (4 * v * k * w - w ^ 2) ^ 2 := sq_nonneg _
        have h7 : 0 ≤ k * (8 * (2 * v ^ 2 * k * w ^ 2 - v * w ^ 3) + 4 * k) := by nlinarith
        have := nonneg_of_mul_nonneg_right h7 hw1
        linarith
      have h8 : (1 + q) * (2 * v ^ 2 * k * w ^ 2 - v * w ^ 3) ≤
          (1 + q) * (2 * v ^ 2 * k * w ^ 2 - q ^ 2 * (v * w ^ 3)) := by
        have h9 : 0 ≤ v * w ^ 3 := by positivity
        have h10 : q ^ 2 ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_right h10 h9
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    nlinarith [nonneg_of_mul_nonneg_left h4 hw1]
  have hV := H.V0
  have h9 : V ≤ Y₂ + 1 / w ^ 3 := by have : -1 / w ^ 3 = -(1 / w ^ 3) := by ring
                                     linarith
  exact ⟨hw, hQw, hsm, h9, hV.trans h9⟩

/-- The loss in replacing `Y₂` by `V` near `w = Q` is paid by `d_*` and `eδ`. -/
lemma Cy_loss (hw : 2 ≤ w) (hQw : Q < w) (hsm : (w - Q) * (w ^ 2 - 1) < w) :
    (Cy + σ * a) / w ^ 3 ≤ 3 / 2 * ds + 9 / 4 * (e * del) := by
  have h0 := H.a0; have h1 := H.ds_ge; have h2 := H.ds0; have h3 := H.A2; have h4 := H.del0
  have h5 := H.s1; have h6 := H.r1; have h7 := H.aA; have h8 := H.e0; have h9 := H.eA
  have hw3 : 0 < w ^ 3 := by positivity
  have hv : w - Q < 2 / 3 := by
    by_contra h; push Not at h
    have : 3 / 2 * w ≤ w ^ 2 - 1 := by nlinarith
    nlinarith
  suffices h' : Cy + σ * a ≤ 6 * w * ds + 6 * (3 * (e * del)) by
    rw [div_le_iff₀ hw3]
    have h10 : 0 ≤ e * del := by positivity
    have h11 : 4 * w ≤ w ^ 3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ w) (by nlinarith : 0 ≤ w ^ 2 - 4)]
    have h12 := mul_le_mul_of_nonneg_left h11 h2.le
    have h13 : 8 ≤ w ^ 3 := by linarith
    have h14 := mul_le_mul_of_nonneg_left h13 h10
    linarith
  have hc := H.hc; have hr := H.hr; have hs := H.hs; have hxw := H.hxw
  rcases H.hσ with h' | h' <;> rw [h'] at hc hr hs ⊢
  · have hhw : h < w := by linarith [H.c0]
    have has : 2 * a * s ≤ ds := by
      rw [H.ds_eq]; have := H.g0; have := mul_nonneg h0 h4; nlinarith
    have hx : r ≤ 2 * w := by linarith
    have h10 : a * r * s ≤ w * ds := by
      have : a * r * s ≤ a * (2 * w) * s := by gcongr
      nlinarith
    have h11 : h * ds ≤ w * ds := by gcongr
    have h12 : a ≤ w * ds := by nlinarith
    have : 0 ≤ e * del := by positivity
    rw [H.hCy, h']; nlinarith
  · have he : e = s + del - (w - Q) := by have := H.s_eq; have := H.het; rw [h'] at this; linarith
    have h10 : h ≤ A + w := by linarith [H.cA]
    have hA : 0 < A := by linarith
    have hg : (1 - 2 * A * a) * A ^ 2 ≤ e ^ 2 := by
      rw [← H.g_eq]; have := H.RA; have := H.g0; gcongr
    have hg' : (1 - 2 * A * a) * A * A ≤ (2 * del + 2 * w * ds) * A := by
      have h11 : e ^ 2 ≤ 2 * A * del + s ^ 2 := by nlinarith
      have h12 : s ^ 2 ≤ s * (ds * A) := by nlinarith
      have h13 : s * (ds * A) ≤ (2 * w) * (ds * A) := by gcongr; linarith
      nlinarith
    have hg2 := le_of_mul_le_mul_right hg' hA
    have h14 : Cy = h * ds - a * r * s := by rw [H.hCy, h']; ring
    have h15 : h * ds ≤ (A + w) * ds := by gcongr
    have h16 : A * ds - a * r * s = 2 * ((1 - 2 * A * a) * A) + a * (2 * A) * (2 * del) + a * s * (2 * del + s) := by
      have : r = 2 * A - (2 * del + s) := by linarith [H.Ar]
      rw [H.ds_eq, this]; ring
    have h17 : a * (2 * A) * (2 * del) ≤ 1 * (2 * del) := by gcongr
    have h18 : a * s * (2 * del + s) ≤ w * ds := by
      have h19 : a * s * (2 * del + s) ≤ a * s * (ds * A) := by gcongr
      have h20 : a * s * (ds * A) = a * (2 * A) * (s * ds / 2) := by ring
      have h21 : a * (2 * A) * (s * ds / 2) ≤ 1 * (s * ds / 2) := by gcongr
      have h22 : s * ds ≤ 2 * w * ds := by gcongr; linarith
      linarith
    have h23 : del ≤ 3 * (e * del) := by nlinarith
    linarith

/-- **Lemma 7.2.** `2W₀ ≥ 𝓔/4`. -/
theorem quadratic :
    E / 4 ≤ (1 + (1 - 2 * a * r)) * D + (r - a * (r ^ 2 + 1) + s) * X + σ * (s - (r - a * (r ^ 2 + 1))) * Y := by
  rw [H.quad_exact]
  obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts
  have h1 := H.quad_square; have h2 := H.quad_last; have h3 := H.Cy_half; have hCy := H.Cy0
  have hds := H.ds0; have hV := H.V0
  have h4 : 0 ≤ a * (r * s - 1) * X₂ :=
    mul_nonneg (mul_nonneg H.a0 (by nlinarith [H.r1, H.s1])) H.X₂_ge
  have h5 : 8 * ds ≤ ds * M := by nlinarith [H.M8]
  have h6 : e * et ^ 2 / (2 * A) = e * et ^ 2 / A / 2 := by have := H.A2; field_simp
  have hC : 0 ≤ Cy + σ * a := by linarith
  suffices h7 : Cy * max Y₂ 0 / 4 + Cy * V / 4 - (3 / 2 * ds + 9 / 4 * (e * del)) ≤ (Cy + σ * a) * Y₂ by
    rw [hE]; linarith
  rcases H.Y₂_V with h8 | ⟨hw, hQw, hsm, h8, h9⟩
  · rw [max_eq_left (hV.trans h8)]
    have h10 := mul_le_mul_of_nonneg_right h3 (hV.trans h8)
    have h11 := mul_le_mul_of_nonneg_left h8 hCy
    linarith
  · have h10 := H.Cy_loss hw hQw hsm
    have h11 : (Cy + σ * a) * (Y₂ + 1 / w ^ 3) = (Cy + σ * a) * Y₂ + (Cy + σ * a) / w ^ 3 := by ring
    have h12 := mul_le_mul_of_nonneg_right h3 h9
    have h13 := mul_le_mul_of_nonneg_left h8 hCy
    have h14 : max Y₂ 0 ≤ Y₂ + 1 / w ^ 3 := max_le (by have : 0 ≤ 1 / w ^ 3 := by positivity
                                                       linarith) h9
    have h15 := mul_le_mul_of_nonneg_left h14 hCy
    linarith

end UniformGap.MidSite
