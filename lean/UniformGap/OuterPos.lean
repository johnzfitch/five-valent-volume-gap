/-
"A Uniform Volume Gap at Equal Weights", Section 8.2, the lower weight below the stopping point for the positive sign
`σ = 1`, that is `Q > h + A`.
-/
import UniformGap.OuterQuad

namespace UniformGap

/-- The function `R(y) = Q⁴/y³ + 3y - 4Q` decreases for `y ≤ Q`. -/
lemma R_anti {Q w y : ℝ} (hw : 0 < w) (h1 : w ≤ y) (h2 : y ≤ Q) :
    Q ^ 4 / y ^ 3 + 3 * y ≤ Q ^ 4 / w ^ 3 + 3 * w := by
  have hy : 0 < y := by linarith
  have hQ : 0 < Q := by linarith
  have e : Q ^ 4 / w ^ 3 + 3 * w - (Q ^ 4 / y ^ 3 + 3 * y) =
      (y - w) * (Q ^ 4 * (y ^ 2 + y * w + w ^ 2) - 3 * (w ^ 3 * y ^ 3)) / (w ^ 3 * y ^ 3) := by
    field_simp; ring
  have hwQ : w ≤ Q := h1.trans h2
  have a1 : w ^ 3 * y ≤ Q ^ 3 * Q := by gcongr
  have a2 : w ^ 2 * y ^ 2 ≤ Q ^ 2 * Q ^ 2 := by gcongr
  have a3 : w * y ^ 3 ≤ Q * Q ^ 3 := by gcongr
  have h3 : 0 ≤ Q ^ 4 * (y ^ 2 + y * w + w ^ 2) - 3 * (w ^ 3 * y ^ 3) := by
    nlinarith [mul_le_mul_of_nonneg_right a1 (sq_nonneg y), mul_le_mul_of_nonneg_right a2 (mul_pos hy hw).le,
      mul_le_mul_of_nonneg_right a3 (sq_nonneg w)]
  have : 0 ≤ (y - w) * (Q ^ 4 * (y ^ 2 + y * w + w ^ 2) - 3 * (w ^ 3 * y ^ 3)) / (w ^ 3 * y ^ 3) :=
    div_nonneg (mul_nonneg (by linarith) h3) (by positivity)
  linarith

/-- The algebra behind (out-integral) for `σ = 1`: `t²(f² - g²) ≤ (T² - t²) G₀(t)`. -/
lemma integral_pos {h t T S f g : ℝ} (hh : 0 < h) (ht : 0 < t) (htT : t ≤ T) (hTS : T ≤ S)
    (hf : f * t = T * S - t ^ 2) (hgf : (g - f) * (t * (h + t)) = h * ((t - T) * (S - t))) (_hg : 0 ≤ g) :
    t ^ 2 * (f ^ 2 - g ^ 2) ≤ (T ^ 2 - t ^ 2) * (h * g ^ 2 / (h + t) + 2 * t * (f - g)) := by
  have hy : 0 < h + t := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = t * (f - g) := ⟨_, rfl⟩
  have hEy : E * (h + t) = h * ((T - t) * (S - t)) := by rw [hE]; linarith
  have ha : 0 ≤ T - t := by linarith
  have hb : 0 ≤ S - t := by linarith
  have hE1 : E ≤ (T - t) * (S - t) := by
    by_contra h'; push Not at h'
    nlinarith [mul_pos (sub_pos.2 h') hy, mul_nonneg ha hb]
  have hE0 : 0 ≤ E := by
    by_contra h'; push Not at h'
    nlinarith [mul_nonneg hh.le (mul_nonneg ha hb)]
  have hG : t * g = T * S - t ^ 2 - E := by rw [hE]; linarith
  -- everything over the common factor `(T - t) h / (h + t)`
  have key : 0 ≤ (T + t) * ((T * S - t ^ 2 - E) ^ 2 + 2 * t ^ 2 * ((T - t) * (S - t))) -
      t ^ 2 * (S - t) * (2 * (T * S - t ^ 2) - E) := by
    obtain ⟨a, rfl⟩ : ∃ a, T = t + a := ⟨T - t, by ring⟩
    obtain ⟨d, rfl⟩ : ∃ d, S = t + d := ⟨S - t, by ring⟩
    simp only [add_sub_cancel_left] at *
    obtain ⟨e, rfl⟩ : ∃ e, E = a * d - e := ⟨a * d - E, by ring⟩
    have he : 0 ≤ e := by linarith
    have e1 : (t + a + t) * (((t + a) * (t + d) - t ^ 2 - (a * d - e)) ^ 2 + 2 * t ^ 2 * (a * d)) -
        t ^ 2 * d * (2 * ((t + a) * (t + d) - t ^ 2) - (a * d - e)) =
        t ^ 2 * (2 * t * (a ^ 2 + 3 * a * d) + a * (a ^ 2 + 4 * a * d)) +
          e * (t * (2 * (2 * t + a) * (a + d) - t * d)) + (2 * t + a) * e ^ 2 := by ring
    rw [e1]
    have h2 : 0 ≤ 2 * (2 * t + a) * (a + d) - t * d := by nlinarith [mul_nonneg ha hb, mul_nonneg ht.le ha, mul_nonneg ht.le hb]
    positivity
  have h3 : (T ^ 2 - t ^ 2) * (h * g ^ 2 / (h + t) + 2 * t * (f - g)) - t ^ 2 * (f ^ 2 - g ^ 2) =
      h * (T - t) / (t ^ 2 * (h + t)) * ((T + t) * ((T * S - t ^ 2 - E) ^ 2 + 2 * t ^ 2 * ((T - t) * (S - t))) -
      t ^ 2 * (S - t) * (2 * (T * S - t ^ 2) - E)) := by
    have e2 : 2 * t * (f - g) = 2 * (h * ((T - t) * (S - t))) / (h + t) := by
      rw [eq_div_iff hy.ne']; linear_combination 2 * hEy - 2 * (h + t) * hE
    have e3 : t ^ 2 * (f ^ 2 - g ^ 2) = h * ((T - t) * (S - t)) / (h + t) * (2 * (T * S - t ^ 2) - E) := by
      have : t ^ 2 * (f ^ 2 - g ^ 2) = E * (2 * (T * S - t ^ 2) - E) := by
        rw [hE]; linear_combination (2 * t * (f - g)) * hf
      rw [this, ← hEy]; field_simp
    have e4 : h * g ^ 2 / (h + t) = h * (T * S - t ^ 2 - E) ^ 2 / (t ^ 2 * (h + t)) := by
      rw [← hG]; field_simp
    rw [e2, e3, e4]; field_simp; ring
  have : 0 ≤ h * (T - t) / (t ^ 2 * (h + t)) := by positivity
  linarith [mul_nonneg this key]

namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R T S L f g κ u W₂ : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
variable (K : OutStop h Q σ P t T S L f g)
variable (B : OutBelow L t κ u)
include H B K

/-- Equation (out-plus), before `R(h + t)` is taken out. -/
lemma plus_quad (hs : σ = 1)
    (h0 : W₂ = 2 * (1 - u) * (M + X₂ / 2 + 2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2) + σ * h * Y) +
      (2 * u * v - κ) * X + (2 * u * v + κ) * Y) :
    2 * (1 - u) * (M + X₂ / 2 + 2 * (P ^ 2 - c ^ 2) + h * R) + 4 / 3 * (u * v) * X₂ + 2 * (u * v) * R ≤ W₂ := by
  have h1 : 4 * et + R ≤ Y := by
    rcases H.Y_ge with h | h
    · exact h
    · rw [hs] at h; norm_num at h
  have h2 := H.uv_κ B; have h3 := B.κ0 H.t1; have h4 := B.u1 H.t1; have h5 := B.u0 H.t1
  have h6 := H.X₂0; have h7 := H.R0; have h8 := H.h1; have h9 := H.et_eq; have h10 := H.et_gt
  have h11 := H.v1; have h12 := H.t1
  have a1 : (2 * u * v + κ) * (4 * et + R) ≤ (2 * u * v + κ) * Y :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have a2 : 2 * (1 - u) * (h * (4 * et + R)) ≤ 2 * (1 - u) * (h * Y) := by gcongr
  have a3 : (2 * u * v - κ) * X = (2 * u * v - κ) * (4 * del) + (2 * u * v - κ) * X₂ := by rw [H.X_eq]; ring
  have a4 : 4 / 3 * (u * v) * X₂ ≤ (2 * u * v - κ) * X₂ := mul_le_mul_of_nonneg_right (by linarith) h6
  have a5 : 0 ≤ κ * (et - del) := mul_nonneg h3.le (by linarith)
  have a6 : 0 ≤ κ * R := by positivity
  have hLA : L ≤ A := by linarith [K.LA, H.hP]
  have a7 : 2 * (1 - u) * (8 * (t * v)) ≤ 2 * u * v * (4 * (del + et)) := by
    rw [B.one_sub, B.hu]
    have : 0 ≤ κ * (t * v) * (del + et - 2 * (L - t)) := by
      refine mul_nonneg (by positivity) ?_
      have := H.cA; have := H.hdel; have := H.hx; linarith
    nlinarith
  have a8 : 2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2) + h * (4 * et) = 2 * (A ^ 2 - c ^ 2) - 8 * (t * v) := by
    have e1 := H.hc; have e2 := H.hw; have e3 := H.hx; have e4 := H.het
    rw [hs] at e1 e2 e4; rw [e4, e1, e2, e3]; ring
  have a9 : 2 * (1 - u) * (2 * (P ^ 2 - c ^ 2)) ≤ 2 * (1 - u) * (2 * (A ^ 2 - c ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := H.hP; have := H.P1; nlinarith
  rw [h0, a3, hs]
  have a10 : 2 * (1 - u) * (M + X₂ / 2 + 2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2) + 1 * h * Y) =
      2 * (1 - u) * (M + X₂ / 2) + 2 * (1 - u) * (2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2)) + 2 * (1 - u) * (h * Y) := by
    ring
  have a11 : 2 * (1 - u) * (2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2)) + 2 * (1 - u) * (h * (4 * et)) =
      2 * (1 - u) * (2 * (A ^ 2 - c ^ 2)) - 2 * (1 - u) * (8 * (t * v)) := by
    rw [← mul_add, a8]; ring
  rw [a10]
  linarith

omit B in
/-- `2(P² - c²) + h R(w) = h g²/(h+t) + 2t(f - g) + h(R(w) - R(h+t))`, with the bounds used for it. -/
lemma plus_R (hs : σ = 1) : ∃ R₀ : ℝ, R₀ ≤ R ∧ R₀ * (h + t) ≤ 3 / 2 * g ^ 2 ∧
    2 * (P ^ 2 - c ^ 2) + h * R = h * g ^ 2 / (h + t) + 2 * t * (f - g) + h * (R - R₀) := by
  have h1 := H.g_eq K; have h2 := H.f_eq K; have h3 := H.hc; have hh := H.h1; have ht := H.t1
  have hw := H.hw; have hv := H.v1; have hw2 := H.w2; have hq := H.hq; have hxA := H.xA
  have hcA := H.cA; have hx := H.hx
  rw [hs] at h1 h3 hw
  simp only [one_mul] at h1 h3 hw
  have hy : 0 < h + t := by linarith
  have hyQ : h + t ≤ Q := by linarith
  have hR : R = Q ^ 4 / w ^ 3 + 3 * w - 4 * Q := by
    rcases H.hR with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h, H.het, hs, ← hq]; field_simp; ring
    · rw [hs] at h; norm_num at h
  refine ⟨Q ^ 4 / (h + t) ^ 3 + 3 * (h + t) - 4 * Q, ?_, ?_, ?_⟩
  · rw [hR]; linarith [R_anti (Q := Q) (by linarith : 0 < w) (by linarith : w ≤ h + t) hyQ]
  · have e : (Q ^ 4 / (h + t) ^ 3 + 3 * (h + t) - 4 * Q) * (h + t) =
        (Q ^ 4 + 3 * (h + t) ^ 4 - 4 * Q * (h + t) ^ 3) / (h + t) ^ 2 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have e2 : 3 / 2 * g ^ 2 * (h + t) ^ 2 = 3 / 2 * (Q ^ 2 - (h + t) ^ 2) ^ 2 := by rw [← h1]; ring
    rw [e2]
    obtain ⟨d, hd⟩ : ∃ d, Q = (h + t) + d := ⟨Q - (h + t), by ring⟩
    have hd0 : 0 ≤ d := by linarith
    rw [hd]
    have : 0 ≤ (h + t) * d := mul_nonneg hy.le hd0
    nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg d), mul_nonneg (sq_nonneg d) this, sq_nonneg (d * (h + t))]
  · have e1 : g = Q ^ 2 / (h + t) - (h + t) := by
      rw [eq_sub_iff_add_eq, eq_div_iff hy.ne']; linarith
    have e2 : 2 * t * f = 2 * (P ^ 2 - t ^ 2) := by linarith
    have e3 : 2 * t * (f - g) = 2 * (P ^ 2 - t ^ 2) - 2 * t * g := by rw [← e2]; ring
    rw [e3, h3, e1]; field_simp; ring

/-- `G₀(t) ≥ 0.9 h g(t)²/(h + t)`. -/
lemma G_ge (hs : σ = 1) :
    9 / 10 * (h * g ^ 2 / (h + t)) ≤ h * g ^ 2 / (h + t) + 2 * t * (f - g) := by
  have hh := H.h1; have ht := H.t1
  have hy : 0 < h + t := by linarith
  have hgf := H.gf K
  rw [hs, one_mul] at hgf
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = h * g ^ 2 / (h + t) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  rw [← hρ]
  rcases le_or_gt t T with h' | h'
  · have : 0 ≤ f - g := by
      have : 0 ≤ h * ((T - t) * (S - t)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith [K.PS, H.tP K]))
      by_contra h''; push Not at h''
      nlinarith [mul_pos (neg_pos.2 h'') (mul_pos (by linarith : 0 < t) hy)]
    have : 0 ≤ 2 * t * (f - g) := by positivity
    linarith
  · have hT : T ≤ P / 100 := by
      by_contra h''; push Not at h''
      linarith [(K.big h'').2, B.tL]
    have h2 := (K.small hT).2
    have h3 : t ≤ 101 / 100 * T := by linarith [B.tL]
    have hT0 := K.T0
    have e1 : 2 * t * (g - f) = 2 * h * ((t - T) * (S - t)) / (h + t) := by
      rw [eq_div_iff hy.ne']; linear_combination 2 * hgf
    have e2 : 20 * ((t - T) * (S - t)) ≤ g ^ 2 := by
      have h4 : (t - T) * (S - t) ≤ T / 100 * S :=
        mul_le_mul (by linarith) (by linarith) (by linarith [K.PS, H.tP K]) (by linarith)
      have h5 : P ≤ g := by
        refine le_trans ?_ (H.f_le_g K h'.le)
        have h6 := H.f_eq K
        by_contra h7; push Not at h7
        have h8 : f * t ≤ P * t := by gcongr
        have hP := H.P1
        have h9 : t ≤ P / 50 := by linarith
        have h10 : P * t ≤ P * (P / 50) := by gcongr
        have h11 : t * t ≤ P * (P / 50) := by gcongr; linarith
        nlinarith
      have h12 : P ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by linarith [H.P1]) h5 2
      have h13 : T / 100 * S = P ^ 2 / 100 := by rw [← K.TS]; ring
      rw [h13] at h4
      linarith [sq_nonneg P]
    have e3 : 2 * h * ((t - T) * (S - t)) / (h + t) ≤ ρ / 10 := by
      rw [hρ, div_div, div_le_div_iff₀ hy (by positivity)]
      have := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ h * (h + t))
      linarith
    linarith

/-- The loss of the cubic correction, from (out-integral) and (out-round). -/
lemma loss_pos (hs : σ = 1) (h' : t ≤ T) :
    (u ^ 2 + κ ^ 2) * (f ^ 2 - g ^ 2) ≤ 5 * (2 * (1 - u)) * (h * g ^ 2 / (h + t) + 2 * t * (f - g)) := by
  have hh := H.h1; have ht := H.t1
  have hgf := H.gf K
  rw [hs, one_mul] at hgf
  have hG := H.G_ge K B hs
  have hy : 0 < h + t := by linarith
  have hu1 := B.u1 H.t1; have hκ := B.κ0 H.t1
  have hd : 0 ≤ 2 * (1 - u) := by linarith
  have hk : 0 ≤ u ^ 2 + κ ^ 2 := by positivity
  have hg0 : 0 ≤ g := by have := H.g_ge K; linarith [H.cA, H.xA, H.hx, H.v1]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = h * g ^ 2 / (h + t) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  rw [← hρ] at hG ⊢
  obtain ⟨G, hGd⟩ : ∃ G, G = ρ + 2 * t * (f - g) := ⟨_, rfl⟩
  rw [← hGd] at hG ⊢
  have hTS := K.TP.trans K.PS
  have h2 := integral_pos (by linarith : 0 < h) (by linarith : 0 < t) h' hTS
    (by rw [H.f_eq K, K.TS]) hgf hg0
  rw [← hρ, ← hGd] at h2
  have h3 : u ^ 2 + κ ^ 2 ≤ 8 * κ ^ 2 * t ^ 2 := by have := H.uκ B; have h4 := B.hu; rw [h4] at this ⊢; linarith
  have h3' : u ^ 2 + κ ^ 2 = 4 * κ ^ 2 * (t ^ 2 + 1 / 4) := by rw [B.hu]; ring
  have hG0 : 0 ≤ G := by linarith
  have hL := B.L1 H.t1
  have hTL : T - t ≤ 2 * (L - t) ∧ T ≤ 3 / 2 * L := by
    rcases le_or_gt T (P / 100) with h4 | h4
    · have := (K.small h4).1; have := K.T0; constructor <;> linarith [B.tL]
    · have := (K.big h4).1; constructor <;> linarith [B.tL]
  have h5 : T ^ 2 - t ^ 2 ≤ 5 * L * (L - t) := by
    have : (T - t) * (T + t) ≤ 2 * (L - t) * (5 / 2 * L) :=
      mul_le_mul hTL.1 (by linarith [B.tL]) (by linarith) (by linarith [B.tL])
    nlinarith
  have h6 : t ^ 2 * (f ^ 2 - g ^ 2) ≤ 5 * L * (L - t) * G := h2.trans (mul_le_mul_of_nonneg_right h5 hG0)
  have hfg : 0 ≤ f ^ 2 - g ^ 2 ∨ f ^ 2 - g ^ 2 ≤ 0 := le_total _ _
  rcases hfg with h8 | h8
  · calc (u ^ 2 + κ ^ 2) * (f ^ 2 - g ^ 2) ≤ 8 * κ ^ 2 * t ^ 2 * (f ^ 2 - g ^ 2) := by gcongr
      _ = 8 * κ ^ 2 * (t ^ 2 * (f ^ 2 - g ^ 2)) := by ring
      _ ≤ 8 * κ ^ 2 * (5 * L * (L - t) * G) := by gcongr
      _ = 40 * κ * (κ * L) * (L - t) * G := by ring
      _ = 5 * (2 * (1 - u)) * G := by rw [B.κL, B.one_sub]; ring
  · have := mul_nonneg hk (neg_nonneg.2 h8)
    nlinarith [mul_nonneg hd hG0]

set_option maxHeartbeats 400000 in
/-- **Lemma 8.2 below the stopping point, `σ = 1`.** -/
theorem below_pos (hs : σ = 1) {Wt : ℝ}
    (hW : 2 * Wt = (1 - u / 2048) * W₂ + (u ^ 2 + κ ^ 2) / 2048 * D +
        ((2 * u * v - κ * (1 - 2 * u)) * X + (2 * u * v + κ * (1 - 2 * u)) * Y) / 2048)
    (h0 : W₂ = 2 * (1 - u) * (M + X₂ / 2 + 2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2) + σ * h * Y) +
      (2 * u * v - κ) * X + (2 * u * v + κ) * Y) :
    2 * (1 - u) * M / 3 + u ^ 2 * M / 2200 + (2 * (1 - u) / 3 + u * v) * X₂ + 2 * (1 - u) * (h * R) / 4 +
      u * v * R + (if T ≤ t then u ^ 2 * (g ^ 2 - f ^ 2) / 2048 else 0) ≤ 2 * Wt := by
  have h1 := H.plus_quad K B hs h0
  obtain ⟨R₀, r1, r2, r3⟩ := H.plus_R K hs
  have hh := H.h1; have ht := H.t1; have hv := H.v1; have hM := H.M8; have hX := H.X₂0; have hR := H.R0
  have hu0 := B.u0 H.t1; have hu1 := B.u1 H.t1; have hκ := B.κ0 H.t1
  have hy : 0 < h + t := by linarith
  have hg0 : 0 ≤ g := by have := H.g_ge K; linarith [H.cA, H.xA, H.hx]
  have hf0 := H.f0 K
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = h * g ^ 2 / (h + t) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hRρ : h * R₀ ≤ 3 / 2 * ρ := by
    rw [hρ, ← mul_div_assoc, le_div_iff₀ hy]; nlinarith [mul_le_mul_of_nonneg_left r2 (by linarith : 0 ≤ h)]
  have hgf := H.gf K
  rw [hs, one_mul] at hgf
  have hG := H.G_ge K B hs
  rw [← hρ] at hG
  obtain ⟨G, hGd⟩ : ∃ G, G = ρ + 2 * t * (f - g) := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = 2 * (P ^ 2 - c ^ 2) + h * R := ⟨_, rfl⟩
  rw [← hρ, ← hGd, ← hEd] at r3
  rw [← hGd] at hG
  have hhR : 0 ≤ h * (R - R₀) := mul_nonneg (by linarith) (by linarith)
  have hE1 : 3 / 10 * (h * R) ≤ E := by rw [r3]; linarith
  have hE2 : G ≤ E := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hd : 0 ≤ 2 * (1 - u) := by linarith
  have h1' : 2 * (1 - u) * (M + X₂ / 2 + E) + 4 / 3 * (u * v) * X₂ + 2 * (u * v) * R ≤ W₂ := by
    rw [hEd]; linarith
  have huv : 0 ≤ u * v := by positivity
  have hW2 : 0 ≤ W₂ := by
    have : 0 ≤ 2 * (1 - u) * (M + X₂ / 2 + E) + 4 / 3 * (u * v) * X₂ + 2 * (u * v) * R := by positivity
    linarith
  have hred := H.reduce B hW hW2
  have hb := H.g_le_b K; have hfz := H.fz_le_f K; have hfz0 := H.fz0
  have hdiff : g ^ 2 - f ^ 2 ≤ b ^ 2 - fz ^ 2 :=
    sub_le_sub (pow_le_pow_left₀ hg0 (by linarith) 2) (pow_le_pow_left₀ hfz0 (by linarith) 2)
  -- the loss
  have hloss : (if T ≤ t then u ^ 2 * (g ^ 2 - f ^ 2) else 0) - 5 * (2 * (1 - u)) * E ≤
      (u ^ 2 + κ ^ 2) * (b ^ 2 - fz ^ 2) := by
    have hk : 0 ≤ u ^ 2 + κ ^ 2 := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdiff hk)
    split_ifs with h'
    · have h2 := H.f_le_g K h'
      have : 0 ≤ g ^ 2 - f ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hf0 h2 2)
      linarith [mul_nonneg (sq_nonneg κ) this, mul_nonneg hd hE0]
    · push Not at h'
      have h7 := H.loss_pos K B hs h'.le
      rw [← hρ, ← hGd] at h7
      linarith [mul_le_mul_of_nonneg_left hE2 hd]
  have hMu : u ^ 2 * M * (23 / 24) ≤ (u ^ 2 + κ ^ 2) * (M - 1 / 3) := by
    linarith [mul_nonneg (sq_nonneg u) (by linarith : 0 ≤ M - 8), mul_nonneg (sq_nonneg κ) (by linarith : 0 ≤ M - 1 / 3)]
  have hEd' := mul_le_mul_of_nonneg_left hE1 hd
  have p1 : 0 ≤ 2 * (1 - u) * M := by positivity
  have p2 : 0 ≤ 2 * (1 - u) * X₂ := by positivity
  have p3 : 0 ≤ u * v * X₂ := by positivity
  have p4 : 0 ≤ u * v * R := by positivity
  have p5 : 0 ≤ u ^ 2 * M := by positivity
  have p6 : 0 ≤ 2 * (1 - u) * (h * R) := by positivity
  have hif : (if T ≤ t then u ^ 2 * (g ^ 2 - f ^ 2) / 2048 else 0) =
      (if T ≤ t then u ^ 2 * (g ^ 2 - f ^ 2) else 0) / 2048 := by split_ifs <;> simp
  rw [hif]
  linarith
end OutSite

end UniformGap
