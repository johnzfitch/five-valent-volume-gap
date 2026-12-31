/-
"A Uniform Volume Gap at Equal Weights", Section 8.2, the negative sign `σ = -1`: the loss of the cubic correction, and
Lemma 8.2 below the stopping point. The paper goes through `G₀`, equation (out-Gminus); here the loss
`f(z)² - b²` is compared with `b²` and `X` directly through equation (out-zero).
-/
import UniformGap.OuterNeg

namespace UniformGap
namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R T S L f g κ u W₂ m : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
variable (K : OutStop h Q σ P t T S L f g)
variable (B : OutBelow L t κ u)
include H K

/-- `S - t ≤ g(t)` for `t ≤ T`, `σ = -1`. -/
lemma St_le_g (hs : σ = -1) (htT : t ≤ T) : S - t ≤ g := by
  have h1 := H.g_eq K; have h2 := K.hS hs; have h3 := K.hQ; have h4 := H.u0
  rw [hs] at h1 h3 h4
  have e : (g - (S - t)) * (h + -1 * t) = (T - t) * (h - S) := by
    have : (g - (S - t)) * (h + -1 * t) = g * (h + -1 * t) - (S - t) * (h + -1 * t) := by ring
    rw [this, h1, h3]; ring
  have : 0 ≤ (T - t) * (h - S) := mul_nonneg (by linarith) (by linarith)
  by_contra h5; push Not at h5; nlinarith

/-- `(f - g) t (h - t) = h (T - t)(S - t)`. -/
lemma fg_eq (hs : σ = -1) : (f - g) * (t * (h - t)) = h * ((T - t) * (S - t)) := by
  have := H.gf K; rw [hs] at this; linear_combination -this

include B

omit H in
lemma _root_.UniformGap.OutStop.T_sub : T - t ≤ 2 * (L - t) := by
  rcases le_or_gt T (P / 100) with h | h
  · have := (K.small h).1; have := K.T0; linarith [B.tL]
  · have := (K.big h).1; linarith [B.tL]

/-- The loss if `t ≤ 12 (h - t)`. -/
lemma loss_neg₁ (hs : σ = -1) (htT : t ≤ T) (ht12 : t ≤ 12 * (h - t)) (he : 0 < fz - b) :
    (u ^ 2 + κ ^ 2) * (fz ^ 2 - b ^ 2) ≤ 2 * (1 - u) * (728 * b ^ 2) := by
  have h1 := H.fg_eq K hs; have h2 := H.St_le_g K hs htT; have h3 := H.g_le_b K; have h4 := H.fz_le_f K
  have h5 := K.T_sub B; have ht := H.t1; have hv := H.v1; have hu0 := B.u0 H.t1; have hu1 := B.u1 H.t1
  have hb := H.b1; have hL := B.L1 H.t1; have htL := B.tL; have huκ := H.uκ B; have hh := H.h1
  have hSt : 0 ≤ S - t := by linarith [K.PS, K.TP]
  have hω : 0 < L - t := by linarith
  obtain ⟨e, hed⟩ : ∃ e, e = fz - b := ⟨_, rfl⟩
  rw [← hed] at he
  have he1 : e ≤ f - g := by linarith
  have hht : 0 < h - t := by linarith
  -- `e t ≤ 26 ω b`
  have h6 : e * t ≤ 26 * (L - t) * b := by
    have a1 : e * (t * (h - t)) ≤ h * ((T - t) * (S - t)) := by
      rw [← h1]; exact mul_le_mul_of_nonneg_right he1 (by positivity)
    have a2 : (T - t) * (S - t) ≤ 2 * (L - t) * b := mul_le_mul h5 (by linarith) hSt (by linarith)
    have a3 : h * ((T - t) * (S - t)) ≤ 13 * (h - t) * (2 * (L - t) * b) :=
      mul_le_mul (by linarith) a2 (mul_nonneg (by linarith) hSt) (by linarith)
    have : e * t * (h - t) ≤ 26 * (L - t) * b * (h - t) := by linarith
    exact le_of_mul_le_mul_right this hht
  -- `u e ≤ 13 (1 - u) 2 b`
  have h7 : u * e ≤ 26 * (1 - u) * b := by
    have hκ := B.κ0 H.t1
    have : 2 * κ * (e * t) ≤ 2 * κ * (26 * (L - t) * b) := mul_le_mul_of_nonneg_left h6 (by linarith)
    rw [B.one_sub]
    have e1 : u * e = 2 * κ * (e * t) := by rw [B.hu]; ring
    rw [e1]; linarith
  have h8 : fz ^ 2 - b ^ 2 = e * (2 * b + e) := by rw [hed]; ring
  have h9 : 0 ≤ e * (2 * b + e) := by positivity
  have h1u : 0 < 1 - u := by linarith
  rw [h8]
  calc (u ^ 2 + κ ^ 2) * (e * (2 * b + e)) ≤ 2 * u ^ 2 * (e * (2 * b + e)) := by gcongr
    _ = 2 * ((u * e) * (2 * (u * b) + u * e)) := by ring
    _ ≤ 2 * ((26 * (1 - u) * b) * (2 * (1 * b) + 26 * (1 - 0) * b)) := by
        have hue : u * e ≤ 26 * (1 - 0) * b := h7.trans (by gcongr)
        gcongr
    _ = 2 * (1 - u) * (728 * b ^ 2) := by ring

/-- The facts of the corner `t > 12 (h - t)`. -/
lemma corner_facts (hs : σ = -1) (ht12 : 12 * (h - t) < t) :
    L - t + 1 < h - t ∧ 18 ≤ t ∧ 12 * L ≤ 13 * t ∧ P / 100 < T ∨ T < t := by
  rcases lt_or_ge T t with h' | h'
  · exact Or.inr h'
  left
  have hc := H.hc; have hA := H.cA; have hQ := H.Q1; have hP := H.hP; have hLA := K.LA
  rw [hs] at hc
  have h1 : L - t + 1 < h - t := by linarith
  have h2 := B.tL
  refine ⟨h1, by linarith, by linarith, ?_⟩
  by_contra h3; push Not at h3
  linarith [H.tP K, H.P1]

/-- `f(t) - g(t) ≤ (13/12)² (T - t)` in the corner. -/
lemma fg_corner (hs : σ = -1) (htT : t ≤ T) (ht12 : 12 * (h - t) < t) (hL : 12 * L ≤ 13 * t)
    (h1 : L - t + 1 < h - t) (hT : P / 100 < T) : f - g ≤ 1.1737 * (T - t) := by
  have h2 := H.fg_eq K hs; have h3 := K.hS hs; have h4 := K.TS; have ht := H.t1
  have hP : 12 * P ≤ 13 * t := by
    have hc := H.hc; have hA := H.cA; have hQ := H.Q1; have hP := H.hP
    rw [hs] at hc; linarith
  have hht : 0 < h - t := by linarith [B.tL]
  have h5 : h * (S - t) * t ≤ P ^ 2 * (h - t) := by
    have : P ^ 2 * (h - t) - h * (S - t) * t = (T - t) * S * (h - t) + t ^ 2 * (h - S) := by rw [← h4]; ring
    have h6 : 0 ≤ (T - t) * S * (h - t) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith [K.PS, H.P1])) hht.le
    have h7 : 0 ≤ t ^ 2 * (h - S) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have h6 : P ^ 2 ≤ 1.1737 * t ^ 2 := by
    have : (12 * P) ^ 2 ≤ (13 * t) ^ 2 := pow_le_pow_left₀ (by linarith [H.P1]) hP 2
    nlinarith
  have h7 : (f - g) * (t ^ 2 * (h - t)) ≤ 1.1737 * (T - t) * (t ^ 2 * (h - t)) := by
    calc (f - g) * (t ^ 2 * (h - t)) = (T - t) * (h * (S - t) * t) := by linear_combination t * h2
      _ ≤ (T - t) * (P ^ 2 * (h - t)) := mul_le_mul_of_nonneg_left h5 (by linarith)
      _ ≤ (T - t) * (1.1737 * t ^ 2 * (h - t)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right h7 (by positivity)

/-- The loss in the corner if `γ ≥ t/12`. -/
lemma loss_neg₂ (hs : σ = -1) (htT : t ≤ T) (ht12 : 12 * (h - t) < t) (he : 0 < fz - b)
    (hL : 12 * L ≤ 13 * t) (h1 : L - t + 1 < h - t) (hT : P / 100 < T)
    (hm : m * (L - t) = v) (hγ : t / 12 ≤ t - L * m) :
    (u ^ 2 + κ ^ 2) * (fz ^ 2 - b ^ 2) ≤ 2 * (1 - u) * (800 * (max 0 (t - L * m) / w * b ^ 2)) := by
  have h2 := H.fg_eq K hs; have h2' := H.St_le_g K hs htT; have h3 := H.g_le_b K; have h4 := H.fz_le_f K
  have h5 := K.T_sub B; have ht := H.t1; have hv := H.v1; have hu0 := B.u0 H.t1; have hu1 := B.u1 H.t1
  have hb := H.b1; have htL := B.tL; have huκ := H.uκ B; have hh := H.h1; have hw2 := H.w2
  have h6 := H.fg_corner K B hs htT ht12 hL h1 hT
  have hSt : 0 ≤ S - t := by linarith [K.PS, K.TP]
  have hht : 0 < h - t := by linarith
  have hω : 0 < L - t := by linarith
  rw [max_eq_right (by linarith)]
  have hvω : v < L - t := by
    have hm1 : m < 1 := by
      by_contra h; push Not at h
      linarith [le_mul_of_one_le_right (by linarith : 0 ≤ L) h]
    rw [← hm]; exact mul_lt_of_lt_one_left hω hm1
  have hw : w ≤ 2 * (h - t) := by have := H.hw; rw [hs] at this; linarith
  have hωb : L - t ≤ b := by
    linarith [H.et_le_b, H.et_eq, H.cA, K.LA, H.hP]
  obtain ⟨e, hed⟩ : ∃ e, e = fz - b := ⟨_, rfl⟩
  rw [← hed] at he
  have he1 : e ≤ f - g := by linarith
  have he2 : e ≤ 3 * b := by linarith
  have h7 : e * (h - t) ≤ 13 / 6 * (L - t) * b := by
    have a2 : (T - t) * (S - t) ≤ 2 * (L - t) * b := mul_le_mul h5 (by linarith) hSt (by linarith)
    have a3 : h * ((T - t) * (S - t)) ≤ 13 / 12 * t * (2 * (L - t) * b) :=
      mul_le_mul (by linarith) a2 (mul_nonneg (by linarith) hSt) (by linarith)
    have a1 : e * (t * (h - t)) ≤ h * ((T - t) * (S - t)) := by
      rw [← h2]; exact mul_le_mul_of_nonneg_right he1 (by positivity)
    have : e * (h - t) * t ≤ 13 / 6 * (L - t) * b * t := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
  have h8 : fz ^ 2 - b ^ 2 = e * (2 * b + e) := by rw [hed]; ring
  have h9 : e * w ≤ 13 / 3 * (L - t) * b := by
    linarith [mul_le_mul_of_nonneg_left hw he.le]
  have hu2 : u ^ 2 ≤ u := by rw [sq]; exact mul_le_of_le_one_left hu0.le hu1.le
  have hκ := B.κ0 H.t1
  rw [h8]
  have h10 : (u ^ 2 + κ ^ 2) * (e * (2 * b + e)) * w ≤ 2 * u * (13 / 3 * (L - t) * b * (5 * b)) := by
    calc (u ^ 2 + κ ^ 2) * (e * (2 * b + e)) * w = (u ^ 2 + κ ^ 2) * ((e * w) * (2 * b + e)) := by ring
      _ ≤ 2 * u * (13 / 3 * (L - t) * b * (5 * b)) := by
        gcongr
        · linarith
        · linarith
  have h11 : 2 * u * (13 / 3 * (L - t) * b * (5 * b)) ≤ 2 * (1 - u) * (800 * ((t - L * m) * b ^ 2)) := by
    have : 2 * (1 - u) * (800 * (t / 12 * b ^ 2)) ≤ 2 * (1 - u) * (800 * ((t - L * m) * b ^ 2)) := by
      have : 0 ≤ 1 - u := by linarith
      gcongr
    refine le_trans ?_ this
    rw [B.one_sub]; nth_rewrite 1 [B.hu]
    have : 0 ≤ κ * t * (L - t) * b ^ 2 := by positivity
    linarith
  have e2 : 2 * (1 - u) * (800 * ((t - L * m) / w * b ^ 2)) =
      2 * (1 - u) * (800 * ((t - L * m) * b ^ 2)) / w := by ring
  rw [e2, le_div_iff₀ (by linarith)]
  exact h10.trans h11

/-- The loss in the corner if `γ < t/12`: the explicit `X` term covers it. -/
lemma loss_neg₃ (hs : σ = -1) (htT : t ≤ T) (ht12 : 12 * (h - t) < t) (he : 0 < fz - b)
    (hL : 12 * L ≤ 13 * t) (ht18 : 18 ≤ t) (h1 : L - t + 1 < h - t) (hT : P / 100 < T)
    (hm : m * (L - t) = v) (hγ : t - L * m < t / 12) :
    (u ^ 2 + κ ^ 2) * (X / z + (fz ^ 2 - b ^ 2)) ≤ (2 * u * v - κ * (1 - 2 * u)) * X := by
  have h3 := H.g_le_b K; have h4 := H.fz_le_f K; have h5 := (K.big hT).1
  have hv := H.v1; have hu0 := B.u0 H.t1; have hu1 := B.u1 H.t1
  have hb := H.b1; have htL := B.tL; have hκ := B.κ0 H.t1
  have h6 := H.fg_corner K B hs htT ht12 hL h1 hT
  have hω : 0 < L - t := by linarith
  have hL0 : 0 < L := by linarith
  have hm1 : 11 / 13 < m := by
    by_contra h; push Not at h
    have : L * m ≤ L * (11 / 13) := by gcongr
    linarith
  have hvω : 11 / 13 * (L - t) ≤ v := by rw [← hm]; gcongr
  have he2 : fz - b ≤ 0.79 := by linarith
  have hX := H.two_fz; have hX0 := H.X0
  have h7 : fz ^ 2 - b ^ 2 ≤ 0.79 * X := by
    have : (fz - b) * (fz + b) ≤ 0.79 * X := mul_le_mul he2 (by linarith) (by linarith) (by norm_num)
    linarith
  have hu12 : 1 / 2 ≤ u := by
    have := B.hu; have hk := B.κL
    have : κ * (12 * L) ≤ κ * (13 * t) := by gcongr
    linarith
  have hκu : κ ≤ u / 36 := by
    rw [B.hu]; have : κ * 18 ≤ κ * t := by gcongr
    linarith
  have h8 : u ^ 2 + κ ^ 2 ≤ 1.001 * u := by
    have : κ ^ 2 ≤ (u / 36) ^ 2 := pow_le_pow_left₀ hκ.le hκu 2
    have : u ^ 2 ≤ u := by nlinarith
    linarith
  have h9 : X / z ≤ X / 18 := by gcongr; linarith [H.tz]
  have h10 : X / z + (fz ^ 2 - b ^ 2) ≤ 0.9 * X := by linarith
  have h11 : u ≤ 2 * u * v - κ * (1 - 2 * u) := by nlinarith [mul_nonneg hκ.le (by linarith : 0 ≤ 2 * u - 1)]
  calc (u ^ 2 + κ ^ 2) * (X / z + (fz ^ 2 - b ^ 2)) ≤ (u ^ 2 + κ ^ 2) * (0.9 * X) := by gcongr
    _ ≤ 1.001 * u * (0.9 * X) := by gcongr
    _ ≤ u * X := by have : 0 ≤ u * X := by positivity
                    linarith
    _ ≤ _ := by gcongr

/-- **Lemma 8.2 below the stopping point, `σ = -1`.** -/
theorem below_neg (hs : σ = -1) {Wt : ℝ}
    (hW : 2 * Wt = (1 - u / 2048) * W₂ + (u ^ 2 + κ ^ 2) / 2048 * D +
        ((2 * u * v - κ * (1 - 2 * u)) * X + (2 * u * v + κ * (1 - 2 * u)) * Y) / 2048)
    (h0 : W₂ = 2 * (1 - u) * (M + X₂ / 2 + 2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2) + σ * h * Y) +
      (2 * u * v - κ) * X + (2 * u * v + κ) * Y) :
    2 * (1 - u) * M / 3 + u ^ 2 * M / 2200 + (2 * (1 - u) / 3 + u * v) * X₂ +
      2 * (1 - u) * b ^ 2 / 20 ≤ 2 * Wt := by
  have htL := B.tL
  obtain ⟨m, hm⟩ : ∃ m, m * (L - t) = v := ⟨v / (L - t), by
    have : L - t ≠ 0 := by linarith
    field_simp⟩
  have h1 := H.minus_quad K B hs hm h0
  have hu0 := B.u0 H.t1; have hu1 := B.u1 H.t1; have hκ := B.κ0 H.t1
  have hM := H.M8; have hX := H.X₂0; have hv := H.v1; have hw := H.w2
  obtain ⟨N, hN⟩ : ∃ N, N = max 0 (t - L * m) / w * b ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN] at h1
  have hd : 0 ≤ 2 * (1 - u) := by linarith
  have huv : 0 ≤ u * v := by positivity
  have p1 : 0 ≤ 2 * (1 - u) * M := by positivity
  have p2 : 0 ≤ 2 * (1 - u) * X₂ := by positivity
  have p3 : 0 ≤ u * v * X₂ := by positivity
  have p4 : 0 ≤ 2 * (1 - u) * b ^ 2 := by positivity
  have p5 : 0 ≤ 2 * (1 - u) * N := by positivity
  have p6 : 0 ≤ u ^ 2 * M := by positivity
  have hW2 : 0 ≤ W₂ := by
    refine le_trans ?_ h1
    have : 0 ≤ M / 2 + X₂ / 2 + b ^ 2 / 2 + 2 / 3 * N := by positivity
    positivity
  have hMu : u ^ 2 * M * (23 / 24) ≤ (u ^ 2 + κ ^ 2) * (M - 1 / 3) := by
    linarith [mul_nonneg (sq_nonneg u) (by linarith : 0 ≤ M - 8),
      mul_nonneg (sq_nonneg κ) (by linarith : 0 ≤ M - 1 / 3)]
  have hk : 0 ≤ u ^ 2 + κ ^ 2 := by positivity
  have main : (u ^ 2 + κ ^ 2) * (fz ^ 2 - b ^ 2) ≤ 2 * (1 - u) * (728 * b ^ 2 + 800 * N) →
      2 * (1 - u) * M / 3 + u ^ 2 * M / 2200 + (2 * (1 - u) / 3 + u * v) * X₂ +
      2 * (1 - u) * b ^ 2 / 20 ≤ 2 * Wt := by
    intro hl
    have hred := H.reduce B hW hW2
    linarith
  rcases le_or_gt (fz - b) 0 with he | he
  · refine main ?_
    have : fz ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ H.fz0 (by linarith) 2
    linarith [mul_nonneg hk (sub_nonneg.2 this)]
  have htT : t ≤ T := by
    by_contra h; push Not at h
    linarith [H.f_le_g K h.le, H.g_le_b K, H.fz_le_f K]
  rcases le_or_gt t (12 * (h - t)) with h12 | h12
  · refine main ((H.loss_neg₁ K B hs htT h12 he).trans ?_)
    linarith
  rcases H.corner_facts K B hs h12 with ⟨c1, c2, c3, c4⟩ | h'
  swap
  · linarith
  rcases le_or_gt (t / 12) (t - L * m) with hγ | hγ
  · refine main ((H.loss_neg₂ K B hs htT h12 he c3 c1 c4 hm hγ).trans ?_)
    rw [← hN]; linarith
  · have h2 := H.loss_neg₃ K B hs htT h12 he c3 c2 c1 c4 hm hγ
    have h3 := mul_le_mul_of_nonneg_left H.D_ge hk
    have h4 := H.uv_κ B; have h7 := H.Y1
    have h8 : 0 ≤ (2 * u * v + κ * (1 - 2 * u)) * Y := mul_nonneg (by nlinarith) (by linarith)
    have h10 : 0 ≤ (1 - u) * W₂ := mul_nonneg (by linarith) hW2
    linarith
end OutSite

end UniformGap
