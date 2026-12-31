/-
"A Uniform Volume Gap at Equal Weights", Section 8.4 (small stopping points): the lower weight for `T ≤ P/100` or
`x < A/500`, `σ = 1`, and the first half of Section 8.6, the weight for `Q > 12(A + h)`, equation (out-bigQ).
-/
import UniformGap.OuterCost

namespace UniformGap
namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R T S L f g bi Wt : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
variable (K : OutStop h Q σ P t T S L f g)
include H K

/-- `g(t)(h + t) = (S - t)(h + t) + (T - t)(h + S)` for `σ = 1`. -/
lemma g_split (hs : σ = 1) : g * (h + t) = (S - t) * (h + t) + (T - t) * (h + S) := by
  have h1 := H.g_eq K; have h2 := K.hQ
  rw [hs] at h1 h2
  linear_combination h1 + h2

/-- `T ≤ P/100` gives `S ≥ 100 P`. -/
lemma S_big (hT : T ≤ P / 100) : 100 * P ≤ S := by
  have h1 := K.TS; have h2 := K.T0; have h3 := H.P1
  by_contra h; push Not at h
  have : T * S ≤ P / 100 * S := by gcongr; linarith [K.PS]
  nlinarith

/-- `g(t) ≥ 0.98 S` for `t ≤ 1.01 T`, `T ≤ P/100`. -/
lemma g_ge_S (hs : σ = 1) (hT : T ≤ P / 100) (ht : t ≤ 101 / 100 * T) : 98 / 100 * S ≤ g := by
  have h1 := H.g_split K hs; have h2 := H.S_big K hT; have h3 := H.tP K; have h4 := H.h1; have h5 := H.t1
  have hP := H.P1; have hT0 := K.T0
  have h6 : (t - T) * (h + S) ≤ 1 / 100 * S * (h + t) := by
    have a1 : (t - T) * (h + S) ≤ t / 100 * (h + S) := by gcongr <;> linarith
    have a2 : t * h ≤ S * h := by gcongr; linarith
    linarith
  have h7 : 98 / 100 * S * (h + t) ≤ g * (h + t) := by
    have : t * (h + t) ≤ 1 / 100 * S * (h + t) := by gcongr; linarith
    linarith
  exact le_of_mul_le_mul_right h7 (by linarith)

variable (W : OutW σ h M t v x T L f g b X Y D X₂ R bi Wt)
include W

/-- The dichotomy behind (out-thin): the quadratic term is available, or `t` is separated from `T`. -/
lemma thin_alt (hs : σ = 1) (hT : T ≤ P / 100 ∨ x < A / 500) :
    (t ≤ L - 1 / 2 ∧ h * R ≤ 2000 * Wt) ∨
      (T ≤ P / 100 ∧ 1005 / 1000 * T ≤ t ∧ g ^ 2 - f ^ 2 ≤ 8400 * Wt) := by
  have hR := H.R0; have hv := H.v1; have hh := H.h1; have hM := H.M8; have hX := H.X₂0
  have hW0 : 0 ≤ Wt := by linarith [W.w1]
  have hhR : 0 ≤ h * R := by positivity
  have hT0 := K.T0; have hx := H.hx; have hP := H.hP
  rcases W.alt with ⟨a1, a2, -, -, a5⟩ | ⟨u, a1, a2, a3, a4, -, -, a7, -, a9, -⟩
  · right
    have hT' : T ≤ P / 100 := by
      rcases hT with h | h
      · exact h
      · linarith [H.x2]
    exact ⟨hT', by linarith [(K.small hT').1], by linarith⟩
  · rcases le_or_gt (1 / 500) (1 - u) with hu | hu
    · left
      refine ⟨a1, ?_⟩
      have h1 := a7 hs
      have h2 : 0 ≤ u * v * R := by positivity
      have h3 : 1 / 500 * (h * R) ≤ (1 - u) * (h * R) := by gcongr
      linarith
    · right
      have hL : 0 < L := by linarith [H.t1]
      have hL250 : 250 ≤ L := by
        by_contra h; push Not at h
        have : (1 - u) * L ≤ 1 / 500 * L := by gcongr
        linarith
      have ht : 499 / 500 * L ≤ t := by
        rw [← a4]; gcongr; linarith
      have hT' : T ≤ P / 100 := by
        rcases hT with h | h
        · exact h
        · by_contra h'; push Not at h'
          linarith [(K.big h').1, (K.big h').2]
      have h1 := (K.small hT').1
      have hTt : 1005 / 1000 * T ≤ t := by linarith
      refine ⟨hT', hTt, ?_⟩
      have h2 := a9 hs (by linarith)
      have h3 : 0 ≤ g ^ 2 - f ^ 2 :=
        sub_nonneg.2 (pow_le_pow_left₀ (H.f0 K) (H.f_le_g K (by linarith)) 2)
      have h4 : (499 / 500) ^ 2 * (g ^ 2 - f ^ 2) ≤ u ^ 2 * (g ^ 2 - f ^ 2) := by gcongr; linarith
      linarith

omit W in
/-- `R(w) (h + t) ≥ g(t)²`. -/
lemma R_ge_g (hs : σ = 1) : g ^ 2 ≤ R * (h + t) := by
  have h1 := H.R_ge_b hs; have h2 := H.g_le_b K; have h3 := H.v1; have h4 := H.hw; have hR := H.R0
  have hg0 : 0 ≤ g := by have := H.g_ge K; linarith [H.cA, H.xA, H.hx]
  rw [hs] at h4
  calc g ^ 2 ≤ b ^ 2 := by gcongr; linarith
    _ ≤ R * w := h1
    _ ≤ _ := by gcongr; linarith

omit W in
/-- `g(t) > 0`. -/
lemma g0 : 0 < g := by have := H.g_ge K; linarith [H.cA, H.xA, H.hx, H.v1]

omit W in
/-- `(g - f)(h + t) ≥ c h S` once `t` is separated from `T`. -/
lemma gf_sep (hs : σ = 1) (hT : T ≤ P / 100) (ht : 1005 / 1000 * T ≤ t) :
    49 / 10000 * (h * S) ≤ (g - f) * (h + t) := by
  have h1 := H.gf K; have h2 := H.S_big K hT; have h3 := H.tP K; have h4 := H.h1; have h5 := H.t1
  have hP := H.P1
  rw [hs, one_mul] at h1
  have h6 : 4975 / 1000000 * t * (99 / 100 * S) ≤ (t - T) * (S - t) := by
    apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h7 : h * (4975 / 1000000 * t * (99 / 100 * S)) ≤ h * ((t - T) * (S - t)) := by gcongr
  have h8 : 49 / 10000 * (h * S) * t ≤ (g - f) * (h + t) * t := by
    have hS0 : 0 ≤ S := by linarith
    have : 0 ≤ h * S * t := by positivity
    linarith
  exact le_of_mul_le_mul_right h8 (by linarith)

/-- Equations (out-thin) and (out-separated) in one: `W ≥ h S g(t) / (2·10⁶ (h + t))`. -/
theorem thin (hs : σ = 1) (hT : T ≤ P / 100) : h * S * g ≤ 2000000 * (h + t) * Wt := by
  have hg0 := H.g0 K; have hS := H.S_big K hT; have hP := H.P1; have hh := H.h1; have ht := H.t1
  have hy : 0 < h + t := by linarith
  have hS0 : 0 ≤ S := by linarith
  rcases H.thin_alt K W hs (Or.inl hT) with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
  · have h3 := H.g_ge_S K hs hT (by linarith [(K.small hT).2])
    have h4 := H.R_ge_g K hs
    calc h * S * g ≤ h * (100 / 98 * g) * g := by gcongr; linarith
      _ = 100 / 98 * h * g ^ 2 := by ring
      _ ≤ 100 / 98 * h * (R * (h + t)) := by gcongr
      _ = 100 / 98 * (h + t) * (h * R) := by ring
      _ ≤ 100 / 98 * (h + t) * (2000 * Wt) := by gcongr
      _ ≤ _ := by
        have hW0 : 0 ≤ Wt := by linarith [W.w1, H.M8, H.X₂0]
        have : 0 ≤ (h + t) * Wt := by positivity
        linarith
  · have h3 := H.gf_sep K hs hT h1
    have hf := H.f0 K
    have h4 : (g - f) * g ≤ g ^ 2 - f ^ 2 := by
      have := H.f_le_g K (by linarith [K.T0])
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right h3 hg0.le
    have h6 := mul_le_mul_of_nonneg_left (h4.trans h2) hy.le
    have hW0 : 0 ≤ Wt := by linarith [W.w1, H.M8, H.X₂0]
    linarith [mul_nonneg hy.le hW0]

/-- The weight for small `x`: `W ≥ h A⁴ / (10⁷ (h + x)³)`. -/
theorem small_x (hs : σ = 1) (hx : x < A / 500) : h * A ^ 4 ≤ 10000000 * (h + x) ^ 3 * Wt := by
  have hh := H.h1; have ht := H.t1; have hv := H.v1; have hxt := H.hx; have hw2 := H.w2; have hP := H.hP
  have hx2 := H.x2; have hR := H.R0
  have hW0 : 0 ≤ Wt := by linarith [W.w1, H.M8, H.X₂0]
  have hwx : w ≤ h + x := by have h1 := H.hw; rw [hs] at h1; linarith
  have hy3 : 0 ≤ (h + x) ^ 3 * Wt := by positivity
  rcases H.thin_alt K W hs (Or.inr hx) with ⟨-, h2⟩ | ⟨hT, h1, h2⟩
  · have h3 := (H.R_low hs).2; have h4 := H.Q_gt hs
    have hAQ : A ≤ Q := by linarith
    have hQ0 : 0 ≤ Q := by linarith
    have hetA : A / 2 ≤ et := by linarith [H.et_gt, H.v1, H.hdel]
    have hA0 : 0 ≤ A := by linarith
    have h5 : (A * (A / 2)) ^ 2 ≤ (Q * et) ^ 2 := by gcongr
    have h6 : R * w ^ 3 ≤ R * (h + x) ^ 3 := by gcongr
    have h7 : A ^ 4 ≤ 4 * (R * (h + x) ^ 3) := by linarith
    calc h * A ^ 4 ≤ h * (4 * (R * (h + x) ^ 3)) := by gcongr
      _ = 4 * (h + x) ^ 3 * (h * R) := by ring
      _ ≤ 4 * (h + x) ^ 3 * (2000 * Wt) := by gcongr
      _ ≤ _ := by linarith
  · have h3 := H.thin K W hs hT
    have hfg := H.f_le_g K (by linarith [K.T0]); have hf := H.f_eq K
    have hTS := K.TS; have hT0 := K.T0; have hP1 := H.P1; have hg0 := H.g0 K
    have hS0 : 0 ≤ S := by linarith [K.PS]
    -- `S x ≥ P²`, `g x ≥ 0.99 P²`
    have a1 : P ^ 2 ≤ S * x := by
      rw [← hTS, mul_comm T S]; gcongr; linarith
    have a2 : 99 / 100 * P ^ 2 ≤ g * x := by
      have b1 : g * t ≤ g * x := by gcongr; linarith
      have b2 : f * t ≤ g * t := by gcongr
      have b3 : t ^ 2 ≤ (P / 10) ^ 2 := by gcongr; linarith
      linarith
    have a3 : 99 / 100 * P ^ 4 ≤ S * g * x ^ 2 := by
      have : P ^ 2 * (99 / 100 * P ^ 2) ≤ S * x * (g * x) := mul_le_mul a1 a2 (by positivity) (by positivity)
      linarith
    have a4 : A ^ 4 ≤ 2 * P ^ 4 := by
      have : A ^ 4 ≤ (11 / 10 * P) ^ 4 := by gcongr <;> linarith
      have : 0 ≤ P ^ 4 := by positivity
      linarith
    have a5 : h * A ^ 4 ≤ 3 * (h * S * g) * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith [(by positivity : 0 ≤ P ^ 4)] : A ^ 4 ≤ 3 * (S * g * x ^ 2)) (by linarith : 0 ≤ h)
      linarith
    calc h * A ^ 4 ≤ 3 * (h * S * g) * x ^ 2 := a5
      _ ≤ 3 * (2000000 * (h + t) * Wt) * x ^ 2 := by gcongr
      _ ≤ 3 * (2000000 * (h + x) * Wt) * (h + x) ^ 2 := by gcongr <;> linarith
      _ = 6000000 * ((h + x) ^ 3 * Wt) := by ring
      _ ≤ _ := by linarith

/-- Equation (out-bigQ). -/
theorem big_Q (hs : σ = 1) (hQ : 12 * (A + h) < Q) : Q ^ 4 ≤ 2200000 * (h + x) ^ 2 * Wt := by
  have hh := H.h1; have ht := H.t1; have hv := H.v1; have hxt := H.hx; have hP := H.hP; have hxA := H.xA
  have hW0 : 0 ≤ Wt := by linarith [W.w1, H.M8, H.X₂0]
  have hg := H.g_eq K; have hQ2 := K.hQ; have hTS := K.TS; have hT0 := K.T0; have hTP := K.TP
  rw [hs] at hg hQ2
  simp only [one_mul] at hg hQ2
  have hP1 := H.P1
  have b1 : (A + h) ^ 2 ≤ (Q / 12) ^ 2 := by gcongr <;> linarith
  have b2 : 98 / 100 * Q ^ 2 ≤ h * S := by
    have c1 : h * (h + T) ≤ (A + h) * (A + h) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have c2 : P ^ 2 ≤ (A + h) ^ 2 := by gcongr; linarith
    linarith [sq_nonneg Q]
  have hT : T ≤ P / 100 := by
    by_contra h'; push Not at h'
    have hS0 : 0 < S := by linarith [K.PS]
    have c1 : S ≤ 100 * P := by
      by_contra h''; push Not at h''
      have : P / 100 * S < T * S := by gcongr
      nlinarith
    have c2 : h * S ≤ h * (100 * P) := by gcongr
    have c3 : 4 * (h * P) ≤ (A + h) ^ 2 := by nlinarith [sq_nonneg (A - h)]
    have : 0 ≤ h * P := by positivity
    nlinarith
  have h3 := H.thin K W hs hT
  have b3 : 98 / 100 * Q ^ 2 ≤ g * (h + t) := by
    have : (h + t) ^ 2 ≤ (A + h) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith [sq_nonneg Q]
  have hy : 0 < h + t := by linarith
  have b4 : 98 / 100 * Q ^ 2 * (98 / 100 * Q ^ 2) ≤ h * S * (g * (h + t)) :=
    mul_le_mul b2 b3 (by positivity) (le_trans (by positivity) b2)
  have b5 := mul_le_mul_of_nonneg_right h3 hy.le
  have b6 : (h + t) ^ 2 * Wt ≤ (h + x) ^ 2 * Wt := by gcongr; linarith
  linarith [mul_nonneg (sq_nonneg (h + x)) hW0]
end OutSite

end UniformGap
