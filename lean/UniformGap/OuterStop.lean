/-
"A Uniform Volume Gap at Equal Weights", Section 8.1: the stopping point `T`, its partner `S = P²/T`, equation (out-zero), and
the rounded stopping point `L`. The numbers `f`, `g` are the values `f(t)`, `g(t)` of the paper.
-/
import UniformGap.OuterSite

namespace UniformGap

/-- The zero `T` of `g - f` in `(0, P)` and `S = P²/T`. -/
lemma exists_stop {h Q P σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hh : 1 ≤ h) (hQ : 1 ≤ Q) (hP : 0 < P)
    (hc : P < σ * (Q - h)) : ∃ T S : ℝ, 0 < T ∧ T ≤ P ∧ P ≤ S ∧ T * S = P ^ 2 ∧
      Q ^ 2 = (h + σ * T) * (h + σ * S) ∧ (σ = -1 → S < h) := by
  obtain ⟨E, hE⟩ : ∃ E, E = σ * (Q ^ 2 - h ^ 2 - P ^ 2) / h := ⟨_, rfl⟩
  have hEh : E * h = σ * (Q ^ 2 - h ^ 2 - P ^ 2) := by rw [hE]; field_simp
  have hE2 : 2 * P < E := by
    have : 2 * P * h < E * h := by
      rw [hEh]
      rcases hσ with hs | hs
      · rw [hs] at hc ⊢; nlinarith
      · rw [hs] at hc ⊢; nlinarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = √(E ^ 2 - 4 * P ^ 2) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have hr2 : r ^ 2 = E ^ 2 - 4 * P ^ 2 := by rw [hr, Real.sq_sqrt (by nlinarith)]
  have hrE : r < E := by nlinarith
  have hTS : (E - r) / 2 * ((E + r) / 2) = P ^ 2 := by linarith
  have hT0 : 0 < (E - r) / 2 := by linarith
  have hS : P ≤ (E + r) / 2 := by linarith
  have hT : (E - r) / 2 ≤ P := by
    by_contra h'; push Not at h'
    nlinarith
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hQ2 : Q ^ 2 = (h + σ * ((E - r) / 2)) * (h + σ * ((E + r) / 2)) := by
    have : (h + σ * ((E - r) / 2)) * (h + σ * ((E + r) / 2)) =
      h ^ 2 + σ * (E * h) + σ * σ * ((E - r) / 2 * ((E + r) / 2)) := by ring
    rw [this, hTS, hEh]; linear_combination -(Q ^ 2 - h ^ 2) * hσσ
  refine ⟨_, _, hT0, hT, hS, hTS, hQ2, fun hs => ?_⟩
  rw [hs] at hQ2 hc
  by_contra h'
  push Not at h'
  have : 0 < h - (E - r) / 2 := by linarith
  nlinarith [mul_nonneg this.le (sub_nonneg.2 h')]

/-- The stopping point after rounding. -/
lemma exists_round {T P : ℝ} (hT : 0 < T) (hTP : T ≤ P) : ∃ L : ℤ, 0 ≤ L ∧ (L : ℝ) ≤ P + 1 / 2 ∧
    (T ≤ P / 100 → 101 / 100 * T - 1 / 2 ≤ L ∧ (L : ℝ) ≤ 101 / 100 * T + 1 / 2) ∧
    (P / 100 < T → T - 1 / 2 ≤ L ∧ (L : ℝ) ≤ T + 1 / 2) := by
  obtain ⟨y, hy0, hyP, h1, h2⟩ : ∃ y : ℝ, 0 < y ∧ y ≤ P ∧ (T ≤ P / 100 → y = 101 / 100 * T) ∧
      (P / 100 < T → y = T) := by
    rcases le_or_gt T (P / 100) with h | h
    · exact ⟨101 / 100 * T, by linarith, by linarith, fun _ => rfl, fun h' => by linarith⟩
    · exact ⟨T, hT, hTP, fun h' => by linarith, fun _ => rfl⟩
  have h3 := Int.le_ceil (y - 1 / 2)
  have h4 := Int.ceil_lt_add_one (y - 1 / 2)
  refine ⟨⌈y - 1 / 2⌉, Int.ceil_nonneg_of_neg_one_lt (by linarith), by linarith, fun h => ?_, fun h => ?_⟩
  · rw [← h1 h]; exact ⟨by linarith, by linarith⟩
  · have := h2 h
    exact ⟨by linarith, by linarith⟩

/-- The facts of the stopping points at a site with first coordinate `t`. -/
structure OutStop (h Q σ P t T S L f g : ℝ) : Prop where
  T0 : 0 < T
  TP : T ≤ P
  PS : P ≤ S
  TS : T * S = P ^ 2
  hQ : Q ^ 2 = (h + σ * T) * (h + σ * S)
  hS : σ = -1 → S < h
  L0 : 0 ≤ L
  LA : L ≤ P + 1 / 2
  small : T ≤ P / 100 → 101 / 100 * T - 1 / 2 ≤ L ∧ L ≤ 101 / 100 * T + 1 / 2
  big : P / 100 < T → T - 1 / 2 ≤ L ∧ L ≤ T + 1 / 2
  hf : f = P ^ 2 / t - t
  hg : g = σ * (Q ^ 2 / (h + σ * t) - (h + σ * t))

namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R T S L f g : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
variable (K : OutStop h Q σ P t T S L f g)
include H

lemma u0 : 1 / 2 ≤ h + σ * t := by
  rcases H.hσ with hs | hs
  · rw [hs]; linarith [H.h1, H.t1]
  · linarith [H.t_lt_h hs, (by rw [hs]; ring : h + σ * t = h - t)]

lemma P1 : 3 / 2 ≤ P := H.z32.trans H.zP

include K

lemma g_eq : g * (h + σ * t) = σ * (Q ^ 2 - (h + σ * t) ^ 2) := by
  have := H.u0; rw [K.hg]; field_simp
lemma f_eq : f * t = P ^ 2 - t ^ 2 := by
  have := H.t1; rw [K.hf]; field_simp
lemma tP : t ≤ P := H.tz.trans H.zP
lemma f0 : 0 ≤ f := by
  have h1 := H.f_eq K; have h2 := H.tP K; have := H.t1
  by_contra h; push Not at h; nlinarith
/-- Equation (out-zero). -/
lemma gf : (g - f) * (t * (h + σ * t)) = h * ((t - T) * (S - t)) := by
  have h1 := H.g_eq K; have h2 := H.f_eq K; have h3 := K.hQ; have h4 := K.TS; have := H.σσ
  have e : (g - f) * (t * (h + σ * t)) = g * (h + σ * t) * t - f * t * (h + σ * t) := by ring
  rw [e, h1, h2, h3, ← h4]
  linear_combination (t * h * (T + S) + t * σ * (T * S) - h * t * t * 2 - σ * t ^ 3) * this
lemma f_le_g (ht : T ≤ t) : f ≤ g := by
  have h1 := H.gf K; have h2 := H.u0; have h3 := H.t1; have h4 := H.tP K; have h5 := K.PS
  have h6 : 0 ≤ h * ((t - T) * (S - t)) :=
    mul_nonneg (by linarith [H.h1]) (mul_nonneg (by linarith) (by linarith))
  have h7 : 0 < t * (h + σ * t) := by positivity
  by_contra h; push Not at h; nlinarith
/-- `b ≥ g(t) + v`. -/
lemma g_le_b : g + v ≤ b := by
  have h1 := H.b_eq; have h2 := H.g_eq K; have h3 := H.u0; have h4 := H.w2; have h5 := H.v1
  have h6 := H.hw
  rcases H.hσ with hs | hs
  · rw [hs] at h1 h2 h3 h6
    have h7 : w + v = h + 1 * t := by linarith
    rw [← h7] at h2 h3
    have h8 : (b - g - v) * (w * (w + v)) = v * Q ^ 2 := by linear_combination (w + v) * h1 - w * h2
    by_contra h9; push Not at h9
    nlinarith [mul_pos (by linarith : 0 < g + v - b) (mul_pos (by linarith : 0 < w) (by linarith : 0 < w + v)),
      mul_nonneg (by linarith : 0 ≤ v) (sq_nonneg Q)]
  · rw [hs] at h1 h2 h3 h6
    have h7 : w - v = h + -1 * t := by linarith
    rw [← h7] at h2 h3
    have h8 : (b - g - v) * (w * (w - v)) = v * Q ^ 2 := by linear_combination (w - v) * h1 - w * h2
    by_contra h9; push Not at h9
    nlinarith [mul_pos (by linarith : 0 < g + v - b) (mul_pos (by linarith : 0 < w) (by linarith : 0 < w - v)),
      mul_nonneg (by linarith : 0 ≤ v) (sq_nonneg Q)]
/-- `f(z) ≤ f(t) - 2 (v - 1/2)`. -/
lemma fz_le_f : fz ≤ f - (2 * v - 1) := by
  have h1 := H.fz_eq; have h2 := H.f_eq K; have h3 := H.t1; have h4 := H.tz; have h5 := H.zP
  have h7 : z = t + (v - 1 / 2) := by linarith [H.hz, H.hx]
  have h8 : (f - fz - (2 * v - 1)) * (t * z) = (v - 1 / 2) * (P ^ 2 - t * z) := by
    have : (f - fz - (2 * v - 1)) * (t * z) = f * t * z - fz * z * t - (2 * v - 1) * (t * z) := by ring
    rw [this, h1, h2, h7]; ring
  have h9 : 0 ≤ (v - 1 / 2) * (P ^ 2 - t * z) := by
    refine mul_nonneg (by linarith [H.v1]) ?_
    nlinarith [mul_le_mul (h4.trans h5) h5 (by linarith) (by linarith)]
  by_contra h; push Not at h
  nlinarith [mul_pos (by linarith : 0 < t) (by linarith : 0 < z)]
/-- `g(t) ≥ c - t`. -/
lemma g_ge : c - t ≤ g := by
  have h2 := H.g_eq K; have h3 := H.u0; have h6 := H.hc
  have h8 : (g - (c - t)) * (h + σ * t) = (c - t) * Q := by
    have : (g - (c - t)) * (h + σ * t) = g * (h + σ * t) - (c - t) * (h + σ * t) := by ring
    rw [this, h2, h6]; rcases H.hσ with hs | hs <;> rw [hs] <;> ring
  have h9 : 0 ≤ (c - t) * Q := mul_nonneg (by linarith [H.cA, H.hP, H.tP K]) (by linarith [H.Q1])
  by_contra h; push Not at h; nlinarith
end OutSite

end UniformGap
