/-
"A Uniform Volume Gap at Equal Weights", Section 7.3: Lemma 7.4, the weight of the complete lower multiplier.
-/
import UniformGap.MiddleLinear

namespace UniformGap.MidSite

variable {A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ}
variable (H : MidSite A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂)
include H

lemma E0 : 0 ≤ E := by obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts; linarith

/-- The change of `2W` by the addition of Lemma 7.4. -/
lemma add_change {t : ℝ} (ht : t = x + w - h) :
    -(3 / 10 ^ 2 * E) ≤ (midAdd A h (t + 1) - midAdd A h (t - 1)) / 2 * D +
        (midAdd A h (t + 1) + midAdd A h (t - 1)) / 2 * (X - Y) ∧
      (h ≤ A / 100 → 10 * h < x → t ≤ A / 2 - 1 →
        4 / 10 ^ 7 * (x * (max (P - Q) 0 / A * X) / h) - 3 / 10 ^ 2 * E ≤
          (midAdd A h (t + 1) - midAdd A h (t - 1)) / 2 * D +
            (midAdd A h (t + 1) + midAdd A h (t - 1)) / 2 * (X - Y)) := by
  have hE := H.E0; have h1 := H.h1; have hh0 : 0 < h := by linarith
  by_cases hh : h ≤ A / 100
  swap
  · refine ⟨?_, fun h2 => absurd h2 hh⟩
    unfold midAdd
    rw [ite_eq_right hh, ite_eq_right hh]
    linarith
  have hA0 : 0 < A := by linarith
  have hEh : E / h ≤ E := div_le_self hE h1
  set u := clamp (2 - 2 * ((t + 1) / A)) with hu
  set v := clamp (2 - 2 * ((t - 1) / A)) with hv
  have hform : (midAdd A h (t + 1) - midAdd A h (t - 1)) / 2 * D +
      (midAdd A h (t + 1) + midAdd A h (t - 1)) / 2 * (X - Y) =
      1 / 10 ^ 6 * ((((t + 1) * u - (t - 1) * v) / 2 * D + ((t + 1) * u + (t - 1) * v) / 2 * (X - Y)) / h) := by
    unfold midAdd
    rw [ite_eq_left hh, ite_eq_left hh, ← hu, ← hv]; ring
  rw [hform]
  rcases lt_or_ge (A / 2 - 1) t with h2 | h2
  · refine ⟨?_, fun _ _ h3 => absurd h2 (not_lt.2 h3)⟩
    have h3 := H.add_trans hh ht h2
    rw [← hu, ← hv] at h3
    have h4 := div_le_div_of_nonneg_right h3 hh0.le
    have h5 : -(3 * 10 ^ 4 * E) / h = -(3 * 10 ^ 4 * (E / h)) := by ring
    rw [h5] at h4; linarith
  · have hu1 : u = 1 := by
      apply clamp_of_ge
      have : (t + 1) / A ≤ 1 / 2 := by rw [div_le_iff₀ hA0]; linarith
      linarith
    have hv1 : v = 1 := by
      apply clamp_of_ge
      have : (t - 1) / A ≤ 1 / 2 := by rw [div_le_iff₀ hA0]; linarith
      linarith
    have h3 : ((t + 1) * u - (t - 1) * v) / 2 * D + ((t + 1) * u + (t - 1) * v) / 2 * (X - Y) = D + t * (X - Y) := by
      rw [hu1, hv1]; ring
    rw [h3]
    have h7 : ∀ N, N - 200 * (h * E) ≤ D + t * (X - Y) → N / h - 200 * E ≤ (D + t * (X - Y)) / h := by
      intro N hN
      rw [le_div_iff₀ hh0]
      have : (N / h - 200 * E) * h = N - 200 * (h * E) := by field_simp
      linarith
    have h8 : 10 * h < x → 4 / 10 ^ 7 * (x * (max (P - Q) 0 / A * X) / h) - 3 / 10 ^ 2 * E ≤
        1 / 10 ^ 6 * ((D + t * (X - Y)) / h) := by
      intro h9
      have h10 := h7 _ (H.linear_two hh ht h2 h9)
      have h11 : 2 / 5 * (x * (max (P - Q) 0 / A * X)) / h = 2 / 5 * (x * (max (P - Q) 0 / A * X) / h) := by ring
      rw [h11] at h10; linarith
    refine ⟨?_, fun _ h9 _ => h8 h9⟩
    rcases lt_or_ge (10 * h) x with h9 | h9
    · have h10 := h8 h9
      have : 0 ≤ x * (max (P - Q) 0 / A * X) / h := by
        have := H.x2; have := H.X_ge; have := H.del0
        have : 0 ≤ X := by linarith
        positivity
      linarith
    · have h10 := h7 0 (by have := H.linear_one hh ht h2 h9; linarith)
      rw [zero_div] at h10; linarith

/-- **Lemma 7.4**, equation (39): `2W₋ ≥ 𝓔/10 + 6·10⁻⁷ M`, and the additional gain. -/
theorem weight {t W2 : ℝ} (ht : t = x + w - h)
    (hW : W2 = (1 + (midF A c (r + 1) - midF A c (r - 1)) / 2) * D +
      ((midF A c (r + 1) + midF A c (r - 1)) / 2 + s) * X +
        σ * (s - (midF A c (r + 1) + midF A c (r - 1)) / 2) * Y +
      ((midAdd A h (t + 1) - midAdd A h (t - 1)) / 2 * D +
        (midAdd A h (t + 1) + midAdd A h (t - 1)) / 2 * (X - Y))) :
    E / 10 + 6 / 10 ^ 7 * M ≤ W2 ∧
      (h ≤ A / 100 → 10 * h < x → t ≤ A / 2 - 1 → 4 / 10 ^ 7 * (x * (max (P - Q) 0 / A * X) / h) ≤ W2) := by
  have h1 := H.margin; obtain ⟨h2, h3⟩ := H.add_change ht; have hE := H.E0; have hM := H.M8
  refine ⟨by linarith, fun a b c => ?_⟩
  have := h3 a b c; linarith

end UniformGap.MidSite
