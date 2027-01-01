/-
"Two Reflections at Fixed Common Spin", the quasi-mode on the right: the two links between neighbouring diagonals against the first-order operator.
-/
import TwoReflections.ModeArc

namespace TwoReflections.Mode

open Set Real

lemma near_sqrt {U W e : ℝ} (hU : 0 ≤ U) (hW : 0 < W) (h : |U ^ 2 - W ^ 2| ≤ e) : |U - W| ≤ e / W := by
  rw [le_div_iff₀ hW]
  refine le_trans ?_ h
  rw [show U ^ 2 - W ^ 2 = (U - W) * (U + W) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left ((by linarith : W ≤ U + W).trans (le_abs_self _)) (abs_nonneg _)

section

variable {D M N h k M₁ M₂ T U V : ℝ}

/-- The squares of the two factors, against `M² T² = M² - N²`. -/
lemma sq_near (hD : 1 ≤ D) (hM : 1 ≤ M) (hDM : D ≤ M) (hN : 0 ≤ N) (hNM : N ≤ M) (h1 : |M₁ - M| ≤ D) (hh : |h| ≤ D) :
    |M₁ ^ 2 - (N + h / 2) ^ 2 - (M ^ 2 - N ^ 2)| ≤ 5 * D ^ 2 * M := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 hh
  have e : M₁ ^ 2 - (N + h / 2) ^ 2 - (M ^ 2 - N ^ 2) = 2 * M * (M₁ - M) + (M₁ - M) ^ 2 - N * h - h ^ 2 / 4 := by ring
  have h2 : (M₁ - M) ^ 2 ≤ D ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : h ^ 2 ≤ D ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  have h4 : |N * h| ≤ M * D := by rw [abs_mul, abs_of_nonneg hN]; exact mul_le_mul hNM hh (abs_nonneg _) (by linarith)
  obtain ⟨c1, c2⟩ := abs_le.1 h4
  have h5 : |2 * M * (M₁ - M)| ≤ 2 * M * D := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * M)]; exact mul_le_mul_of_nonneg_left h1 (by linarith)
  obtain ⟨d1, d2⟩ := abs_le.1 h5
  have h6 : D ^ 2 ≤ D ^ 2 * M := by nlinarith [sq_nonneg D]
  have h7 : M * D ≤ D ^ 2 * M := by nlinarith [mul_nonneg (by linarith : 0 ≤ M) (by linarith : 0 ≤ D)]
  rw [e, abs_le]
  constructor <;> nlinarith [sq_nonneg (M₁ - M), sq_nonneg h]

lemma pot_bound {y A K : ℝ} (hD : 1 ≤ D) (hh : |h| ≤ D) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hTy : T ^ 2 = 1 - y ^ 2) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hAK : A ≤ K) (hz : |k - h| * A ≤ K * T) : |k - h * y| * A ≤ 2 * D * K * T := by
  have hTT : T ^ 2 ≤ T := by nlinarith
  have hyT : 1 - y ≤ T ^ 2 := by rw [hTy]; nlinarith
  have c1 : |k - h * y| ≤ |k - h| + D * T ^ 2 := by
    have c2 : k - h * y = (k - h) + h * (1 - y) := by ring
    rw [c2]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - y)]
    exact mul_le_mul hh hyT (by linarith) (by linarith)
  have c3 : D * T ^ 2 * A ≤ D * T * K :=
    mul_le_mul (mul_le_mul_of_nonneg_left hTT (by linarith)) hAK hA (by positivity)
  have c4 : 1 * (K * T) ≤ D * (K * T) := mul_le_mul_of_nonneg_right hD (mul_nonneg hK hT0)
  have c5 := mul_le_mul_of_nonneg_right c1 hA
  rw [add_mul] at c5
  linarith

lemma pot_split {y : ℝ} (hM0 : 0 < M) (hUV0 : 0 < U + V) (hT0 : 0 < T) (hk : M₁ - M₂ = k) (hNy : N = y * M)
    (hU2 : U ^ 2 = M₁ ^ 2 - (N + h / 2) ^ 2) (hV2 : V ^ 2 = M₂ ^ 2 - (N - h / 2) ^ 2) : N / M * (U - V) - (k - h * y) * y / T =
      y * (k * (M₁ + M₂ - 2 * M)) / (U + V) - 2 * N * (k - h * y) * (U + V - 2 * (M * T)) / ((U + V) * (2 * (M * T))) := by
  have c1 : (U - V) * (U + V) = k * (M₁ + M₂ - 2 * M) + 2 * M * (k - h * y) := by
    rw [show (U - V) * (U + V) = U ^ 2 - V ^ 2 by ring, hU2, hV2, ← hk, hNy]; ring
  have c3 : N / M = y := by rw [hNy]; field_simp
  rw [c3, hNy]
  have c4 := hUV0.ne'
  field_simp
  linear_combination y * T * c1

lemma far_sum {K : ℝ} (hD : 1 ≤ D) (hM : 0 < M) (hT0 : 0 < T) (hT1 : T ≤ 1) (hK : 0 ≤ K) :
    2 * D ^ 2 / (M * T) * K + 20 * D ^ 3 * K / (M * T ^ 2) ≤ 22 * D ^ 3 * K / (M * T ^ 2) := by
  have hD0 : 0 < D := by linarith
  have h1 : 2 * D ^ 2 / (M * T) * K = 2 * D ^ 2 * K * T / (M * T ^ 2) := by field_simp
  rw [h1, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h2 : D ^ 2 * T ≤ D ^ 2 * D := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right h2 hK
  linarith

/-- The two factors, and the coefficients of the function and of its derivative. -/
lemma factors (hD : 1 ≤ D) (hM : 1 ≤ M) (hDM : D ≤ M) (hN : 0 < N) (hNM : N ≤ M) (h1 : |M₁ - M| ≤ D) (h2 : |M₂ - M| ≤ D) (hk : M₁ - M₂ = k)
    (hk' : |k| ≤ D) (hh : |h| ≤ D) (hT0 : 0 < T) (hT1 : T ≤ 1) (hT : M ^ 2 * T ^ 2 = M ^ 2 - N ^ 2) (hx : 40 * D ^ 2 ≤ M * T ^ 2)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hU2 : U ^ 2 = M₁ ^ 2 - (N + h / 2) ^ 2) (hV2 : V ^ 2 = M₂ ^ 2 - (N - h / 2) ^ 2) :
    U ≤ 2 * (M * T) ∧ V ≤ 2 * (M * T) ∧ |(U + V) / (2 * M * T) - 1| ≤ 5 * D ^ 2 / (M * T ^ 2) ∧
      ∀ A K : ℝ, 0 ≤ A → 0 ≤ K → A ≤ K → |k - h| * A ≤ K * T →
        |N / M * (U - V) - (k - h * (N / M)) * (N / M) / T| * A ≤ 22 * D ^ 3 * K / (M * T ^ 2) := by
  have hM0 : 0 < M := by linarith
  have hW : 0 < M * T := by positivity
  have hx0 : 0 < M * T ^ 2 := by positivity
  have a1 : |U - M * T| ≤ 5 * D ^ 2 * M / (M * T) := near_sqrt hU hW (by rw [hU2, mul_pow, hT]; exact sq_near hD hM hDM hN.le hNM h1 hh)
  have a2 : |V - M * T| ≤ 5 * D ^ 2 * M / (M * T) := near_sqrt hV hW (by
    rw [hV2, mul_pow, hT]
    simpa [sub_eq_add_neg, neg_div] using sq_near hD hM hDM hN.le hNM h2 (h := -h) (by rwa [abs_neg]))
  have e1 : 5 * D ^ 2 * M / (M * T) = 5 * D ^ 2 / T := by field_simp
  rw [e1] at a1 a2
  have a3 : 5 * D ^ 2 / T ≤ M * T / 8 := by rw [div_le_iff₀ hT0]; nlinarith
  obtain ⟨u1, u2⟩ := abs_le.1 a1
  obtain ⟨v1, v2⟩ := abs_le.1 a2
  have hUV : M * T ≤ U + V := by linarith
  have hUV0 : 0 < U + V := by linarith
  have a4 : |U + V - 2 * (M * T)| ≤ 10 * D ^ 2 / T := by
    rw [abs_le]; constructor
    · have : 10 * D ^ 2 / T = 2 * (5 * D ^ 2 / T) := by ring
      linarith
    · have : 10 * D ^ 2 / T = 2 * (5 * D ^ 2 / T) := by ring
      linarith
  refine ⟨by linarith, by linarith, ?_, fun A K hA hK hAK hz => ?_⟩
  · rw [show (U + V) / (2 * M * T) - 1 = (U + V - 2 * (M * T)) / (2 * (M * T)) by field_simp, abs_div, abs_of_pos (by positivity : 0 < 2 * (M * T)),
      div_le_div_iff₀ (by positivity) hx0]
    calc _ ≤ 10 * D ^ 2 / T * (M * T ^ 2) := mul_le_mul_of_nonneg_right a4 hx0.le
      _ = _ := by field_simp; ring
  · set y := N / M with hy
    have hy0 : 0 < y := by positivity
    have hy1 : y ≤ 1 := (div_le_one hM0).2 hNM
    have hNy : N = y * M := by rw [hy]; field_simp
    have hTy : T ^ 2 = 1 - y ^ 2 := by
      have : M ^ 2 * T ^ 2 = M ^ 2 * (1 - y ^ 2) := by rw [hT, hNy]; ring
      exact mul_left_cancel₀ (by positivity) this
    have b1 : |k - h * y| * A ≤ 2 * D * K * T := pot_bound hD hh hy0.le hy1 hT0.le hT1 hTy hA hK hAK hz
    have b2 := pot_split (h := h) hM0 hUV0 hT0 hk hNy hU2 hV2
    have b3 : |y * (k * (M₁ + M₂ - 2 * M)) / (U + V)| ≤ 2 * D ^ 2 / (M * T) := by
      rw [abs_div, abs_of_pos hUV0, abs_mul, abs_mul, abs_of_pos hy0]
      have c1 : |M₁ + M₂ - 2 * M| ≤ 2 * D := by
        rw [show M₁ + M₂ - 2 * M = (M₁ - M) + (M₂ - M) by ring]; exact (abs_add_le _ _).trans (by linarith)
      refine div_le_div₀ (by positivity) ?_ hW hUV
      have c2 : |k| * |M₁ + M₂ - 2 * M| ≤ D * (2 * D) := mul_le_mul hk' c1 (abs_nonneg _) (by linarith)
      nlinarith [mul_nonneg (abs_nonneg k) (abs_nonneg (M₁ + M₂ - 2 * M))]
    have b4 : |2 * N * (k - h * y) * (U + V - 2 * (M * T)) / ((U + V) * (2 * (M * T)))| * A ≤ 20 * D ^ 3 * K / (M * T ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (U + V) * (2 * (M * T))), abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * N)]
      calc _ = 2 * N * (|k - h * y| * A) * |U + V - 2 * (M * T)| / ((U + V) * (2 * (M * T))) := by ring
        _ ≤ 2 * M * (2 * D * K * T) * (10 * D ^ 2 / T) / ((M * T) * (2 * (M * T))) := by gcongr
        _ = _ := by field_simp; ring
    have b5 : N / M * (U - V) - (k - h * y) * y / T = _ := b2
    rw [b5]
    have b6 := mul_le_mul_of_nonneg_right (abs_sub (y * (k * (M₁ + M₂ - 2 * M)) / (U + V))
      (2 * N * (k - h * y) * (U + V - 2 * (M * T)) / ((U + V) * (2 * (M * T))))) hA
    exact b6.trans ((add_mul _ _ _).trans_le <| (add_le_add (mul_le_mul b3 hAK hA (by positivity)) b4).trans (far_sum hD hM0 hT0 hT1 hK))

/-- **The two links against the first-order operator.** -/
theorem links_far (hD : 1 ≤ D) (hM : 1 ≤ M) (hDM : D ≤ M) (hN : 0 < N) (hNM : N ≤ M) (h1 : |M₁ - M| ≤ D) (h2 : |M₂ - M| ≤ D) (hk : M₁ - M₂ = k)
    (hk' : |k| ≤ D) (hh : |h| ≤ D) (hT0 : 0 < T) (hT1 : T ≤ 1) (hT : M ^ 2 * T ^ 2 = M ^ 2 - N ^ 2) (hx : 40 * D ^ 2 ≤ M * T ^ 2)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hU2 : U ^ 2 = M₁ ^ 2 - (N + h / 2) ^ 2) (hV2 : V ^ 2 = M₂ ^ 2 - (N - h / 2) ^ 2)
    {A A' r₁ r₂ : ℂ} {K ρ : ℝ} (hA : ‖A‖ ≤ K) (hA' : ‖A'‖ ≤ K) (hz : |k - h| * ‖A‖ ≤ K * T) (hr₁ : ‖r₁‖ ≤ ρ) (hr₂ : ‖r₂‖ ≤ ρ) :
    ‖(N / M : ℝ) • (U • (A + (1 / (2 * N * T)) • A' + r₁) - V • (A - (1 / (2 * N * T)) • A' + r₂)) -
        (A' + ((k - h * (N / M)) * (N / M) / T) • A)‖ ≤ 27 * D ^ 3 * K / (M * T ^ 2) + 4 * N * T * ρ := by
  obtain ⟨f1, f2, f3, f4⟩ := factors hD hM hDM hN hNM h1 h2 hk hk' hh hT0 hT1 hT hx hU hV hU2 hV2
  have hM0 : 0 < M := by linarith
  have hK : 0 ≤ K := (norm_nonneg _).trans hA
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hr₁
  have e : (N / M : ℝ) • (U • (A + (1 / (2 * N * T)) • A' + r₁) - V • (A - (1 / (2 * N * T)) • A' + r₂)) -
        (A' + ((k - h * (N / M)) * (N / M) / T) • A) = (N / M * (U - V) - (k - h * (N / M)) * (N / M) / T) • A + ((U + V) / (2 * M * T) - 1) • A' +
        (N / M : ℝ) • (U • r₁ - V • r₂) := by
    have : (U + V) / (2 * M * T) = N / M * (U + V) * (1 / (2 * N * T)) := by field_simp
    rw [this]
    module
  rw [e]
  refine (norm_add₃_le).trans ?_
  have g1 := f4 ‖A‖ K (norm_nonneg _) hK hA hz
  have g2 : ‖((U + V) / (2 * M * T) - 1) • A'‖ ≤ 5 * D ^ 3 * K / (M * T ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul f3 hA' (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK) (by positivity)
    nlinarith [sq_nonneg D]
  have g3 : ‖(N / M : ℝ) • (U • r₁ - V • r₂)‖ ≤ 4 * N * T * ρ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ‖U • r₁ - V • r₂‖ ≤ 2 * (M * T) * ρ + 2 * (M * T) * ρ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg hU]; exact mul_le_mul f1 hr₁ (norm_nonneg _) (by positivity)
      · rw [norm_smul, Real.norm_of_nonneg hV]; exact mul_le_mul f2 hr₂ (norm_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ 22 * D ^ 3 * K / (M * T ^ 2) + 5 * D ^ 3 * K / (M * T ^ 2) + 4 * N * T * ρ := add_le_add (add_le_add g1 g2) g3
    _ = _ := by ring

end

end TwoReflections.Mode
