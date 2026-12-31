/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the links of spins in the window satisfy
the hypotheses of the energy identity and of the transport, from a large fixed multiple of `K` on.
-/
import SquareRootGrowth.DiamTailLinks
import SquareRootGrowth.DiamCore

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- The numbers of the window, in real variables. `W = Q g²`. -/
structure Nums (D Q g W P K b b' : ℝ) : Prop where
  D0 : 0 ≤ D
  hQ : Q = 4 * D ^ 2 + 1
  g1 : 1 ≤ g
  hW : W = Q * g ^ 2
  hP : 1000 * W ≤ P
  K1 : 80 ≤ K
  up : b ≤ g * K ^ 2
  low : K ^ 2 ≤ g * b
  bb : |b' - b| ≤ D
  bD : 100 * Q ≤ b

namespace Nums
variable {D Q g W P K b b' : ℝ} (h : Nums D Q g W P K b b')
include h

lemma Q1 : 1 ≤ Q := by rw [h.hQ]; nlinarith [sq_nonneg D]
lemma DQ : D ≤ Q := by rw [h.hQ]; nlinarith [sq_nonneg (D - 1), sq_nonneg D]
lemma Qg : Q * g ≤ W := by
  rw [h.hW]; have := h.Q1; have := h.g1; nlinarith [mul_nonneg (by linarith : 0 ≤ Q) (by linarith : 0 ≤ g)]
lemma QW : Q ≤ W := (le_mul_of_one_le_right (by linarith [h.Q1]) h.g1).trans h.Qg
lemma W1 : 1 ≤ W := h.Q1.trans h.QW
lemma P1 : 1000 ≤ P := by linarith [h.W1, h.hP]
lemma b0 : 0 < b := by linarith [h.bD, h.Q1]
lemma b2 : 0 ≤ b' ∧ b' ≤ 2 * b := by
  have := abs_le.1 h.bb; have := h.DQ; have := h.bD; have := h.Q1; constructor <;> linarith

lemma sq_dev : |b' ^ 2 - b ^ 2| ≤ 3 * (Q * b) := by
  have h1 := h.b2; have h2 := h.b0
  rw [show b' ^ 2 - b ^ 2 = (b' - b) * (b' + b) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ b' + b)]
  calc _ ≤ D * (3 * b) := mul_le_mul h.bb (by linarith) (by linarith) h.D0
    _ ≤ Q * (3 * b) := mul_le_mul_of_nonneg_right h.DQ (by linarith)
    _ = _ := by ring

lemma QbW : Q * b ≤ W * K ^ 2 := by
  calc Q * b ≤ Q * (g * K ^ 2) := mul_le_mul_of_nonneg_left h.up (by linarith [h.Q1])
    _ = Q * g * K ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.Qg (sq_nonneg K)

/-- The size of a correction. -/
lemma corr {B n t : ℝ} (hB : 0 ≤ B) (hB2 : B ≤ 2 * b) (hn : 0 ≤ n) (hnD : n ≤ D) (hst : P * K / 2 ≤ t) (htb : t ≤ B) :
    |crr B n t| ≤ K ^ 2 ∧ |crr B n t| ≤ W * b := by
  have hP := h.P1; have hK := h.K1; have hW := h.W1; have hQ := h.Q1; have hb := h.b0; have hg := h.g1
  have hs : 0 < P * K / 2 := by positivity
  have h1 := crr_le hn hnD hs hst (by nlinarith) htb
  rw [← h.hQ] at h1
  have h2 : Q * (B ^ 2 / (P * K / 2) ^ 2) ≤ 16 * Q * b ^ 2 / (P ^ 2 * K ^ 2) := by
    have : B ^ 2 ≤ 4 * b ^ 2 := by nlinarith
    calc _ ≤ Q * (4 * b ^ 2 / (P * K / 2) ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have h3 := h1.trans h2
  have e : 16 * Q * b ^ 2 ≤ 16 * W * (K ^ 2 * K ^ 2) := by
    calc 16 * Q * b ^ 2 ≤ 16 * Q * (g * K ^ 2) ^ 2 := by gcongr; exact h.up
      _ = _ := by rw [h.hW]; ring
  have hP2 : 16 * W ≤ P ^ 2 := by nlinarith [h.hP]
  constructor
  · refine h3.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := e
      _ ≤ P ^ 2 * (K ^ 2 * K ^ 2) := by gcongr
      _ = _ := by ring
  · refine h3.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc 16 * Q * b ^ 2 = 16 * Q * b * b := by ring
      _ ≤ 16 * Q * b * (g * K ^ 2) := by gcongr; exact h.up
      _ = 16 * (Q * g) * (b * K ^ 2) := by ring
      _ ≤ 16 * W * (b * K ^ 2) := by gcongr; exact h.Qg
      _ ≤ P ^ 2 * (b * K ^ 2) := by gcongr
      _ ≤ W * (P ^ 2 * (b * K ^ 2)) := le_mul_of_one_le_left (by positivity) hW
      _ = _ := by ring

lemma corr_diff {B n t : ℝ} (hB : 0 ≤ B) (hB2 : B ≤ 2 * b) (hn : 0 ≤ n) (hnD : n ≤ D) (hst : P * K / 2 ≤ t)
    (htb : t + 1 ≤ B) : |crr B n t - crr B n (t + 1)| ≤ K / 100 := by
  have hP := h.P1; have hK := h.K1; have hW := h.W1; have hQ := h.Q1; have hb := h.b0; have hg := h.g1
  have hs : 0 < P * K / 2 := by positivity
  have h1 := crr_diff hn hnD hs hst (by nlinarith) htb
  rw [← h.hQ] at h1
  refine h1.trans ?_
  have : B ^ 2 ≤ 4 * b ^ 2 := by nlinarith
  calc _ ≤ Q * (2 * (4 * b ^ 2) / (P * K / 2) ^ 3) := by gcongr
    _ = 64 * Q * b ^ 2 / (P ^ 3 * K ^ 3) := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      have hP3 : 6400 * W ≤ P ^ 3 := by
        have : P * 1000 * 1000 ≤ P * P * P := by gcongr
        nlinarith [h.hP]
      calc 64 * Q * b ^ 2 ≤ 64 * Q * (g * K ^ 2) ^ 2 := by gcongr; exact h.up
        _ = 6400 * W * K ^ 4 / 100 := by rw [h.hW]; ring
        _ ≤ P ^ 3 * K ^ 4 / 100 := by gcongr
        _ = _ := by ring

end Nums

set_option maxHeartbeats 800000 in
/-- The diagonal, in real variables. `s = i + l + 1` and `t = K - 1/2 - σ + i - l` are the labels. -/
lemma diag_nums {D Q g W P K b b' σ i l X X' Y Y' C1 C2 C3 C4 : ℝ} (h : Nums D Q g W P K b b') (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2)
    (hi : P * K ≤ i + 1) (hl : 0 ≤ l) (hlK : l + 1 ≤ K)
    (hX : X = b ^ 2 - (i + l + 1) ^ 2 + C1) (hX' : X' = b ^ 2 - (i + l + 2) ^ 2 + C2)
    (hY : Y = b' ^ 2 - (K - 1 / 2 - σ + i - l) ^ 2 + C3) (hY' : Y' = b' ^ 2 - (K - 1 / 2 - σ + i - l + 1) ^ 2 + C4)
    (c1 : |C1| ≤ K ^ 2) (c2 : |C2| ≤ K ^ 2) (c3 : |C3| ≤ K ^ 2) (c4 : |C4| ≤ K ^ 2)
    (c12 : |C1 - C2| ≤ K / 100) (c34 : |C3 - C4| ≤ K / 100) (V : ℝ) (hV : V = K + 2 * i + 1 / 2) :
    |X - Y - (K + 1 / 2 - 2 * (l + 1)) * V| ≤ 1 / 20 * (K * V) ∧
    |X - Y' - (K + 1 / 2 - 2 * (l + 1) + 1) * (V + 1)| ≤ 1 / 20 * (K * V) ∧
    |X' - Y - (K + 1 / 2 - 2 * (l + 1) - 1) * (V + 1)| ≤ 1 / 20 * (K * V) ∧
    |(X - Y - (K + 1 / 2 - 2 * (l + 1)) * V) - (X' - Y' - (K + 1 / 2 - 2 * (l + 1)) * (V + 2))| ≤ 1 / 20 * K ∧
    |(X - Y' - (K + 1 / 2 - 2 * (l + 1) + 1) * (V + 1)) - (X' - Y - (K + 1 / 2 - 2 * (l + 1) - 1) * (V + 1))| ≤ 1 / 20 * K := by
  have hP := h.P1; have hK := h.K1; have hW := h.W1
  have p := abs_le.1 (h.sq_dev.trans (mul_le_mul_of_nonneg_left h.QbW (by norm_num)))
  have c1 := abs_le.1 c1; have c2 := abs_le.1 c2; have c3 := abs_le.1 c3; have c4 := abs_le.1 c4
  have c12 := abs_le.1 c12; have c34 := abs_le.1 c34
  have hPK : 1000 * (W * K) ≤ P * K := by
    have := mul_le_mul_of_nonneg_right h.hP (by linarith only [hK] : 0 ≤ K); linarith only [this]
  have hWK : K ≤ W * K := le_mul_of_one_le_left (by linarith) hW
  have hVW : 1000 * (W * K) ≤ V := by linarith only [hPK, hWK, hi, hK, hV]
  have hKV : 1000 * (W * K ^ 2) ≤ K * V := by
    have := mul_le_mul_of_nonneg_left hVW (by linarith only [hK] : 0 ≤ K); linarith only [this]
  have hKV2 : 80 * V ≤ K * V := mul_le_mul_of_nonneg_right hK (by linarith only [hVW, hWK, hK])
  have hKW : K ^ 2 ≤ W * K ^ 2 := le_mul_of_one_le_left (sq_nonneg K) hW
  -- the main shift
  have hKV0 : K ≤ V := by linarith only [hV, hi, hPK, hK, hWK]
  have sV : 0 ≤ σ * V := mul_nonneg hσ (by linarith only [hKV0, hK])
  have sV1 : σ * V ≤ 1 / 2 * V := mul_le_mul_of_nonneg_right hσ1 (by linarith only [hKV0, hK])
  have sM : |σ * (K - 2 * l)| ≤ V := by
    rw [abs_mul, abs_of_nonneg hσ]
    have : |K - 2 * l| ≤ K := by rw [abs_le]; constructor <;> linarith only [hl, hlK, hK]
    calc _ ≤ 1 / 2 * K := mul_le_mul hσ1 this (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith only [hKV0, hK]
  have sM := abs_le.1 sM
  have ss : 0 ≤ σ ^ 2 ∧ σ ^ 2 ≤ 1 / 4 := ⟨sq_nonneg _, by nlinarith only [hσ, hσ1]⟩
  have E1 : X - Y - (K + 1 / 2 - 2 * (l + 1)) * V =
      -(b' ^ 2 - b ^ 2) + C1 - C3 - σ * V - σ * (K - 2 * l) + 3 / 2 * σ + σ ^ 2 := by rw [hX, hY, hV]; ring
  have E3 : X - Y' - (K + 1 / 2 - 2 * (l + 1) + 1) * (V + 1) =
      -(b' ^ 2 - b ^ 2) + C1 - C4 - σ * V - σ * (K - 2 * l) - 1 / 2 * σ + σ ^ 2 := by rw [hX, hY', hV]; ring
  have E4 : X' - Y - (K + 1 / 2 - 2 * (l + 1) - 1) * (V + 1) =
      -(b' ^ 2 - b ^ 2) + C2 - C3 - σ * V - σ * (K - 2 * l) + 3 / 2 * σ + σ ^ 2 := by rw [hX', hY, hV]; ring
  have E2 : X' - Y' - (K + 1 / 2 - 2 * (l + 1)) * (V + 2) =
      -(b' ^ 2 - b ^ 2) + C2 - C4 - σ * V - σ * (K - 2 * l) - 1 / 2 * σ + σ ^ 2 := by rw [hX', hY', hV]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [E1]; clear E1 E2 E3 E4; rw [abs_le]; constructor <;> linarith only [p.1, p.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c12.1, c12.2, c34.1, c34.2, sV, sV1, sM.1, sM.2,
      ss.1, ss.2, hσ, hσ1, hKV, hKV2, hKW, hK, hKV0]
  · rw [E3]; clear E1 E2 E3 E4; rw [abs_le]; constructor <;> linarith only [p.1, p.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c12.1, c12.2, c34.1, c34.2, sV, sV1, sM.1, sM.2,
      ss.1, ss.2, hσ, hσ1, hKV, hKV2, hKW, hK, hKV0]
  · rw [E4]; clear E1 E2 E3 E4; rw [abs_le]; constructor <;> linarith only [p.1, p.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c12.1, c12.2, c34.1, c34.2, sV, sV1, sM.1, sM.2,
      ss.1, ss.2, hσ, hσ1, hKV, hKV2, hKW, hK, hKV0]
  · rw [E1, E2, abs_le]; constructor <;> linarith only [p.1, p.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c12.1, c12.2, c34.1, c34.2, sV, sV1, sM.1, sM.2,
      ss.1, ss.2, hσ, hσ1, hKV, hKV2, hKW, hK, hKV0]
  · rw [E3, E4, abs_le]; constructor <;> linarith only [p.1, p.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c12.1, c12.2, c34.1, c34.2, sV, sV1, sM.1, sM.2,
      ss.1, ss.2, hσ, hσ1, hKV, hKV2, hKW, hK, hKV0]

set_option maxHeartbeats 800000 in
/-- The links far from the caps, in real variables. -/
lemma far_nums {D Q g W P K b b' σ i l X X' Y Y' C1 C2 C3 C4 : ℝ} (h : Nums D Q g W P K b b') (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2)
    (hi : P * K ≤ i) (hl : 0 ≤ l) (hlK : l + 1 ≤ K)
    (hX : X = b ^ 2 - (i + l) ^ 2 + C1) (hX' : X' = b ^ 2 - (i + l + 1) ^ 2 + C2)
    (hY : Y = b' ^ 2 - (K - 1 / 2 - σ + i - l) ^ 2 + C3) (hY' : Y' = b' ^ 2 - (K - 1 / 2 - σ + i - l + 1) ^ 2 + C4)
    (c1 : |C1| ≤ W * b) (c2 : |C2| ≤ W * b) (c3 : |C3| ≤ W * b) (c4 : |C4| ≤ W * b) (V : ℝ) (hV : V = K + 2 * i + 1 / 2) :
    (|X - b ^ 2| ≤ V ^ 2 + 2 * (20 * W) * b ∧ |X' - b ^ 2| ≤ V ^ 2 + 2 * (20 * W) * b ∧
      |Y - b ^ 2| ≤ V ^ 2 + 2 * (20 * W) * b ∧ |Y' - b ^ 2| ≤ V ^ 2 + 2 * (20 * W) * b) ∧
    |X' - Y + K * V| ≤ (2 * (K - 1 - l) + 4) * V + 3 * (20 * W) * b ∧
    |X - Y' + K * V| ≤ (2 * (K - 1 - l) + 4) * V + 3 * (20 * W) * b := by
  have hP := h.P1; have hK := h.K1; have hW := h.W1; have hb := h.b0
  have hQb : Q * b ≤ W * b := mul_le_mul_of_nonneg_right h.QW hb.le
  have p := abs_le.1 h.sq_dev
  have c1 := abs_le.1 c1; have c2 := abs_le.1 c2; have c3 := abs_le.1 c3; have c4 := abs_le.1 c4
  have hPK : 1000 * K ≤ P * K := mul_le_mul_of_nonneg_right hP (by linarith only [hK])
  have hWb : 0 ≤ W * b := by positivity
  have sq : ∀ t : ℝ, 0 ≤ t → t ≤ V → 0 ≤ t ^ 2 ∧ t ^ 2 ≤ V ^ 2 := fun t h1 h2 => ⟨sq_nonneg t, pow_le_pow_left₀ h1 h2 2⟩
  have q1 := sq (i + l) (by linarith only [hi, hPK, hK, hl, hlK, hσ, hσ1]) (by linarith only [hi, hPK, hK, hl, hlK, hσ, hσ1, hV])
  have q2 := sq (i + l + 1) (by linarith only [hi, hPK, hK, hl, hlK, hσ, hσ1]) (by linarith only [hi, hPK, hK, hl, hlK, hσ, hσ1, hV])
  have q3 := sq (K - 1 / 2 - σ + i - l) (by linarith only [hi, hPK, hK, hl, hlK, hσ, hσ1]) (by linarith only [hi, hPK, hK, hl, hlK, hσ, hσ1, hV])
  have q4 := sq (K - 1 / 2 - σ + i - l + 1) (by linarith only [hi, hPK, hK, hl, hlK, hσ, hσ1]) (by linarith only [hi, hPK, hK, hl, hlK, hσ, hσ1, hV])
  have hV0 : 1000 ≤ V := by linarith only [hV, hi, hPK, hK]
  have hKV0 : K ≤ V := by linarith only [hV, hi, hPK, hK]
  have sV : 0 ≤ σ * V := mul_nonneg hσ (by linarith only [hKV0, hK])
  have sV1 : σ * V ≤ 1 / 2 * V := mul_le_mul_of_nonneg_right hσ1 (by linarith only [hKV0, hK])
  have sM : |σ * (K - 2 * l)| ≤ 1 / 2 * V := by
    rw [abs_mul, abs_of_nonneg hσ]
    have : |K - 2 * l| ≤ K := by rw [abs_le]; constructor <;> linarith only [hl, hlK, hK]
    calc _ ≤ 1 / 2 * K := mul_le_mul hσ1 this (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith only [hKV0, hK]
  have sM := abs_le.1 sM
  have ss : 0 ≤ σ ^ 2 ∧ σ ^ 2 ≤ 1 / 4 := ⟨sq_nonneg _, by nlinarith only [hσ, hσ1]⟩
  have hnV : 0 ≤ (K - 1 - l) * V := mul_nonneg (by linarith only [hi, hPK, hK, hl, hlK, hσ, hσ1]) (by linarith only [hi, hPK, hK, hl, hlK, hσ, hσ1, hV])
  have E1 : X' - Y + K * V = -(b' ^ 2 - b ^ 2) + C2 - C3 + 2 * ((K - 1 - l) * V) + 1 / 2 * V - σ * V - σ * (K - 2 * l) +
      3 / 2 * σ + σ ^ 2 := by rw [hX', hY, hV]; ring
  have E2 : X - Y' + K * V = -(b' ^ 2 - b ^ 2) + C1 - C4 + 2 * ((K - 1 - l) * V) + 5 / 2 * V - σ * V - σ * (K - 2 * l) -
      1 / 2 * σ + σ ^ 2 := by rw [hX, hY', hV]; ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hX, abs_le]; constructor <;> linarith only [p.1, p.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2,
      hnV, sV, sV1, sM.1, sM.2, ss.1, ss.2, hσ, hσ1, hQb, hWb, hV0]
  · rw [hX', abs_le]; constructor <;> linarith only [p.1, p.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2,
      hnV, sV, sV1, sM.1, sM.2, ss.1, ss.2, hσ, hσ1, hQb, hWb, hV0]
  · rw [hY, abs_le]; constructor <;> linarith only [p.1, p.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2,
      hnV, sV, sV1, sM.1, sM.2, ss.1, ss.2, hσ, hσ1, hQb, hWb, hV0]
  · rw [hY', abs_le]; constructor <;> linarith only [p.1, p.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2,
      hnV, sV, sV1, sM.1, sM.2, ss.1, ss.2, hσ, hσ1, hQb, hWb, hV0]
  · rw [E1, abs_le]; constructor <;> linarith only [p.1, p.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2,
      hnV, sV, sV1, sM.1, sM.2, ss.1, ss.2, hσ, hσ1, hQb, hWb, hV0]
  · rw [E2, abs_le]; constructor <;> linarith only [p.1, p.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2,
      hnV, sV, sV1, sM.1, sM.2, ss.1, ss.2, hσ, hσ1, hQb, hWb, hV0]

end SquareRootGrowth.Diam
