/-
The slices `j₁ = 3/2` and `j₁ = 2`, middle range: the gain of the row weights from the polynomial `rowF`, and the
second chain when `N = n + s - 1`.
-/
import VolumeGap.EqualWeightsBoxFar
import VolumeGap.EqualWeightsChains
import VolumeGap.EqualWeightsTailShort

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The gain of a column from the polynomial. `q = Q / 4 * κ`, `P = (n² - c²) π`. -/
lemma row_gain {a K n c κ π Q T : ℝ} {e : Option (ℤ × ℤ)} (ha : 0 ≤ a) (hK : 0 < K) (hc : 0 < c) (hcn : c < n)
    (hκ : 0 ≤ κ) (hQ : 0 ≤ Q)
    (he : match e with
      | none => (c + 1) * κ ≤ c * π
      | some e => κ + (e.1 * (2 * c) - e.2) / 16 ≤ π)
    (hF : 0 ≤ rowF a K (2 * n) (2 * c) Q T (lineV (2 * c) (32 * κ) e) (32 * κ)) :
    T / (32 * K) ≤ rowA (a / 8) (1 / K) n c * ((n - c) * (n + c) * π) / (Q / 4 * κ + rowA (a / 8) (1 / K) n c) -
      rowA (a / 8) (1 / K) n (c + 1) := by
  have hn : 0 < n := by linarith
  have hW : 0 < rowA (a / 8) (1 / K) n c := by
    unfold rowA
    exact mul_pos (mul_pos hn (by linarith)) (by positivity)
  have hq : 0 ≤ Q / 4 * κ := by positivity
  have hx : κ + κ / c + lineV (2 * c) (32 * κ) e / 16 ≤ π := by
    rcases e with _ | e
    · have h1 : κ + κ / c ≤ π := by
        rw [show κ + κ / c = (c + 1) * κ / c by field_simp, div_le_iff₀ hc]
        linarith
      simpa [lineV] using h1
    · refine le_trans (le_of_eq ?_) he
      simp only [lineV]
      field_simp
      ring
  rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
  have key := rowF_eq (a := a) (v := 2 * n) (C := 2 * c) (Q := Q) (t := T) (x := lineV (2 * c) (32 * κ) e) (k := 32 * κ) hK
    (by linarith)
  have hF' : 0 ≤ rowF a K (2 * n) (2 * c) Q T (lineV (2 * c) (32 * κ) e) (32 * κ) / (4096 * K ^ 2) := by positivity
  rw [← key] at hF'
  have w1 : 2 * n * (2 * n - 2 * c) * (a * K + 4 * (2 * c)) / (32 * K) = rowA (a / 8) (1 / K) n c := by
    unfold rowA; field_simp; ring
  have w2 : 2 * n * (2 * n - 2 * c - 2) * (a * K + 4 * (2 * c) + 8) / (32 * K) = rowA (a / 8) (1 / K) n (c + 1) := by
    unfold rowA; field_simp; ring
  have w3 : (2 * n - 2 * c) * (2 * n + 2 * c) / 4 * (32 * κ / 32 + 32 * κ / 32 / (2 * c / 2) +
      lineV (2 * c) (32 * κ) e / 16) = (n - c) * (n + c) * (κ + κ / c + lineV (2 * c) (32 * κ) e / 16) := by
    rw [show 32 * κ / 32 = κ by ring, show 2 * c / 2 = c by ring]; ring
  rw [w1, w2, w3, show 32 * κ / 32 = κ by ring] at hF'
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (by linarith : 0 ≤ n - c) (by linarith : 0 ≤ n + c))) hW.le
  linarith

/-- The doubled sizes. -/
lemma nL_two (a b : ℕ) : 2 * nL a b = ((a + b + 2 : ℕ) : ℝ) := by unfold nL; push_cast; ring

/-- The scales of the two chains. -/
lemma scale_mid (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607) {G0 G1 : ℝ}
    (e3 : S = 3 → G0 = 1141 ∧ G1 = 1141) (e4 : S = 4 → G0 = 1299 ∧ G1 = 866) :
    0 ≤ g ∧ (∀ x : ℝ, G0 / 1000 ≤ x → g ^ 2 ≤ 8 * (S / 2 : ℝ) * x) ∧
      ∀ ε x : ℝ, 0 ≤ ε → G1 / 1000 * (1 + ε) ≤ x → g ^ 2 * (1 + ε) ≤ 24 * (S / 2 - 1 : ℝ) * x := by
  rcases hS with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := e3 rfl
    rw [h3 rfl]; push_cast
    refine ⟨by norm_num, fun x hx => by linarith, fun ε x h0 hx => by linarith⟩
  · obtain ⟨rfl, rfl⟩ := e4 rfl
    rw [h4 rfl]; push_cast
    refine ⟨by norm_num, fun x hx => by linarith, fun ε x h0 hx => by linarith⟩

/-- The second chain when the second pair has a sum larger by `s - 1`. -/
theorem second_near (hS : S = 3 ∨ S = 4) {g ε : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607)
    (hn : 36 ≤ nL a₂ a₃) (hε : ε = 1 / (3 * nL a₂ a₃))
    (cX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → 2 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ < ((B : ℝ) / 2) ^ 2)
    (fX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → (B : ℝ) / 2 * nL a₂ a₃ / 2 + nL a₂ a₃ ^ 2 / (B / 2) / 4 ≤
      tV1 (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2)) :
    SecondChain S a₂ a₃ a₄ a₅ g ε := by
  obtain ⟨hg0, hg1, hg2⟩ := scale_bounds hS h3 h4
  obtain ⟨n, hn'⟩ : ∃ n, n = nL a₂ a₃ := ⟨_, rfl⟩
  rw [← hn'] at hn hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεn : ε * n = 1 / 3 := by rw [hε]; field_simp
  refine ⟨frU1 S a₂ a₃ a₄ a₅, frW1 S a₂ a₃ a₄ a₅, frame1_link hS cX, fun B h _ => frame1_top hS B h,
    fun B hB => hg2 _ _ hε0.le ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := colX_facts hS hB
  have f1 : _ ≤ frU1 S a₂ a₃ a₄ a₅ (B / 2) - frW1 S a₂ a₃ a₄ a₅ (B / 2) := fX B hB
  rw [← hn'] at f1
  generalize (B : ℝ) / 2 = c at *
  generalize frU1 S a₂ a₃ a₄ a₅ c - frW1 S a₂ a₃ a₄ a₅ c = V at *
  have hc0 : 0 < c := by linarith
  have h1 : 3.54 * n ≤ c * n / 2 + n ^ 2 / c / 4 := by
    rw [show c * n / 2 + n ^ 2 / c / 4 = (n * (2 * c ^ 2 + n)) / (4 * c) by field_simp; ring, le_div_iff₀ (by positivity)]
    have : 0 ≤ 2 * c ^ 2 + n - 14.16 * c := by nlinarith [sq_nonneg (c - 3.54)]
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left (h1.trans f1) hε0.le
  have h4 : ε ≤ 1 / 108 := by
    by_contra h; push Not at h; nlinarith
  have h3 : ε * (3.54 * n) = 1.18 := by linear_combination 3.54 * hεn
  linarith

end VolumeGap
