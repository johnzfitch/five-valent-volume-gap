/-
"The Volume Gap at Five-Valent Vertices", Appendix F: the errors of the links and of the rows.
-/
import VolumeGap.EqualWeightsBounded

namespace VolumeGap

open Matrix Finset Module.End ThreeSpin

/-- The error of a link of the first kind; the upper end is `(2L, 2g)`. -/
lemma linkX_error {K b c S : ℕ} {e : ℚ} (h : CheckX K e) (he : 0 ≤ e) (hK : 2 * K ^ 2 + 8 * K + 2 ≤ S)
    (hb : 1 ≤ b) (hbK : b ≤ K) (hc : 1 ≤ c) (hcK : c ≤ K) (hbc : (b + c) % 2 = 0) {L g : ℤ}
    (hL : 1 ≤ L) (hL' : 2 * L ≤ b + c) (h1 : g ≤ L) (h2 : -g ≤ L) :
    |gridX S b c (2 * L, 2 * g + S) - S * rayX b c (2 * L, 2 * g)| ≤ e := by
  have h0 := h b (mem_Icc.2 ⟨hb, hbK⟩) c (mem_Icc.2 ⟨hc, hcK⟩) L (mem_Icc.2 ⟨hL, by omega⟩) hbc hL'
    g (mem_Icc.2 ⟨by omega, h1⟩)
  set t : ℝ := |1 + (g : ℝ)| + 1 / 4 with ht
  have hLK : (L : ℝ) ≤ K := by exact_mod_cast (by omega : L ≤ K)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hg1 : (g : ℝ) ≤ L := by exact_mod_cast h1
  have hg2 : -(g : ℝ) ≤ L := by exact_mod_cast h2
  have hS : 2 * (K : ℝ) ^ 2 + 8 * K + 2 ≤ S := by exact_mod_cast hK
  have hr : 0 ≤ rayX b c (2 * L, 2 * g) := rayX_nonneg _ _ _
  have hy : 0 ≤ (L : ℝ) ^ 2 - (g : ℝ) ^ 2 := by nlinarith
  have eq1 : gridX S b c (2 * L, 2 * g + S) = rayX b c (2 * L, 2 * g) *
      √((((S : ℝ) + 1 + g) ^ 2 - (L : ℝ) ^ 2) / 1) := by
    have e3 : gridF ((S : ℝ) / 2) ((((2 * L : ℤ) : ℝ) - ((2 * g + S : ℤ) : ℝ)) / 2 - 1 / 2) *
        gridG ((S : ℝ) / 2) ((((2 * L : ℤ) : ℝ) + ((2 * g + S : ℤ) : ℝ)) / 2) =
        ((((2 * L : ℤ) : ℝ) / 2) ^ 2 - (((2 * g : ℤ) : ℝ) / 2) ^ 2) *
          ((((S : ℝ) + 1 + g) ^ 2 - (L : ℝ) ^ 2) / 1) := by
      unfold gridF gridG; push_cast; ring
    have hy' : 0 ≤ (((2 * L : ℤ) : ℝ) / 2) ^ 2 - (((2 * g : ℤ) : ℝ) / 2) ^ 2 := by
      push_cast; nlinarith
    unfold gridX rayX
    dsimp only
    rw [e3, Real.sqrt_mul hy', mul_assoc]
  have hr2 : rayX b c (2 * L, 2 * g) ^ 2 = ((linkXQ b c L g : ℚ) : ℝ) ∨ rayX b c (2 * L, 2 * g) = 0 := by
    by_cases hp : 0 ≤ pairLinkSq b c (((2 * L : ℤ) : ℝ) / 2)
    · left
      unfold rayX
      dsimp only
      rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt (by push_cast; nlinarith)]
      unfold pairLinkSq linkXQ
      push_cast
      rw [show 2 * (L : ℝ) / 2 = L by ring, show 2 * (g : ℝ) / 2 = g by ring]
    · right
      unfold rayX
      rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 hp).le, zero_mul]
  have ha1 := abs_nonneg (1 + (g : ℝ))
  have ha2 := le_abs_self (1 + (g : ℝ))
  have ha3 := neg_abs_le (1 + (g : ℝ))
  have ha4 : |1 + (g : ℝ)| ≤ 1 + L := abs_le.2 ⟨by linarith, by linarith⟩
  have ha5 : |1 + (g : ℝ)| ^ 2 = (1 + (g : ℝ)) ^ 2 := sq_abs _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hLK2 : (L : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hLK 2
  have k : |√((((S : ℝ) + 1 + g) ^ 2 - (L : ℝ) ^ 2) / 1) - S| ≤ t := by
    refine abs_sqrt_sub_le one_pos (by positivity) (by rw [ht]; nlinarith) ?_ ?_
    · rw [ht]; nlinarith [mul_nonneg hS0 (sub_nonneg.2 ha2)]
    · rw [ht]; nlinarith [mul_nonneg hS0 (by linarith : 0 ≤ |1 + (g : ℝ)| + (1 + g))]
  rw [eq1, show ∀ r t : ℝ, r * t - S * r = r * (t - S) by intros; ring, abs_mul, abs_of_nonneg hr]
  have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
  refine (mul_le_mul_of_nonneg_left k hr).trans ?_
  rcases hr2 with hr2 | hr2
  · refine le_of_sq_le_sq ?_ he'
    have h0' := (Rat.cast_le (K := ℝ)).2 h0
    push_cast at h0'
    rw [mul_pow, hr2, ht]
    exact h0'
  · rw [hr2, zero_mul]; exact he'

/-- The error of a link of the second kind; the upper end is `(2L, 2g)` and `w = A + M + g`. -/
lemma linkD_error {K S₀ a S a₅ : ℕ} {M : ℤ} {e : ℚ} {L g : ℤ} (h : CheckD K S₀ L e) (he : 0 ≤ e)
    (hS₀ : 2 * K ^ 2 + 8 * K + 2 ≤ S₀) (hS : S₀ ≤ S) (h5 : (a₅ : ℤ) = S - M) (ha : 1 ≤ a) (haK : a ≤ K)
    (hLK : L ≤ K) (h1 : g ≤ L) (h2 : 1 - g ≤ L) {w : ℕ} (hw : 2 * (w : ℤ) = a + M + 2 * g) (hw1 : 1 ≤ w)
    (hwa : w ≤ a) :
    |gridD S a a₅ (2 * L, 2 * g + S) - S * rayY a M (2 * L, 2 * g)| ≤ e := by
  obtain ⟨h0, hU, hD⟩ := h a (mem_Icc.2 ⟨ha, haK⟩) w (mem_Icc.2 ⟨hw1, hwa⟩) g (mem_Icc.2 ⟨by omega, h1⟩)
  set t := errD a w g with ht
  have hM : (M : ℝ) = 2 * w - a - 2 * g := by
    have : (2 * (w : ℤ) : ℝ) = a + M + 2 * g := by exact_mod_cast hw
    push_cast at this; linarith
  have h5' : (a₅ : ℝ) = S - M := by exact_mod_cast h5
  have hLKr : (L : ℝ) ≤ K := by exact_mod_cast hLK
  have hg1 : (g : ℝ) ≤ L := by exact_mod_cast h1
  have hg2 : 1 - (g : ℝ) ≤ L := by exact_mod_cast h2
  have hwr : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hwar : (w : ℝ) ≤ a := by exact_mod_cast hwa
  have haKr : (a : ℝ) ≤ K := by exact_mod_cast haK
  have hSr : 2 * (K : ℝ) ^ 2 + 8 * K + 2 ≤ S := by exact_mod_cast hS₀.trans hS
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hr : 0 ≤ rayY a M (2 * L, 2 * g) := rayY_nonneg _ _ _
  have ht0 : 0 ≤ t := by rw [ht]; unfold errD; positivity
  have htK : (t : ℝ) ≤ S := by
    rw [ht]; unfold errD; push_cast
    have : |1 - (w : ℝ) + a / 2 + g| ≤ 3 * K + 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  have hV : 0 < ((S : ℝ) + 2 * g - 1) * (S + 2 * g + 1) := mul_pos (by nlinarith) (by nlinarith)
  -- the inequalities of the squares
  have hx : (0 : ℚ) ≤ (S : ℚ) - S₀ := sub_nonneg.2 (by exact_mod_cast hS)
  have hU' := prod_le_of_sym4Le hU hx
  have hD' := prod_le_of_sym4Le hD hx
  have k : |√(((S : ℝ) - (L - g)) * (S + 1 + (L + g)) * ((S + a + 1 - w + 2 * g) * (S + 2 * g - w)) /
      (((S : ℝ) + 2 * g - 1) * (S + 2 * g + 1))) - S| ≤ t := by
    refine abs_sqrt_sub_le hV (by exact_mod_cast ht0) htK ?_ ?_
    · have : ((S : ℚ) - (L - g)) * (S + 1 + (L + g)) * ((S + a + 1 - w + 2 * g) * (S + 2 * g - w)) ≤
          (S + t) ^ 2 * (((S : ℚ) + 2 * g - 1) * (S + 2 * g + 1)) := by
        convert hU' using 1 <;> ring
      exact_mod_cast this
    · have : (S - t) ^ 2 * (((S : ℚ) + 2 * g - 1) * (S + 2 * g + 1)) ≤
          ((S : ℚ) - (L - g)) * (S + 1 + (L + g)) * ((S + a + 1 - w + 2 * g) * (S + 2 * g - w)) := by
        convert hD' using 1 <;> ring
      exact_mod_cast this
  have hy1 : 0 ≤ ((a : ℝ) / 2 + 1 - (M : ℝ) / 2 - ((2 * g : ℤ) : ℝ) / 2) *
      ((a : ℝ) / 2 + (M : ℝ) / 2 + ((2 * g : ℤ) : ℝ) / 2) := by
    rw [hM]; push_cast; exact mul_nonneg (by linarith) (by linarith)
  have hy2 : 0 ≤ ((((2 * L : ℤ) : ℝ) + ((2 * g : ℤ) : ℝ)) / 2) *
      ((((2 * L : ℤ) : ℝ) - ((2 * g : ℤ) : ℝ)) / 2 + 1) := by
    push_cast; exact mul_nonneg (by linarith) (by linarith)
  have hy3 : 0 ≤ ((S : ℝ) - (L - g)) * (S + 1 + (L + g)) := mul_nonneg (by nlinarith) (by nlinarith)
  have e1 : pairLinkSq a a₅ (((2 * g + S : ℤ) : ℝ) / 2) =
      (((a : ℝ) / 2 + 1 - (M : ℝ) / 2 - ((2 * g : ℤ) : ℝ) / 2) *
        ((a : ℝ) / 2 + (M : ℝ) / 2 + ((2 * g : ℤ) : ℝ) / 2)) *
        (((S : ℝ) + a + 1 - w + 2 * g) * (S + 2 * g - w) / (((S : ℝ) + 2 * g - 1) * (S + 2 * g + 1))) := by
    unfold pairLinkSq
    rw [h5', hM, ← mul_div_assoc]
    push_cast
    congr 1 <;> ring
  have e2 : gridF ((S : ℝ) / 2) ((((2 * L : ℤ) : ℝ) - ((2 * g + S : ℤ) : ℝ)) / 2 + 1 / 2) *
      gridG ((S : ℝ) / 2) ((((2 * L : ℤ) : ℝ) + ((2 * g + S : ℤ) : ℝ)) / 2) =
      ((((2 * L : ℤ) : ℝ) + ((2 * g : ℤ) : ℝ)) / 2) * ((((2 * L : ℤ) : ℝ) - ((2 * g : ℤ) : ℝ)) / 2 + 1) *
        (((S : ℝ) - (L - g)) * (S + 1 + (L + g))) := by
    unfold gridF gridG; push_cast; ring
  have eq1 : gridD S a a₅ (2 * L, 2 * g + S) = rayY a M (2 * L, 2 * g) *
      √(((S : ℝ) - (L - g)) * (S + 1 + (L + g)) * ((S + a + 1 - w + 2 * g) * (S + 2 * g - w)) /
        (((S : ℝ) + 2 * g - 1) * (S + 2 * g + 1))) := by
    rw [mul_div_assoc, Real.sqrt_mul hy3]
    unfold gridD rayY
    dsimp only
    rw [e1, e2, Real.sqrt_mul hy1, Real.sqrt_mul hy2]
    ring
  have hr2 : rayY a M (2 * L, 2 * g) ^ 2 = ((linkDQ a w L g : ℚ) : ℝ) := by
    unfold rayY
    dsimp only
    rw [mul_pow, Real.sq_sqrt hy1, Real.sq_sqrt hy2, hM]
    unfold linkDQ
    push_cast; ring
  rw [eq1, show ∀ r t : ℝ, r * t - S * r = r * (t - S) by intros; ring, abs_mul, abs_of_nonneg hr]
  refine (mul_le_mul_of_nonneg_left k hr).trans (le_of_sq_le_sq ?_ (by exact_mod_cast he))
  rw [mul_pow, hr2]
  exact_mod_cast h0

end VolumeGap
