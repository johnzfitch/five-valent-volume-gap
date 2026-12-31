/-
"A Uniform Volume Gap at Equal Weights", Section 6: the inequalities between real variables behind Lemma 6.1.
Nothing in this file mentions the spins.
-/
import UniformGap.Scales

namespace UniformGap

/-- The profile as a product. -/
lemma profile_factor {U t : ℝ} (ht : 1 < t) :
    profile U t = (U - t) * (1 + U / t) * (1 + U ^ 2 / (t ^ 2 - 1)) := by
  have h1 : t ≠ 0 := by positivity
  have h2 : t ^ 2 - 1 ≠ 0 := by nlinarith
  unfold profile
  field_simp
  ring

lemma sq_div_le {U t κ : ℝ} (hU : 0 ≤ U) (ht : 3 / 2 ≤ t) (hκ : U ≤ κ * t) :
    U ^ 2 / (t ^ 2 - 1) ≤ 9 / 5 * κ ^ 2 := by
  rw [div_le_iff₀ (by nlinarith)]
  have h1 : U ^ 2 ≤ (κ * t) ^ 2 := pow_le_pow_left₀ hU hκ 2
  have h2 : 0 ≤ κ ^ 2 * (4 * t ^ 2 - 9) := mul_nonneg (sq_nonneg _) (by nlinarith)
  nlinarith

/-- An upper bound for the profile below its zero. -/
lemma profile_le {U t κ D : ℝ} (hU : 0 ≤ U) (ht : 3 / 2 ≤ t) (hκ : U ≤ κ * t) (hD : 0 ≤ D)
    (hUD : U - t ≤ D) : profile U t ≤ D * ((1 + κ) * (1 + 9 / 5 * κ ^ 2)) := by
  have ht0 : 0 < t := by linarith
  have h1 := sq_div_le hU ht hκ
  have h2 : U / t ≤ κ := by rwa [div_le_iff₀ ht0]
  have h3 : 0 ≤ U / t := by positivity
  have h4 : 0 ≤ U ^ 2 / (t ^ 2 - 1) := div_nonneg (sq_nonneg _) (by nlinarith)
  rw [profile_factor (by linarith), mul_assoc]
  exact mul_le_mul hUD (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
    (by positivity) hD

/-- The correction term of the square identity is at least `-1`. -/
lemma square_corr {U t : ℝ} (ht : 3 / 2 ≤ t) :
    -1 ≤ U ^ 2 * (U ^ 2 - t ^ 2) / (t ^ 2 * (t ^ 2 - 1)) := by
  have h2 : 0 < t ^ 2 - 1 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (U ^ 2 - t ^ 2 / 2), mul_nonneg (sq_nonneg t) (by nlinarith : 0 ≤ t ^ 2 - 9 / 4)]

/-- The second coordinate of `𝒟`. -/
lemma second_ge {U t : ℝ} (ht : 3 / 2 ≤ t) :
    (t - U ^ 2 / t) ^ 2 - 1 ≤ 2 * (t ^ 2 - U ^ 2) + t * profile U t := by
  rw [square_identity (by linarith)]
  linarith [square_corr (U := U) ht]

lemma sq_sub_factor {U t : ℝ} (ht : 0 < t) :
    (t - U ^ 2 / t) ^ 2 = (U - t) ^ 2 * (1 + U / t) ^ 2 := by
  field_simp; ring

lemma sq_le_sq_factor {U t : ℝ} (hU : 0 ≤ U) (ht : 0 < t) :
    (U - t) ^ 2 ≤ (t - U ^ 2 / t) ^ 2 := by
  rw [sq_sub_factor ht]
  have : 0 ≤ U / t := by positivity
  nlinarith [sq_nonneg (U - t), mul_nonneg (sq_nonneg (U - t)) (by positivity : 0 ≤ U / t * (2 + U / t))]

/-- The first coordinate of `𝒟`, an upper bound for its negative with the ratio `κ`. -/
lemma first_le {U t κ D : ℝ} (hU : 0 ≤ U) (ht : 3 / 2 ≤ t) (hκ : U ≤ κ * t) (hκ1 : 1 ≤ κ)
    (h1 : U - t ≤ D) (h2 : t - U ≤ D) :
    2 * (t ^ 2 - U ^ 2) + t * profile U t ≤
      (1 + κ) ^ 2 * D ^ 2 + 9 / 5 * κ ^ 2 * (1 + κ) * (D / t) := by
  have ht0 : 0 < t := by linarith
  have hD : 0 ≤ D := by linarith
  have h3 : U / t ≤ κ := by rwa [div_le_iff₀ ht0]
  have h4 : 0 ≤ U / t := by positivity
  rw [square_identity (by linarith), sq_sub_factor ht0]
  have h5 : (U - t) ^ 2 ≤ D ^ 2 := by nlinarith
  have h6 : (1 + U / t) ^ 2 ≤ (1 + κ) ^ 2 := by nlinarith
  have h7 : (U - t) ^ 2 * (1 + U / t) ^ 2 ≤ D ^ 2 * (1 + κ) ^ 2 :=
    mul_le_mul h5 h6 (by positivity) (by positivity)
  have h8 := sq_div_le hU ht hκ
  have h9 : 0 ≤ U ^ 2 / (t ^ 2 - 1) := div_nonneg (sq_nonneg _) (by nlinarith)
  have h10 : U ^ 2 * (U ^ 2 - t ^ 2) / (t ^ 2 * (t ^ 2 - 1)) =
      U ^ 2 / (t ^ 2 - 1) * ((1 + U / t) * ((U - t) / t)) := by
    have : t ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  have h11 : (U - t) / t ≤ D / t := by gcongr
  have h12 : 0 ≤ D / t := by positivity
  have h13 : (1 + U / t) * ((U - t) / t) ≤ (1 + κ) * (D / t) := by
    calc (1 + U / t) * ((U - t) / t) ≤ (1 + U / t) * (D / t) := by gcongr
      _ ≤ _ := by gcongr
  have h14 : U ^ 2 / (t ^ 2 - 1) * ((1 + U / t) * ((U - t) / t)) ≤
      9 / 5 * κ ^ 2 * ((1 + κ) * (D / t)) := by
    calc _ ≤ U ^ 2 / (t ^ 2 - 1) * ((1 + κ) * (D / t)) := by gcongr
      _ ≤ _ := by gcongr
  rw [h10]
  linarith

/-- `Y ≤ 6(Q - w) + 8 V` for `Q ≥ w ≥ 3/2`. -/
lemma profile_le_V {U t : ℝ} (ht : 3 / 2 ≤ t) (hU : t ≤ U) :
    profile U t ≤ 6 * (U - t) + 8 * ((U - t) ^ 2 / t * (1 + U ^ 2 / t ^ 2)) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨v, rfl⟩ : ∃ v, U = v * t := ⟨U / t, by field_simp⟩
  have hv : 1 ≤ v := by by_contra h; push Not at h; nlinarith
  have h1 := sq_div_le (by nlinarith) ht (le_refl (v * t))
  rw [profile_factor (by linarith)]
  have e1 : v * t / t = v := by field_simp
  have e2 : (v * t) ^ 2 / t ^ 2 = v ^ 2 := by field_simp
  have e3 : (v * t - t) ^ 2 / t = t * (v - 1) ^ 2 := by field_simp
  rw [e1, e2, e3]
  have h2 : 0 ≤ (v * t - t) * (1 + v) := by
    have : v * t - t = t * (v - 1) := by ring
    rw [this]; exact mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith)
  have h3 : (v * t - t) * (1 + v) * (1 + (v * t) ^ 2 / (t ^ 2 - 1)) ≤
      (v * t - t) * (1 + v) * (1 + 9 / 5 * v ^ 2) := by gcongr
  have h4 : (1 + v) * (1 + 9 / 5 * v ^ 2) ≤ 6 + 8 * (v - 1) * (1 + v ^ 2) := by
    nlinarith [sq_nonneg (v - 1), mul_nonneg (sub_nonneg.2 hv) (sq_nonneg (v - 1))]
  have h5 : 0 ≤ t * (v - 1) := mul_nonneg ht0.le (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h4 h5]

/-- `-Y ≤ 6(w - Q)` for `Q ≤ w`, `w ≥ 3/2`. -/
lemma neg_profile_le {U t : ℝ} (ht : 3 / 2 ≤ t) (hU0 : 0 ≤ U) (hU : U ≤ t) :
    -profile U t ≤ 6 * (t - U) := by
  have ht0 : 0 < t := by linarith
  have h1 := sq_div_le (κ := 1) hU0 ht (by linarith)
  have h2 : U / t ≤ 1 := by rw [div_le_iff₀ ht0]; linarith
  have h3 : 0 ≤ U / t := by positivity
  have h4 : 0 ≤ U ^ 2 / (t ^ 2 - 1) := div_nonneg (sq_nonneg _) (by nlinarith)
  rw [profile_factor (by linarith)]
  have h5 : (1 + U / t) * (1 + U ^ 2 / (t ^ 2 - 1)) ≤ 2 * (1 + 9 / 5) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hU)]

/-- The profile keeps the sign of `U - t`. -/
lemma profile_nonneg {U t : ℝ} (ht : 1 < t) (hU : t ≤ U) : 0 ≤ profile U t := by
  have h4 : 0 ≤ U ^ 2 / (t ^ 2 - 1) := div_nonneg (sq_nonneg _) (by nlinarith)
  have : 0 ≤ U / t := div_nonneg (by linarith) (by linarith)
  rw [profile_factor ht]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

lemma profile_nonpos {U t : ℝ} (ht : 1 < t) (hU0 : 0 ≤ U) (hU : U ≤ t) : profile U t ≤ 0 := by
  have h4 : 0 ≤ U ^ 2 / (t ^ 2 - 1) := div_nonneg (sq_nonneg _) (by nlinarith)
  have : 0 ≤ U / t := div_nonneg (by linarith) (by linarith)
  rw [profile_factor ht, mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))

lemma neg_le_profile {U t : ℝ} (ht : 1 < t) (hU : 1 ≤ U) : -t ≤ profile U t := by
  unfold profile
  have : 0 ≤ U ^ 2 * (U ^ 2 - 1) / (t * (t ^ 2 - 1)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (mul_nonneg (by linarith) (by nlinarith))
  linarith

/-- `V' ≤ 32 V + 160` for adjacent points. -/
lemma V_adjacent {Q w w' : ℝ} (hw : 1 ≤ w) (hw' : 1 ≤ w') (h1 : w - 1 ≤ w') (h2 : w' ≤ w + 1)
    (hQ : w' ≤ Q) :
    (Q - w') ^ 2 / w' * (1 + Q ^ 2 / w' ^ 2) ≤
      32 * ((Q - w) ^ 2 / w * (1 + Q ^ 2 / w ^ 2)) + 160 := by
  have hw2 : w ≤ 2 * w' := by linarith
  have hw0 : 0 < w := by linarith
  have hw0' : 0 < w' := by linarith
  have hV : 0 ≤ (Q - w) ^ 2 / w * (1 + Q ^ 2 / w ^ 2) := by positivity
  rcases le_or_gt 1 (|Q - w|) with h | h
  · have h3 : (Q - w') ^ 2 ≤ 4 * (Q - w) ^ 2 := by
      rcases le_abs.1 h with h | h <;> nlinarith
    have h4 : (Q - w') ^ 2 / w' ≤ 4 * (Q - w) ^ 2 / (w / 2) :=
      div_le_div₀ (by positivity) h3 (by positivity) (by linarith)
    have h5 : Q ^ 2 / w' ^ 2 ≤ Q ^ 2 / (w / 2) ^ 2 := by gcongr; linarith
    have e4 : 4 * (Q - w) ^ 2 / (w / 2) = 8 * ((Q - w) ^ 2 / w) := by field_simp; ring
    have e5 : Q ^ 2 / (w / 2) ^ 2 = 4 * (Q ^ 2 / w ^ 2) := by field_simp; ring
    have h6 : 0 ≤ (Q - w) ^ 2 / w := by positivity
    have h7 : 0 ≤ Q ^ 2 / w ^ 2 := by positivity
    calc _ ≤ 8 * ((Q - w) ^ 2 / w) * (1 + 4 * (Q ^ 2 / w ^ 2)) := by
          rw [← e4, ← e5]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg h6 h7]
  · obtain ⟨h3, h4⟩ := abs_lt.1 h
    have h5 : (Q - w') ^ 2 / w' ≤ 4 := by
      rw [div_le_iff₀ hw0']; nlinarith
    have h6 : Q ^ 2 / w' ^ 2 ≤ 9 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have : (Q - w') ^ 2 / w' * (1 + Q ^ 2 / w' ^ 2) ≤ 4 * (1 + 9) := by gcongr
    linarith

/-- The terms with `X'` and with `Y'` in (28), and the square of `q' = Q - w'`, added up. -/
lemma near_combine {g D u r S : ℝ} (hg : g = 1 / 2 ∨ g = 1 / 16) (hD : 1 ≤ D) (hu : 1 ≤ u) (hr : 0 ≤ r)
    (hS : S = 150 * D ∨ S = 8000 * D ∧ r ≤ 3 * D) :
    (11 * u + g * r) * S + 12 * D * r - g * r ^ 2 ≤ 12036 * D ^ 2 + 88000 * (u * D) := by
  have huD : 0 ≤ u * D := by positivity
  rcases hS with rfl | ⟨rfl, h⟩
  · rcases hg with rfl | rfl
    · nlinarith [sq_nonneg (87 * D - r)]
    · nlinarith [sq_nonneg (171 * D - r), sq_nonneg D]
  · have h1 : D * r ≤ 3 * D ^ 2 := by nlinarith
    have h2 : 0 ≤ D * r := by positivity
    rcases hg with rfl | rfl <;> nlinarith [sq_nonneg r]

/-- The loss with `Y'` in (28). -/
lemma near_costY {P Q z w g ab be D u V r : ℝ} (hQ : 0 ≤ Q)
    (hw : 3 / 2 ≤ w) (hg : g = 1 / 2 ∨ g = 1 / 16) (hD : 1 ≤ D)
    (h1 : P - z ≤ D) (h2 : z - P ≤ 1) (hu : 1 ≤ u) (hbe1 : 1 ≤ be)
    (hbe2 : be ≤ 4 * u) (hab0 : 0 ≤ ab) (hab1 : be - (2 - g) * (P - z) + g * (Q - w) ≤ ab)
    (hab2 : ab ≤ max 0 (be - (2 - g) * (P - z) + g * (Q - w)) + 1) (hV0 : 0 ≤ V)
    (hV : w ≤ Q → profile Q w ≤ 6 * (Q - w) + 256 * V + 1280) (hr0 : 0 ≤ r)
    (hrc : r = Q - w ∨ r = 0 ∧ Q - w < 0) :
    -((ab - be) * profile Q w) ≤ 12 * D * r + 1024 * (min u D * V) + 5120 * u + 864 := by
  have hg0 : 0 < g := by rcases hg with rfl | rfl <;> norm_num
  have hg1 : g ≤ 1 / 2 := by rcases hg with rfl | rfl <;> norm_num
  have hmV : 0 ≤ min u D * V := mul_nonneg (le_min (by linarith) (by linarith)) hV0
  have hDr : 0 ≤ D * r := by positivity
  rcases le_or_gt w Q with h | h
  · have hr : r = Q - w := by
      rcases hrc with h3 | h3
      · exact h3
      · linarith [h3.2]
    have hY0 := profile_nonneg (by linarith : 1 < w) h
    have hY := hV h
    have h3 : be - ab ≤ 2 * D := by
      have e1 : (2 - g) * (P - z) ≤ (2 - g) * D := mul_le_mul_of_nonneg_left h1 (by linarith)
      have e2 : 0 ≤ g * D := by positivity
      have e3 : 0 ≤ g * (Q - w) := mul_nonneg hg0.le (by linarith)
      linarith
    have h4 : be - ab ≤ 4 * u := by linarith
    have e0 : -((ab - be) * profile Q w) = (be - ab) * profile Q w := by ring
    rw [e0]
    rcases le_or_gt be ab with h5 | h5
    · have := mul_nonneg (sub_nonneg.2 h5) hY0
      linarith
    · have h6 : (be - ab) * profile Q w ≤ (be - ab) * (6 * r + 256 * V + 1280) :=
        mul_le_mul_of_nonneg_left (by rw [hr]; exact hY) (by linarith)
      have h7 : (be - ab) * r ≤ 2 * D * r := mul_le_mul_of_nonneg_right h3 hr0
      have h8 : (be - ab) * V ≤ 4 * (min u D * V) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hV0
        rcases min_cases u D with h | h <;> rw [h.1] <;> linarith
      linarith
  · have hY0 := profile_nonpos (by linarith : 1 < w) hQ h.le
    have hY := neg_profile_le hw hQ h.le
    have e0 : -((ab - be) * profile Q w) = (ab - be) * -profile Q w := by ring
    rw [e0]
    rcases le_or_gt ab be with h5 | h5
    · have := mul_nonneg (sub_nonneg.2 h5) (neg_nonneg.2 hY0)
      linarith
    · have h6 : 0 < be - (2 - g) * (P - z) + g * (Q - w) := by
        by_contra h7
        rw [max_eq_left (not_lt.1 h7)] at hab2
        linarith
      rw [max_eq_right h6.le] at hab2
      have h8 : (2 - g) * (z - P) ≤ (2 - g) * 1 := mul_le_mul_of_nonneg_left h2 (by linarith)
      have h12 : 0 ≤ g * (w - Q) := mul_nonneg hg0.le (by linarith)
      have h9 : g * (w - Q) ≤ 3 := by linarith
      have h10 : ab - be ≤ 3 := by linarith
      have h11 : w - Q ≤ 48 := by rcases hg with rfl | rfl <;> linarith
      have : (ab - be) * -profile Q w ≤ 3 * (6 * 48) :=
        mul_le_mul h10 (by linarith) (by linarith) (by norm_num)
      linarith

/-- **Lemma 6.1** at one adjacent source, for `w' ≥ 3/2`, in real variables: `X' = V_P(z)`, `Y' = V_Q(w)`,
`ab` is the average after clipping, `be = H - d'`, `g = 1 - τ`, `D = δ + 1`. -/
lemma near_real {P Q z w g θ ab be D u V M : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hz : 3 / 2 ≤ z)
    (hw : 3 / 2 ≤ w) (hg : g = 1 / 2 ∨ g = 1 / 16) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 - g) (hD : 1 ≤ D)
    (h1 : P - z ≤ D) (h2 : z - P ≤ 1) (hκ : P ≤ 16 * z) (hu : 1 ≤ u) (hM : 0 ≤ M) (hbe1 : 1 ≤ be)
    (hbe2 : be ≤ 4 * u) (hab0 : 0 ≤ ab) (hab1 : be - (2 - g) * (P - z) + g * (Q - w) ≤ ab)
    (hab2 : ab ≤ max 0 (be - (2 - g) * (P - z) + g * (Q - w)) + 1) (hV0 : 0 ≤ V)
    (hV : w ≤ Q → profile Q w ≤ 6 * (Q - w) + 256 * V + 1280) (hcase : P ≤ 4 * z ∨ Q - w ≤ 3 * D) :
    -((1 - θ) * (M + 2 * (P ^ 2 - z ^ 2 + w ^ 2 - Q ^ 2) - z * profile P z + w * profile Q w) -
        (ab + be) * profile P z + (ab - be) * profile Q w) ≤
      18036 * D ^ 2 + 88000 * (u * D) + 1024 * (min u D * V) + 5120 * u + 865 := by
  have hg0 : 0 < g := by rcases hg with rfl | rfl <;> norm_num
  have hg1 : g ≤ 1 / 2 := by rcases hg with rfl | rfl <;> norm_num
  have hz0 : 0 < z := by linarith
  -- the first coordinate
  have hX1 : 2 * (z ^ 2 - P ^ 2) + z * profile P z ≤ 6000 * D ^ 2 := by
    have h := first_le (κ := 16) hP hz hκ (by norm_num) h1 (by linarith)
    have h3 : D / z ≤ 2 / 3 * D := by rw [div_le_iff₀ hz0]; nlinarith
    nlinarith
  -- the second coordinate
  have hY1 : (Q - w) ^ 2 - 1 ≤ 2 * (w ^ 2 - Q ^ 2) + w * profile Q w := by
    linarith [second_ge (U := Q) hw, sq_le_sq_factor hQ (by linarith : 0 < w)]
  have hA : -((1 - θ) * (M + 2 * (P ^ 2 - z ^ 2 + w ^ 2 - Q ^ 2) - z * profile P z +
      w * profile Q w)) ≤ 6000 * D ^ 2 + 1 - g * (Q - w) ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_left hX1 (by linarith : 0 ≤ 1 - θ)
    have e2 := mul_le_mul_of_nonneg_left hY1 (by linarith : 0 ≤ 1 - θ)
    have e3 : 0 ≤ (1 - θ) * M := mul_nonneg (by linarith) hM
    have e4 : 0 ≤ θ * (6000 * D ^ 2) := by positivity
    have e5 : 0 ≤ (1 - θ - g) * (Q - w) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  -- the coefficient of `X'`
  obtain ⟨r, hr0, hrq, hr2, hrc⟩ : ∃ r : ℝ, 0 ≤ r ∧ Q - w ≤ r ∧ r ^ 2 ≤ (Q - w) ^ 2 ∧
      (r = Q - w ∨ r = 0 ∧ Q - w < 0) := by
    rcases le_or_gt 0 (Q - w) with h | h
    · exact ⟨Q - w, h, le_rfl, le_rfl, Or.inl rfl⟩
    · exact ⟨0, le_rfl, h.le, by simpa using sq_nonneg (Q - w), Or.inr ⟨rfl, h⟩⟩
  have hgr : g * (Q - w) ≤ g * r := by gcongr
  have hgr0 : 0 ≤ g * r := by positivity
  have hcoef : ab + be ≤ 11 * u + g * r := by
    have : max 0 (be - (2 - g) * (P - z) + g * (Q - w)) ≤ be + 2 - g + g * r := by
      apply max_le
      · linarith
      · nlinarith
    linarith
  have hB : ∀ S : ℝ, 0 ≤ S → profile P z ≤ S → (ab + be) * profile P z ≤ (11 * u + g * r) * S := by
    intro S hS h
    calc (ab + be) * profile P z ≤ (ab + be) * S := by gcongr
      _ ≤ _ := by gcongr
  have hBS : ∃ S : ℝ, (S = 150 * D ∨ S = 8000 * D ∧ r ≤ 3 * D) ∧
      (ab + be) * profile P z ≤ (11 * u + g * r) * S := by
    rcases hcase with h | h
    · refine ⟨150 * D, Or.inl rfl, hB _ (by positivity) ?_⟩
      have := profile_le (κ := 4) hP hz h (by linarith) h1
      nlinarith
    · refine ⟨8000 * D, Or.inr ⟨rfl, ?_⟩, hB _ (by positivity) ?_⟩
      · rcases hrc with h3 | h3
        · linarith
        · linarith [h3.1]
      · have := profile_le (κ := 16) hP hz hκ (by linarith) h1
        nlinarith
  -- the coefficient of `Y'`
  have hC := near_costY hQ hw hg hD h1 h2 hu hbe1 hbe2 hab0 hab1 hab2 hV0 hV hr0 hrc
  obtain ⟨S, hS, hBS⟩ := hBS
  have hE := near_combine hg hD hu hr0 hS
  have hF : g * r ^ 2 ≤ g * (Q - w) ^ 2 := by gcongr
  linarith

/-- The same at the source with `w' = 1`, where `Q = 1` and `be = 1`. Here `Y ≥ 0` is arbitrary. -/
lemma near_real_one {P z g θ ab D u V M Y : ℝ} (hP : 0 ≤ P) (hz : 3 / 2 ≤ z)
    (hg : g = 1 / 2 ∨ g = 1 / 16) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 - g) (hD : 1 ≤ D)
    (h1 : P - z ≤ D) (h2 : z - P ≤ 1) (hκ : P ≤ 16 * z) (hu : 1 ≤ u) (hM : 0 ≤ M)
    (hab1 : θ ≤ ab) (hab2 : ab ≤ max 0 (1 - (2 - g) * (P - z)) + 1) (hV0 : 0 ≤ V) (hY : 0 ≤ Y) :
    -((1 - θ) * (M + 2 * (P ^ 2 - z ^ 2) - z * profile P z + Y) -
        (ab + 1) * profile P z + (ab - 1) * Y) ≤
      18036 * D ^ 2 + 88000 * (u * D) + 1024 * (min u D * V) + 5120 * u + 865 := by
  have hg0 : 0 < g := by rcases hg with rfl | rfl <;> norm_num
  have hg1 : g ≤ 1 / 2 := by rcases hg with rfl | rfl <;> norm_num
  have hz0 : 0 < z := by linarith
  have hX1 : 2 * (z ^ 2 - P ^ 2) + z * profile P z ≤ 6000 * D ^ 2 := by
    have h := first_le (κ := 16) hP hz hκ (by norm_num) h1 (by linarith)
    have h3 : D / z ≤ 2 / 3 * D := by rw [div_le_iff₀ hz0]; nlinarith
    nlinarith
  have hmV : 0 ≤ min u D * V := mul_nonneg (le_min (by linarith) (by linarith)) hV0
  have e1 := mul_le_mul_of_nonneg_left hX1 (by linarith : 0 ≤ 1 - θ)
  have e3 : 0 ≤ (1 - θ) * M := mul_nonneg (by linarith) hM
  have e4 : 0 ≤ θ * (6000 * D ^ 2) := by positivity
  have e5 : 0 ≤ (ab - θ) * Y := mul_nonneg (by linarith) hY
  have hab3 : ab ≤ 4 := by
    have : max 0 (1 - (2 - g) * (P - z)) ≤ 3 := max_le (by norm_num) (by nlinarith)
    linarith
  have hX := profile_le (κ := 16) hP hz hκ (by linarith) h1
  have e6 : (ab + 1) * profile P z ≤ 5 * (8000 * D) := by
    calc (ab + 1) * profile P z ≤ (ab + 1) * (8000 * D) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := by gcongr; linarith
  have e7 : D ≤ u * D := by nlinarith
  nlinarith [sq_nonneg D]

/-- The numbers of (29) from the sum of the losses. -/
lemma near_total {δ u V : ℝ} (hδ : 0 ≤ δ) (hu : 1 ≤ u) (hV0 : 0 ≤ V) :
    18036 * (δ + 1) ^ 2 + 88000 * (u * (δ + 1)) + 1024 * (min u (δ + 1) * V) + 5120 * u + 865 ≤
      2 * (5 * 10 ^ 4 * (1 + δ ^ 2 + u * (δ + 1) + min u (δ + 1) * V)) := by
  have hmV : 0 ≤ min u (δ + 1) * V := mul_nonneg (le_min (by linarith) (by linarith)) hV0
  nlinarith [sq_nonneg (δ - 1), mul_nonneg (by linarith : 0 ≤ u) hδ]

end UniformGap
