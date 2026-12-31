/-
"A Uniform Volume Gap at Equal Weights", Section 7.4: the weight of the source multiplier at a neighbour of a lower site, as
inequalities between real numbers. `z`, `w` are the coordinates of the neighbouring source, `θ` and `ab` the centred slope and
average of `α₀`, and `be = β₀`.
-/
import UniformGap.CornerReal
import UniformGap.MiddleSmall

namespace UniformGap

/-- The facts at a source next to a lower site: equation (28). -/
structure MidNbr (A h P Q M τ z w X Y D θ ab be L W2 : ℝ) : Prop where
  hP : P = A - 1 / 2
  hτ : 1 / 2 ≤ τ
  hτ1 : τ ≤ 1
  hz : 3 / 2 ≤ z
  hw : 3 / 2 ≤ w ∧ Y = profile Q w ∨ w = 1 ∧ Q = 1 ∧ 0 ≤ Y
  hX : X = profile P z
  hD : D = M + 2 * (P ^ 2 - z ^ 2 + w ^ 2 - Q ^ 2) - z * X + w * Y
  hzw : |w - z| ≤ h
  hzw' : h + 3 / 2 ≤ z + w
  hbe : be = h + 1 / 2 - (z - w)
  hbe1 : 1 ≤ be
  hbe2 : be ≤ 2 * h
  hL : L = be - (1 + τ) * (P - z) + (1 - τ) * (Q - w)
  θ0 : 0 ≤ θ
  θ1 : θ ≤ 1
  θab : θ ≤ ab
  hab : ab ≤ max 0 (L + τ)
  hW : W2 = (1 - θ) * D - (ab + be) * X + (ab - be) * Y
  hQ : 1 ≤ Q
  hM : 0 ≤ M

namespace MidNbr

variable {A h P Q M τ z w X Y D θ ab be L W2 : ℝ} (N : MidNbr A h P Q M τ z w X Y D θ ab be L W2)
include N

lemma w1 : 1 ≤ w := by rcases N.hw with h | h <;> linarith [h.1]

lemma h1 : 1 / 2 ≤ h := by linarith [N.hbe1, N.hbe2]

/-- If the line is negative at the neighbour, only `β` is left. -/
lemma zero (hL : L + τ ≤ 0) : W2 = D - be * (X + Y) := by
  have h1 := N.hab; rw [max_eq_left hL] at h1
  have h2 : ab = 0 := le_antisymm h1 (N.θ0.trans N.θab)
  have h3 : θ = 0 := le_antisymm (by linarith [N.θab]) N.θ0
  rw [N.hW, h2, h3]; ring

/-- `-𝒟'` as a difference of two squares, with the corrections in (23). -/
lemma D_sq (hw : 3 / 2 ≤ w) {k : ℝ} (hk : 1 ≤ k) (hPk : P ≤ k * z) (hP0 : 0 ≤ P) :
    -D ≤ ((P - Q) * (P + Q) / z + (Q ^ 2 / (z * w) + 1) * (w - z)) * ((P ^ 2 / z - z) + (Q ^ 2 / w - w)) +
      9 / 5 * k ^ 4 + 1 := by
  have hz := N.hz; have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := by linarith
  have hY : Y = profile Q w := by
    rcases N.hw with h | h
    · exact h.2
    · linarith [h.1]
  have h1 := square_identity (U := P) (t := z) (by linarith)
  have h2 := second_ge (U := Q) hw
  have h3 : P ^ 2 * (P ^ 2 - z ^ 2) / (z ^ 2 * (z ^ 2 - 1)) ≤ 9 / 5 * k ^ 4 := by
    have hz2 : 0 < z ^ 2 - 1 := by nlinarith only [hz]
    rw [div_le_iff₀ (by positivity)]
    have h4 : P ^ 2 ≤ (k * z) ^ 2 := by gcongr
    have h5 : P ^ 2 * (P ^ 2 - z ^ 2) ≤ (k * z) ^ 2 * (k * z) ^ 2 := by
      have : P ^ 2 * (P ^ 2 - z ^ 2) ≤ P ^ 2 * P ^ 2 := by gcongr; linarith [sq_nonneg z]
      refine this.trans ?_
      gcongr
    have h6 : (k * z) ^ 2 * (k * z) ^ 2 = k ^ 4 * z ^ 2 * z ^ 2 := by ring
    have h7 : k ^ 4 * z ^ 2 * z ^ 2 ≤ k ^ 4 * z ^ 2 * (9 / 5 * (z ^ 2 - 1)) := by
      gcongr; nlinarith only [hz]
    linarith
  have h4 : ((P - Q) * (P + Q) / z + (Q ^ 2 / (z * w) + 1) * (w - z)) * ((P ^ 2 / z - z) + (Q ^ 2 / w - w)) =
      (z - P ^ 2 / z) ^ 2 - (w - Q ^ 2 / w) ^ 2 := by field_simp; ring
  rw [h4, N.hD, N.hX, hY]
  linarith [N.hM]

/-- The case `σ = 1`, `h < T/32`: the two coordinates cancel. -/
lemma cancel {T d : ℝ} (hL : L + τ ≤ 0) (hw : 3 / 2 ≤ w) (hP1 : 1 ≤ P) (hPz : P ≤ 40 * z) (hQz : Q ≤ 40 * z)
    (hQw : Q ≤ 40 * w) (hT : 1 ≤ T) (hh : 1 ≤ h) (hd : 0 ≤ d) (h1 : |P - z| ≤ 2 * T) (h2 : |Q - w| ≤ 2 * T)
    (h3 : |P - Q| ≤ d + 3 / 2 * h) (hT32 : 32 ≤ T) : -W2 ≤ 2 * 10 ^ 6 * ((h + d) * T) := by
  have hz := N.hz; have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := by linarith
  have hQ := N.hQ
  have hY : Y = profile Q w := by
    rcases N.hw with h | h
    · exact h.2
    · linarith [h.1]
  have hD := N.D_sq hw (by norm_num : (1 : ℝ) ≤ 40) hPz (by linarith)
  have hX' := profile_le (U := P) (D := 2 * T) (by linarith) hz hPz (by linarith) (by linarith [(abs_le.1 h1).2])
  have hY' := profile_le (U := Q) (D := 2 * T) (by linarith) hw hQw (by linarith) (by linarith [(abs_le.1 h2).2])
  rw [← N.hX] at hX'; rw [← hY] at hY'
  have hhT : 1 * 32 ≤ (h + d) * T := by gcongr; linarith
  have hZ : ∀ U t, 0 < t → 0 ≤ U → U ≤ 40 * t → |U - t| ≤ 2 * T → |U ^ 2 / t - t| ≤ 82 * T := by
    intro U t ht hU hUt h
    have h4 : U ^ 2 / t - t = (U - t) * (1 + U / t) := by field_simp; ring
    have h5 : U / t ≤ 40 := by rw [div_le_iff₀ ht]; exact hUt
    have h6 : 0 ≤ U / t := by positivity
    rw [h4, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + U / t)]
    calc |U - t| * (1 + U / t) ≤ (2 * T) * (1 + 40) := by gcongr
      _ = _ := by ring
  have k1 := hZ P z hz0 (by linarith) hPz h1
  have k2 := hZ Q w hw0 (by linarith) hQw h2
  have k3 : |(P - Q) * (P + Q) / z + (Q ^ 2 / (z * w) + 1) * (w - z)| ≤ 1800 * (h + d) := by
    have h4 : |(P - Q) * (P + Q) / z| ≤ (d + 3 / 2 * h) * 80 := by
      rw [mul_div_assoc, abs_mul]
      have : |(P + Q) / z| ≤ 80 := by
        rw [abs_of_nonneg (by positivity), div_le_iff₀ hz0]; linarith
      gcongr
    have h5 : |(Q ^ 2 / (z * w) + 1) * (w - z)| ≤ (1600 + 1) * h := by
      have h6 : Q ^ 2 / (z * w) ≤ 1600 := by
        rw [div_le_iff₀ (by positivity)]
        have : Q * Q ≤ (40 * z) * (40 * w) := by gcongr
        linarith
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have := N.hzw; gcongr
    refine (abs_add_le _ _).trans ?_
    linarith
  have k4 : |((P - Q) * (P + Q) / z + (Q ^ 2 / (z * w) + 1) * (w - z)) * ((P ^ 2 / z - z) + (Q ^ 2 / w - w))| ≤
      1800 * (h + d) * (164 * T) := by
    rw [abs_mul]
    have : |(P ^ 2 / z - z) + (Q ^ 2 / w - w)| ≤ 164 * T := (abs_add_le _ _).trans (by linarith)
    gcongr
  have k4 := (abs_le.1 k4).2
  have k5 : be * (X + Y) ≤ (2 * h) * (5 * 10 ^ 5 * T) := by
    have h4 : X + Y ≤ 5 * 10 ^ 5 * T := by linarith
    have := N.hbe1; have := N.hbe2
    calc be * (X + Y) ≤ be * (5 * 10 ^ 5 * T) := by gcongr
      _ ≤ _ := by gcongr
  have k6 : 0 ≤ d * T := by positivity
  norm_num at hD
  rw [N.zero hL]; linarith

/-- The profile `Y` at the neighbour, for `x ≤ A/8`: bounded by `A` and the `V` of the site. -/
lemma Y_small {w₀ : ℝ} (hA : 16 ≤ A) (hQA : Q ≤ A + h) (hz8 : z ≤ A / 8 + 1 / 2) (hw : 3 / 2 ≤ w) (hw0 : 1 ≤ w₀)
    (h1 : w₀ - 1 ≤ w) (h2 : w ≤ w₀ + 1) (hQw : w ≤ Q) :
    Y ≤ 100 * A + 256 * ((Q - w₀) ^ 2 / w₀ * (1 + Q ^ 2 / w₀ ^ 2)) := by
  have hY : Y = profile Q w := by
    rcases N.hw with h | h
    · exact h.2
    · linarith [h.1]
  have h3 := profile_le_V hw hQw
  have h4 := V_adjacent hw0 (by linarith) h1 h2 hQw
  have := N.hzw'
  rw [hY]; linarith

/-- Equation (43) at one source. Here `x`, `X₀`, `V₀` belong to the lower site. -/
lemma small {w₀ x X₀ V₀ : ℝ} (hx : 2 ≤ x) (hxA : x ≤ A / 8) (hA : 16 ≤ A) (hQA : Q ≤ A + h) (hw0 : 1 ≤ w₀)
    (h1 : w₀ - 1 ≤ w) (h2 : w ≤ w₀ + 1) (hz1 : x / 2 ≤ z) (hz2 : z ≤ x + 1 / 2) (hh : 1 ≤ h)
    (hXl : A ^ 4 ≤ 2 * x ^ 3 * X₀) (hXA : 256 * A ≤ X₀)
    (hV : V₀ = (Q - w₀) ^ 2 / w₀ * (1 + Q ^ 2 / w₀ ^ 2)) :
    (0 ≤ X ∧ X ≤ 30 * X₀) ∧ (3 / 2 ≤ w → w ≤ Q → Y ≤ 100 * A + 256 * V₀) ∧
      -W2 ≤ 600 * ((x + h) * X₀ + h * V₀) := by
  have hz := N.hz; have hz0 : 0 < z := by linarith
  have hx0 : 0 < x := by linarith
  have hzP : z ≤ P := by linarith [N.hP]
  have hP0 : 0 < P := by linarith
  have hX0 : 0 ≤ X := by rw [N.hX]; exact profile_nonneg (by linarith) hzP
  have hV0 : 0 ≤ V₀ := by rw [hV]; positivity
  have hX₀ : 0 ≤ X₀ := by linarith
  have hhV : 0 ≤ h * V₀ := by positivity
  have hX30 : X ≤ 30 * X₀ := by
    -- `X' + z' = (P⁴ - P²)/(z'(z'² - 1)) ≤ (9/5) P⁴/z'³`
    have h3 : X ≤ 9 / 5 * P ^ 4 / z ^ 3 := by
      have hz2 : 0 < z ^ 2 - 1 := by nlinarith only [hz]
      have h4 : P ^ 2 * (P ^ 2 - 1) / (z * (z ^ 2 - 1)) ≤ 9 / 5 * P ^ 4 / z ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : P ^ 2 * (P ^ 2 - 1) * z ^ 3 ≤ P ^ 4 * z ^ 3 := by
          have : 0 ≤ P ^ 2 * z ^ 3 := by positivity
          linarith
        have h6 : P ^ 4 * z * z ^ 2 ≤ P ^ 4 * z * (9 / 5 * (z ^ 2 - 1)) := by
          gcongr; nlinarith only [hz]
        linarith
      rw [N.hX]; unfold profile; linarith
    have h4 : 9 / 5 * P ^ 4 / z ^ 3 ≤ 9 / 5 * A ^ 4 / (x / 2) ^ 3 := by
      gcongr; linarith [N.hP]
    have h5 : 9 / 5 * A ^ 4 / (x / 2) ^ 3 ≤ 30 * X₀ := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ x ^ 3 * X₀ := by positivity
      linarith
    linarith
  have hY1 : 3 / 2 ≤ w → w ≤ Q → Y ≤ 100 * A + 256 * V₀ := by
    intro h3 h4
    rw [hV]; exact N.Y_small hA hQA (by linarith) h3 hw0 h1 h2 h4
  refine ⟨⟨hX0, hX30⟩, hY1, ?_⟩
  -- the line
  have hτ := N.hτ; have hτ1 := N.hτ1; have hb1 := N.hbe1; have hb2 := N.hbe2; have hwz := (abs_le.1 N.hzw).2
  have hab0 : 0 ≤ ab := N.θ0.trans N.θab
  have hab : ab ≤ 2 * h := by
    refine N.hab.trans (max_le (by linarith) ?_)
    have h3 : (1 - τ) * (Q - w) ≤ (1 - τ) * (A + h - w) := by gcongr
    have h4 : 1 / 2 * (A - z - 1) ≤ τ * (A - z - 1) := by gcongr; linarith
    have h5 : τ * (w - z) ≤ τ * h := by gcongr
    rw [N.hL, N.hbe, N.hP]; linarith
  have hθ1 := N.θ1; have hθ0 := N.θ0
  have hfirst : (ab + be) * X ≤ 4 * h * (30 * X₀) := by
    apply mul_le_mul _ hX30 hX0 (by linarith)
    linarith
  have hzX : z * X ≤ 5 / 4 * x * (30 * X₀) := by gcongr; linarith
  have hzX0 : 0 ≤ z * X := by positivity
  have hxX : 0 ≤ x * X₀ := by positivity
  have hhX : h * (256 * A) ≤ h * X₀ := by gcongr
  have hhA : 1 * 16 ≤ h * A := by gcongr
  have hPz : 0 ≤ P ^ 2 - z ^ 2 := by nlinarith only [hzP, hz]
  have hM := N.hM
  rcases N.hw with ⟨hw, hY⟩ | ⟨hw, hQ1, hY⟩
  · have hD : -(z * X) - 1 ≤ D := by
      have := second_ge (U := Q) hw
      have := sq_nonneg (w - Q ^ 2 / w)
      rw [N.hD, hY]; linarith
    have hD1 : -(z * X + 1) ≤ (1 - θ) * D := by
      have h3 : (1 - θ) * (-(z * X) - 1) ≤ (1 - θ) * D := by gcongr
      have h4 : (1 - θ) * (z * X + 1) ≤ 1 * (z * X + 1) := by gcongr; linarith
      linarith
    have hY2 : (be - ab) * Y ≤ 2 * h * (100 * A + 256 * V₀) := by
      rcases le_total w Q with h3 | h3
      · have h4 := hY1 hw h3
        have h5 : 0 ≤ Y := by rw [hY]; exact profile_nonneg (by linarith) h3
        exact mul_le_mul (by linarith) h4 h5 (by linarith)
      · have h4 : Y ≤ 0 := by rw [hY]; exact profile_nonpos (by linarith) (by linarith [N.hQ]) h3
        have h5 : ab ≤ be := by
          refine N.hab.trans (max_le (by linarith) ?_)
          have h6 : (1 - τ) * (Q - w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          have h7 : 0 ≤ (1 + τ) * (P - z - 1) := mul_nonneg (by linarith) (by linarith [N.hP])
          rw [N.hL]; linarith
        have h6 : (be - ab) * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h4
        have : 0 ≤ 2 * h * (100 * A + 256 * V₀) := by positivity
        linarith
    rw [N.hW]; linarith
  · have hbe : be = 1 := by rw [N.hbe]; linarith [N.hbe1, N.hbe, N.hzw']
    have hD : -(z * X) + Y ≤ D := by rw [N.hD, hw, hQ1]; linarith
    have hD1 : -(z * X) + (1 - θ) * Y ≤ (1 - θ) * D := by
      have h3 : (1 - θ) * (-(z * X) + Y) ≤ (1 - θ) * D := by gcongr
      have h4 : (1 - θ) * (z * X) ≤ 1 * (z * X) := by gcongr; linarith
      linarith
    have h5 : 0 ≤ (ab - θ) * Y := mul_nonneg (by linarith [N.θab]) hY
    rw [hbe] at hfirst
    rw [N.hW, hbe]; linarith

/-- The remaining case `e < A/4`, `h < x/8`, with the cancellation in `𝒟`. -/
lemma small_cancel {w₀ x X₀ V₀ e : ℝ} (hx : 2 ≤ x) (hxA : x ≤ A / 8) (hhx : 8 * h < x) (hA : 16 ≤ A)
    (hQA : Q ≤ A + h) (hQ1 : 3 / 4 * A ≤ Q) (hw0 : 1 ≤ w₀)
    (h1 : w₀ - 1 ≤ w) (h2 : w ≤ w₀ + 1) (hz1 : x / 2 ≤ z) (hz1' : x - 3 / 2 ≤ z) (hz2 : z ≤ x + 1 / 2) (hh : 1 ≤ h)
    (he : 0 ≤ e) (hPQ : |P - Q| ≤ e + 3 / 2 * h)
    (hXl : A ^ 4 ≤ 2 * x ^ 3 * X₀) (hXA : 256 * A ≤ X₀)
    (hV : V₀ = (Q - w₀) ^ 2 / w₀ * (1 + Q ^ 2 / w₀ ^ 2)) :
    -W2 ≤ 1000 * ((h + e * x / A) * X₀ + h * V₀) := by
  obtain ⟨⟨hX0, hX30⟩, hY1, -⟩ := N.small hx hxA hA hQA hw0 h1 h2 hz1 hz2 hh hXl hXA hV
  have hA64 : 64 ≤ A := by linarith
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := by linarith
  have hx8 : 8 < x := by linarith
  have hz7 : 7 / 10 * x ≤ z := by linarith
  have hwz := abs_le.1 N.hzw
  have hw7 : 6 / 10 * x ≤ w := by linarith
  have hw : 3 / 2 ≤ w := by linarith
  have hz0 : 0 < z := by linarith
  have hw00 : 0 < w := by linarith
  have hwQ : w ≤ Q := by linarith
  have hP := N.hP; have hτ := N.hτ; have hτ1 := N.hτ1
  have hQ102 : Q ≤ 102 / 100 * A := by linarith
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hzP : z ≤ P := by linarith
  have hL : L + τ ≤ 0 := by
    have h3 : (1 - τ) * (Q - w) ≤ (1 - τ) * (A + h - w) := by gcongr
    have h4 : 1 / 2 * (A - z - 1) ≤ τ * (A - z - 1) := by gcongr; linarith
    have h5 : τ * (w - z) ≤ τ * h := by gcongr; linarith
    rw [N.hL, N.hbe, hP]; linarith
  have hV0 : 0 ≤ V₀ := by rw [hV]; positivity
  have hX₀ : 0 ≤ X₀ := by linarith
  have hY := hY1 hw hwQ
  have hD := N.D_sq hw (k := A / (7 / 10 * x)) (by rw [le_div_iff₀ (by positivity)]; linarith)
    (by
      have h3 : A / (7 / 10 * x) * (7 / 10 * x) ≤ A / (7 / 10 * x) * z := by gcongr
      have h4 : A / (7 / 10 * x) * (7 / 10 * x) = A := by field_simp
      linarith) hP0.le
  -- the size `A⁴/x³`
  obtain ⟨S, hS⟩ : ∃ S, A ^ 4 / x ^ 3 = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [← hS]; positivity
  have hSX : S ≤ 2 * X₀ := by rw [← hS, div_le_iff₀ (by positivity)]; linarith
  have hk4 : 9 / 5 * (A / (7 / 10 * x)) ^ 4 ≤ S := by
    have h3 : 9 / 5 * (A / (7 / 10 * x)) ^ 4 = 18000 / 2401 * S / x := by rw [← hS]; field_simp; norm_num
    rw [h3, div_le_iff₀ hx0]
    have := mul_le_mul_of_nonneg_left hx8.le hS0
    linarith
  have k3 : |(P - Q) * (P + Q) / z + (Q ^ 2 / (z * w) + 1) * (w - z)| ≤ 4 * (e * A / x) + 5 * (h * A ^ 2 / x ^ 2) := by
    have h4 : |(P - Q) * (P + Q) / z| ≤ (e + 3 / 2 * h) * (3 * A / x) := by
      rw [mul_div_assoc, abs_mul]
      have : |(P + Q) / z| ≤ 3 * A / x := by
        rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hz0 hx0]
        have h5 : (P + Q) * x ≤ (202 / 100 * A) * x := by gcongr; linarith
        have h6 : 3 * A * (7 / 10 * x) ≤ 3 * A * z := by gcongr
        have : 0 ≤ A * x := by positivity
        linarith
      gcongr
    have h5 : |(Q ^ 2 / (z * w) + 1) * (w - z)| ≤ (3 * (A ^ 2 / x ^ 2) + 1) * h := by
      have h6 : Q ^ 2 / (z * w) ≤ 3 * (A ^ 2 / x ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        have h7 : Q ^ 2 ≤ (102 / 100 * A) ^ 2 := by gcongr
        have h8 : (7 / 10 * x) * (6 / 10 * x) ≤ z * w := by gcongr
        have h9 : 3 * (A ^ 2 / x ^ 2) * ((7 / 10 * x) * (6 / 10 * x)) ≤ 3 * (A ^ 2 / x ^ 2) * (z * w) := by gcongr
        have h10 : 3 * (A ^ 2 / x ^ 2) * ((7 / 10 * x) * (6 / 10 * x)) = 126 / 100 * A ^ 2 := by field_simp; norm_num
        have : 0 ≤ A ^ 2 := by positivity
        linarith
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have := N.hzw; gcongr
    refine (abs_add_le _ _).trans ?_
    have h7 : 8 * (h * A / x) ≤ h * A ^ 2 / x ^ 2 := by
      have h8 : h * A ^ 2 / x ^ 2 = (h * A / x) * (A / x) := by field_simp
      have h9 : 8 ≤ A / x := by rw [le_div_iff₀ hx0]; linarith
      rw [h8, mul_comm 8]; gcongr
    have h8 : h ≤ h * A / x := by rw [le_div_iff₀ hx0]; gcongr; linarith
    have h9 : (e + 3 / 2 * h) * (3 * A / x) = 3 * (e * A / x) + 9 / 2 * (h * A / x) := by ring
    have h10 : (3 * (A ^ 2 / x ^ 2) + 1) * h = 3 * (h * A ^ 2 / x ^ 2) + h := by ring
    have h11 : 0 ≤ e * A / x := by positivity
    rw [h9] at h4; rw [h10] at h5
    linarith
  have k2 : |(P ^ 2 / z - z) + (Q ^ 2 / w - w)| ≤ 4 * (A ^ 2 / x) := by
    have h3 : P ^ 2 / z ≤ 10 / 7 * (A ^ 2 / x) := by
      have : P ^ 2 / z ≤ A ^ 2 / (7 / 10 * x) := by gcongr; linarith
      have h4 : A ^ 2 / (7 / 10 * x) = 10 / 7 * (A ^ 2 / x) := by field_simp
      linarith
    have h4 : Q ^ 2 / w ≤ 18 / 10 * (A ^ 2 / x) := by
      have h5 : Q ^ 2 / w ≤ (102 / 100 * A) ^ 2 / (6 / 10 * x) := by gcongr
      have h6 : (102 / 100 * A) ^ 2 / (6 / 10 * x) = 1734 / 1000 * (A ^ 2 / x) := by field_simp; norm_num
      have : 0 ≤ A ^ 2 / x := by positivity
      linarith
    have h5 : z ≤ P ^ 2 / z := by rw [le_div_iff₀ hz0]; nlinarith only [hzP, hz0]
    have h6 : w ≤ Q ^ 2 / w := by rw [le_div_iff₀ hw00]; nlinarith only [hwQ, hw00]
    have : 0 ≤ A ^ 2 / x := by positivity
    rw [abs_of_nonneg (by linarith)]; linarith
  have k4 : |((P - Q) * (P + Q) / z + (Q ^ 2 / (z * w) + 1) * (w - z)) * ((P ^ 2 / z - z) + (Q ^ 2 / w - w))| ≤
      (4 * (e * A / x) + 5 * (h * A ^ 2 / x ^ 2)) * (4 * (A ^ 2 / x)) := by
    rw [abs_mul]; gcongr
  have k4 := (abs_le.1 k4).2
  have k5 : (4 * (e * A / x) + 5 * (h * A ^ 2 / x ^ 2)) * (4 * (A ^ 2 / x)) = 16 * (e * x / A * S) + 20 * (h * S) := by
    rw [← hS]; field_simp; ring
  have k6 : e * x / A * S ≤ e * x / A * (2 * X₀) := by gcongr
  have k7 : h * S ≤ h * (2 * X₀) := by gcongr
  have k8 : be * (X + Y) ≤ (2 * h) * (30 * X₀ + (100 * A + 256 * V₀)) := by
    have := N.hbe1; have := N.hbe2
    calc be * (X + Y) ≤ be * (30 * X₀ + (100 * A + 256 * V₀)) := by gcongr
      _ ≤ _ := by gcongr
  have k9 : h * (256 * A) ≤ h * X₀ := by gcongr
  have k10 : 1 * X₀ ≤ h * X₀ := by gcongr
  have k11 : 0 ≤ e * x / A * X₀ := by positivity
  have k12 : 0 ≤ h * V₀ := by positivity
  rw [N.zero hL]; linarith

end MidNbr

end UniformGap
