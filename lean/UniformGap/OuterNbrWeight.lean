/-
"A Uniform Volume Gap at Equal Weights", Section 8.3 (the neighbour bound): equation (out-sharpN) for one neighbouring source,
on real variables.
-/
import UniformGap.OuterNbr

namespace UniformGap

/-- If `X' > Y' ≥ 0`, the unclipped centre lies below `β`. -/
lemma centre_below {P Q z' w' : ℝ} (hz : 3 / 2 ≤ z') (hw : 3 / 2 ≤ w') (hzP' : z' < P) (hwQ : w' ≤ Q)
    (hPQ : P ≤ Q) (hw2z : w' ≤ 2 * z') (h3 : profile Q w' < profile P z') : Q - w' ≤ 31 * (P - z') := by
  have hw0 : 0 < w' := by linarith
  have hz0 : 0 < z' := by linarith
  have hP0 : 0 < P := by linarith
  rw [profile_factor (by linarith), profile_factor (by linarith), mul_assoc, mul_assoc] at h3
  have hκ := sq_div_le (U := P) (κ := P / z') (by linarith) hz (le_of_eq (by field_simp))
  have e1 : 1 / 2 * (P / z') ≤ Q / w' := by
    rw [le_div_iff₀ hw0]
    have : P / z' * w' ≤ P / z' * (2 * z') := by gcongr
    have e : P / z' * (2 * z') = 2 * P := by field_simp
    linarith
  obtain ⟨p', hp'⟩ : ∃ p', p' = P / z' := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = Q / w' := ⟨_, rfl⟩
  have e2 : q' ^ 2 ≤ Q ^ 2 / (w' ^ 2 - 1) := by
    rw [hq', div_pow]; gcongr
    · nlinarith
    · linarith
  rw [← hp'] at h3 hκ e1
  rw [← hq'] at h3 e1
  have hp0 : 0 ≤ p' := by rw [hp']; positivity
  obtain ⟨G, hG⟩ : ∃ G, G = (1 + q') * (1 + q' ^ 2) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q' := by linarith
  have hG0 : 0 < G := by rw [hG]; positivity
  have f1 : (Q - w') * G ≤ (Q - w') * ((1 + q') * (1 + Q ^ 2 / (w' ^ 2 - 1))) := by
    rw [hG]
    have : 0 ≤ q' := by linarith
    have : 0 ≤ Q - w' := by linarith
    gcongr
  have f2 : (P - z') * ((1 + p') * (1 + P ^ 2 / (z' ^ 2 - 1))) ≤ (P - z') * (31 * G) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have g1 : (1 + p') * (1 + P ^ 2 / (z' ^ 2 - 1)) ≤ (1 + p') * (1 + 9 / 5 * p' ^ 2) := by gcongr
    have g2 : (1 + p') * (1 + 9 / 5 * p' ^ 2) ≤ (2 * (1 + q')) * (9 * (1 + q' ^ 2)) := by
      have : p' ^ 2 ≤ (2 * q') ^ 2 := by gcongr; linarith
      gcongr
      · linarith
      · linarith [sq_nonneg q']
    rw [hG]
    have : 0 ≤ (1 + q') * (1 + q' ^ 2) := by positivity
    linarith
  have f3 : (Q - w') * G ≤ 31 * (P - z') * G := by linarith
  exact le_of_mul_le_mul_right f3 hG0

/-- `-𝒟' ≤ 3 h X'` for `z' ≤ P`, `w' ≤ Q`. -/
lemma neg_DD_small {h M P Q z' w' : ℝ} (hh : 1 ≤ h) (hM : 8 ≤ M) (hz : 3 / 2 ≤ z') (hw : 3 / 2 ≤ w')
    (h3 : z' ≤ P) (hwQ : w' ≤ Q) (hPQ : P ≤ Q) (hwz : w' - z' ≤ h) :
    -(M + 2 * (P ^ 2 - z' ^ 2 + w' ^ 2 - Q ^ 2) - z' * profile P z' + w' * profile Q w') ≤
      3 * h * profile P z' := by
  have h1 := second_ge (U := Q) hw
  have hw0 : 0 < w' := by linarith
  have hz0 : 0 < z' := by linarith
  obtain ⟨f1, f2, f3⟩ := OutSite.first_split hz h3
  have hXp := profile_nonneg (by linarith : 1 < z') h3
  have hhX : 0 ≤ h * profile P z' := mul_nonneg (by linarith) hXp
  have g0 : 0 ≤ Q ^ 2 / w' - w' := by
    have : w' ≤ Q ^ 2 / w' := by rw [le_div_iff₀ hw0]; nlinarith
    linarith
  have g1 : P ^ 2 / w' - w' ≤ Q ^ 2 / w' - w' := by gcongr; linarith
  have hr1 : 1 ≤ P ^ 2 / z' ^ 2 := by rw [one_le_div (by positivity)]; gcongr
  have hsq : (P ^ 2 / z' - z') ^ 2 - (Q ^ 2 / w' - w') ^ 2 ≤ 2 * h * profile P z' := by
    rcases le_or_gt (P ^ 2 / z' - z') (Q ^ 2 / w' - w') with h4 | h4
    · have := pow_le_pow_left₀ f2 h4 2
      linarith
    · have h5 : z' < w' := by
        by_contra h6; push Not at h6
        have : P ^ 2 / z' ≤ P ^ 2 / w' := by gcongr
        linarith
      have h6 : (P ^ 2 / z' - z') - (P ^ 2 / w' - w') = (w' - z') * (1 + P ^ 2 / (z' * w')) := by
        field_simp; ring
      have h7 : P ^ 2 / (z' * w') ≤ P ^ 2 / z' ^ 2 := by rw [sq z']; gcongr
      have h8 : (P ^ 2 / z' - z') - (Q ^ 2 / w' - w') ≤ h * (1 + P ^ 2 / z' ^ 2) := by
        have : (w' - z') * (1 + P ^ 2 / (z' * w')) ≤ h * (1 + P ^ 2 / z' ^ 2) := by gcongr
        linarith
      calc (P ^ 2 / z' - z') ^ 2 - (Q ^ 2 / w' - w') ^ 2 =
          ((P ^ 2 / z' - z') - (Q ^ 2 / w' - w')) * ((P ^ 2 / z' - z') + (Q ^ 2 / w' - w')) := by ring
        _ ≤ h * (1 + P ^ 2 / z' ^ 2) * (2 * (P ^ 2 / z' - z')) := by gcongr; linarith
        _ = 2 * h * ((P ^ 2 / z' - z') * (1 + P ^ 2 / z' ^ 2)) := by ring
        _ ≤ _ := by gcongr
  have h9 : profile P z' / z' ≤ h * profile P z' := by
    rw [div_le_iff₀ hz0]
    have : 1 * 1 ≤ h * z' := by gcongr; linarith
    nlinarith
  have h10 : (w' - Q ^ 2 / w') ^ 2 = (Q ^ 2 / w' - w') ^ 2 := by ring
  linarith

/-- The facts at a source adjacent to a lower site, equation (neighbour): `θ`, `ab`, `be` are the centred slope, the average and
`β`, for the initial slope `τ = 15/16`; `Wj` is the base weight. -/
structure OutNbr (P Q M h z w z' w' θ ab be Wj : ℝ) : Prop where
  z1 : z - 1 ≤ z'
  z2 : z' ≤ z + 1
  w1 : w - 1 ≤ w'
  w2 : w' ≤ w + 1
  hz : 3 / 2 ≤ z'
  hw : 3 / 2 ≤ w'
  hzP : z' ≤ P + 1
  hwz : w' - z' ≤ h
  θ0 : 0 ≤ θ
  θ1 : θ ≤ 1
  ab0 : 0 ≤ ab
  hab : ab ≤ max 0 (be - 31 / 16 * (P - z') + 1 / 16 * (Q - w')) + 1
  be1 : 1 ≤ be
  be2 : be ≤ 2 * h
  hW : 2 * Wj = (1 - θ) * (M + 2 * (P ^ 2 - z' ^ 2 + w' ^ 2 - Q ^ 2) - z' * profile P z' + w' * profile Q w') -
    (ab + be) * profile P z' + (ab - be) * profile Q w'

namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R : ℝ}
variable {z' w' θ ab be Kc Wj : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
variable (N : OutNbr P Q M h z w z' w' θ ab be Wj)
include H N

/-- Equation (out-sharpN) without the factor `λ_x`. -/
lemma nbr_all (hK : Kc = A + h + Q) : -Wj ≤ 350 * Kc * (X + Y) := by
  have hX1 := H.next_X N.hz N.z1 N.z2
  obtain ⟨y1, y2⟩ := H.next_Y N.hw N.w1 N.w2
  have hY1 : |profile Q w'| ≤ 29 * Y := by
    rcases H.hσ with hs | hs
    · rw [hs, one_mul] at y1 y2; rw [abs_of_nonneg y1]; exact y2
    · rw [hs] at y1 y2; rw [abs_of_nonpos (by linarith)]; linarith
  have hM := H.M8; have hh := H.h1; have hQ := H.Q1; have hP := H.P1'; have hA := H.hP
  have hz := N.hz; have hw := N.hw; have hzP := N.hzP; have hX0 := H.X0; have hY0 := H.Y1
  have hθ0 := N.θ0; have hθ1 := N.θ1; have hab0 := N.ab0; have hbe1 := N.be1; have hbe2 := N.be2
  have hK3 : 3 ≤ Kc := by linarith
  have hab : ab + be ≤ 7 * Kc := by
    have := N.hab
    rcases max_cases 0 (be - 31 / 16 * (P - z') + 1 / 16 * (Q - w')) with h' | h' <;> rw [h'.1] at this <;> linarith
  -- `-𝒟' ≤ K |X'|`
  have hD : -(M + 2 * (P ^ 2 - z' ^ 2 + w' ^ 2 - Q ^ 2) - z' * profile P z' + w' * profile Q w') ≤
      Kc * |profile P z'| := by
    have h1 := second_ge (U := Q) hw
    have h2 := sq_nonneg (w' - Q ^ 2 / w')
    rcases le_or_gt z' P with h3 | h3
    · have h4 : z' * profile P z' ≤ Kc * |profile P z'| :=
        mul_le_mul (by linarith) (le_abs_self _) (profile_nonneg (by linarith) h3) (by linarith)
      have : z' ^ 2 ≤ P ^ 2 := by gcongr
      linarith
    · have h4 := H.first_beyond h3 hzP
      have : 0 ≤ Kc * |profile P z'| := by positivity
      linarith
  have a1 : -((1 - θ) * (M + 2 * (P ^ 2 - z' ^ 2 + w' ^ 2 - Q ^ 2) - z' * profile P z' + w' * profile Q w')) ≤
      1 * (Kc * |profile P z'|) := by
    rw [← mul_neg]
    refine (mul_le_mul_of_nonneg_left hD (by linarith)).trans ?_
    gcongr; linarith
  have a2 : (ab + be) * profile P z' ≤ 7 * Kc * |profile P z'| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans (by gcongr)
  have a3 : -((ab - be) * profile Q w') ≤ 7 * Kc * |profile Q w'| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    have : |ab - be| ≤ 7 * Kc := abs_le.2 ⟨by linarith, by linarith⟩
    gcongr
  have b1 : Kc * |profile P z'| ≤ Kc * (61 * (X + 1)) := by gcongr
  have b2 : Kc * |profile Q w'| ≤ Kc * (29 * Y) := by gcongr
  have b3 : Kc * 1 ≤ Kc * Y := by gcongr
  have b4 : 0 ≤ Kc * X := by positivity
  linarith [N.hW]

/-- Equation (out-sharpN) for `h < x/4`: the factor `K` becomes `h`. -/
lemma nbr_small (hhx : h ≤ x / 4) : -Wj ≤ 350 * h * (X + Y) := by
  have hs := H.sig_pos' (by linarith [H.xA, H.x2])
  have hX1 := H.next_X N.hz N.z1 N.z2
  obtain ⟨y1, y2⟩ := H.next_Y N.hw N.w1 N.w2
  rw [hs, one_mul] at y1 y2
  have hM := H.M8; have hh := H.h1; have hP := H.P1'; have hA := H.hP
  have hQA : h + A < Q := by have h1 := H.hc; have h2 := H.cA; rw [hs] at h1; linarith
  have hz := N.hz; have hw := N.hw; have hzP := N.hzP; have hX0 := H.X0; have hY0 := H.Y1
  have hθ0 := N.θ0; have hθ1 := N.θ1; have hab0 := N.ab0; have hbe1 := N.be1; have hbe2 := N.be2
  have hwz := N.hwz; have hz1 := N.z1; have hzx := H.hz
  have hhz : h ≤ z' := by linarith [H.x2]
  have hwQ : w' ≤ Q := by
    have h1 := H.het; have h2 := H.et1; have := N.w2; rw [hs] at h1; linarith
  have hw0 : 0 < w' := by linarith
  have hz0 : 0 < z' := by linarith
  have habs := abs_nonneg (profile P z')
  have hhX : 0 ≤ h * |profile P z'| := by positivity
  -- `-𝒟' ≤ 3 h |X'|`
  have hD : -(M + 2 * (P ^ 2 - z' ^ 2 + w' ^ 2 - Q ^ 2) - z' * profile P z' + w' * profile Q w') ≤
      3 * h * |profile P z'| := by
    have h1 := second_ge (U := Q) hw
    rcases le_or_gt z' P with h3 | h3
    · have hXp := profile_nonneg (by linarith : 1 < z') h3
      rw [abs_of_nonneg hXp]
      exact neg_DD_small hh hM hz hw h3 hwQ (by linarith) hwz
    · have h4 := H.first_beyond h3 hzP
      have h2 := sq_nonneg (w' - Q ^ 2 / w')
      linarith
  have a1 : -((1 - θ) * (M + 2 * (P ^ 2 - z' ^ 2 + w' ^ 2 - Q ^ 2) - z' * profile P z' + w' * profile Q w')) ≤
      1 * (3 * h * |profile P z'|) := by
    rw [← mul_neg]
    refine (mul_le_mul_of_nonneg_left hD (by linarith)).trans ?_
    gcongr; linarith
  have a2 : be * profile P z' ≤ 2 * h * |profile P z'| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans (by gcongr)
  have a3 : be * profile Q w' ≤ 2 * h * profile Q w' := by gcongr
  have a4 : ab * (profile P z' - profile Q w') ≤ 3 * h * |profile P z'| := by
    rcases le_or_gt (profile P z') (profile Q w') with h3 | h3
    · have := mul_nonneg hab0 (sub_nonneg.2 h3)
      linarith
    · -- here `z' < P` and the unclipped centre is below `β`
      have hzP' : z' < P := by
        by_contra h4; push Not at h4
        linarith [profile_nonpos (by linarith : 1 < z') (by linarith : 0 ≤ P) h4]
      have hle : Q - w' ≤ 31 * (P - z') := by
        have hw2z : w' ≤ 2 * z' := by linarith
        exact centre_below hz hw hzP' hwQ (by linarith) hw2z h3
      have hab' : ab ≤ 3 * h := by
        have := N.hab
        have h5 : max 0 (be - 31 / 16 * (P - z') + 1 / 16 * (Q - w')) ≤ be := max_le (by linarith) (by linarith)
        linarith
      calc ab * (profile P z' - profile Q w') ≤ 3 * h * (profile P z' - profile Q w') := by
            have : 0 ≤ profile P z' - profile Q w' := by linarith
            gcongr
        _ ≤ 3 * h * |profile P z'| := by gcongr; linarith [le_abs_self (profile P z')]
  have b1 : h * |profile P z'| ≤ h * (61 * (X + 1)) := by gcongr
  have b2 : h * profile Q w' ≤ h * (29 * Y) := by gcongr
  have b3 : h * 1 ≤ h * Y := by gcongr
  have b4 : 0 ≤ h * X := by positivity
  linarith [N.hW]
end OutSite

end UniformGap
