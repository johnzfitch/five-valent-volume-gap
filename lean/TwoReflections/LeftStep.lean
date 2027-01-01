/-
"Two Reflections at Fixed Common Spin", the left problem: the first-order system to second order in the reciprocal of the row.

The values are divided by the binomial profile and multiplied by `N^κ`, `κ = J + 2 + m + n`. `east_step` treats the equation `East`; by the symmetry
`north_east` it covers `North` as well.
-/
import TwoReflections.LeftExpand
import TwoReflections.LeftFirst

namespace TwoReflections.Left

open Expand

/-- The exchange of the two pairs. -/
lemma north_east {J m n x l t v w s c : ℂ} (h : North J m n x l t v w s c) : East J n m x t l v s w c := by
  unfold North at h
  unfold East
  linear_combination h

/-- One step on a diagonal: `u` is the row of the centre, `δ` its diagonal, `κ` the exponent of the gauge. -/
theorem east_step (J δ m n P : ℝ) (κ : ℤ) (hκ : (κ : ℝ) = J + 2 + m + n) (hJ : J + 1 + δ ≠ 0) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ u, u₀ ≤ u → ∀ (x e w s c : ℂ) (Be Bw Bc : ℝ), ‖x‖ ≤ P → Be ≠ 0 → Bc ≠ 0 → (Bw = 0 → w = 0) →
      (J - δ) * (J + 1 - δ) * Bw = (J + δ) * (J + 1 + δ) * Be → (J - δ) * Bc = (J + 1 + δ) * Be →
      East J m n x (((u + δ) / 2 : ℝ) : ℂ) (((u - δ) / 2 : ℝ) : ℂ) e w s c →
      ‖(((u + 2) / 2 : ℝ) : ℂ) ^ κ * e / Be - ((u / 2 : ℝ) : ℂ) ^ κ * s / Be + (((J + δ) / u : ℝ) : ℂ) * (((u / 2 : ℝ) : ℂ) ^ κ * s / Be - ((u / 2 : ℝ) : ℂ) ^ κ * w / Bw) +
        ((2 / u : ℝ) : ℂ) * x * ((((u + 1) / 2 : ℝ) : ℂ) ^ κ * c / Bc)‖ ≤
        C / u ^ 2 * (‖((u / 2 : ℝ) : ℂ) ^ κ * s / Be‖ + ‖((u / 2 : ℝ) : ℂ) ^ κ * w / Bw‖ + ‖(((u + 1) / 2 : ℝ) : ℂ) ^ κ * c / Bc‖) := by
  obtain ⟨C1, u1, c1, v1, h1⟩ := coef_same J δ m n κ hκ
  obtain ⟨C2, u2, c2, v2, h2⟩ := coef_side J δ m κ
  obtain ⟨C3, u3, c3, v3, h3⟩ := coef_mid J δ m κ
  refine ⟨C1 + |J + δ| * C2 + |P| * C3, max (max u1 u2) (max u3 (max (1 + |J + 1|) (1 + |J + 2| + |δ + 2 + 2 * m|))), by positivity,
    v1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun u hu x e w s c Be Bw Bc hx hBe hBc hw hB1 hB2 hE => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨g1, g2⟩, g3, g4, g5⟩ := hu
  have hu1 : 1 ≤ u := v1.trans g1
  have hu0 : 0 < u := by linarith
  have p1 : 0 < u + (J + 1) := by linarith [neg_abs_le (J + 1)]
  have p2 : 0 < u + (J + 2) := by linarith [neg_abs_le (J + 2), abs_nonneg (δ + 2 + 2 * m)]
  have p3 : 0 < u + (δ + 2 + 2 * m) := by linarith [neg_abs_le (δ + 2 + 2 * m), abs_nonneg (J + 2)]
  have q1 := h1 u g1
  have q2 := h2 u g2
  have q3 := h3 u g3
  set r2 : ℝ := ((u + 2) / (u + 0)) ^ κ with hr2
  set r1 : ℝ := ((u + 2) / (u + 1)) ^ κ with hr1
  set RS := (u + (δ + 1)) / (u + (δ + 2 + 2 * m)) * ((u + (-δ - 2 * n)) / (u + (J + 1))) * ((u + -J) / (u + (J + 2))) * r2 with hRS
  set RW := (u + (δ - 2 * m)) / (u + (δ + 2 + 2 * m)) * ((u + -J) / (u + (J + 1))) * (1 / (u + (J + 2))) * r2 with hRW
  set RC := (u + (δ + 1)) / (u + (δ + 2 + 2 * m)) * (1 / (u + (J + 2))) * r1 * 2 with hRC
  have t2 : (((u + 2) / 2 : ℝ) : ℂ) ^ κ = (r2 : ℂ) * ((u / 2 : ℝ) : ℂ) ^ κ := by
    rw [hr2, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← mul_zpow]; congr 3; field_simp; ring
  have t1 : (((u + 2) / 2 : ℝ) : ℂ) ^ κ = (r1 : ℂ) * (((u + 1) / 2 : ℝ) : ℂ) ^ κ := by
    rw [hr1, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← mul_zpow]; congr 3; field_simp
  set T := (((u + 2) / 2 : ℝ) : ℂ) ^ κ with hT
  set T2 := ((u / 2 : ℝ) : ℂ) ^ κ with hT2
  set T1 := (((u + 1) / 2 : ℝ) : ℂ) ^ κ with hT1
  set qe := T * e / Be with hqe
  set qs := T2 * s / Be with hqs
  set qw := T2 * w / Bw with hqw
  set qc := T1 * c / Bc with hqc
  have cBe : (Be : ℂ) ≠ 0 := by exact_mod_cast hBe
  have cBc : (Bc : ℂ) ≠ 0 := by exact_mod_cast hBc
  have ee : T * e = Be * qe := by rw [hqe]; field_simp
  have es : T * s = r2 * Be * qs := by rw [hqs, t2]; field_simp
  have ec : T * c = r1 * Bc * qc := by rw [hqc, t1]; field_simp
  have ew : T * w = r2 * Bw * qw := by
    by_cases h0 : Bw = 0
    · rw [hw h0, h0]; simp
    · have : (Bw : ℂ) ≠ 0 := by exact_mod_cast h0
      rw [hqw, t2]; field_simp
  have cB1 : ((J : ℂ) - δ) * (J + 1 - δ) * Bw = (J + δ) * (J + 1 + δ) * Be := by exact_mod_cast hB1
  have cB2 : ((J : ℂ) - δ) * Bc = (J + 1 + δ) * Be := by exact_mod_cast hB2
  have d1 : (u : ℂ) + (J + 1) ≠ 0 := by exact_mod_cast p1.ne'
  have d2 : (u : ℂ) + (J + 2) ≠ 0 := by exact_mod_cast p2.ne'
  have d3 : (u : ℂ) + (δ + 2 + 2 * m) ≠ 0 := by exact_mod_cast p3.ne'
  have d4 : (J : ℂ) + 1 + δ ≠ 0 := by exact_mod_cast hJ
  have exact' : qe = RS * qs + (J + δ) * RW * qw - x * RC * qc := by
    unfold East at hE
    have M : (((J : ℂ) + 1 + δ) * Be) * ((u + (J + 1)) * (u + (J + 2)) * (u + (δ + 2 + 2 * m)) * qe) = (((J : ℂ) + 1 + δ) * Be) *
        ((u + (δ + 1)) * (u + (-δ - 2 * n)) * (u + -J) * r2 * qs + (J + δ) * ((u + (δ - 2 * m)) * (u + -J)) * r2 * qw -
          2 * (u + (δ + 1)) * (u + (J + 1)) * r1 * x * qc) := by
      push_cast at hE
      linear_combination 2 * T * hE - ((u + (J + 1)) * (u + (J + 2)) * (u + (δ + 2 + 2 * m)) * (J + 1 + δ)) * ee +
        ((u + (δ + 1)) * (u + (-δ - 2 * n)) * (u + -J) * (J + 1 + δ)) * es + ((J - δ) * (J + 1 - δ) * (u + (δ - 2 * m)) * (u + -J)) * ew -
        (2 * (u + (δ + 1)) * (u + (J + 1)) * x * (J - δ)) * ec + ((u + (δ - 2 * m)) * (u + -J)) * r2 * qw * cB1 - (2 * (u + (δ + 1)) * (u + (J + 1)) * r1 * x * qc) * cB2
    have M' := mul_left_cancel₀ (mul_ne_zero d4 cBe) M
    rw [hRS, hRW, hRC]
    push_cast
    field_simp
    linear_combination M'
  have split : qe - qs + (((J + δ) / u : ℝ) : ℂ) * (qs - qw) + ((2 / u : ℝ) : ℂ) * x * qc =
      ((RS - 1 - -(J + δ) / u : ℝ) : ℂ) * qs + (((J + δ) * (RW - 0 - 1 / u) : ℝ) : ℂ) * qw - x * ((RC - 0 - 2 / u : ℝ) : ℂ) * qc := by
    rw [exact']; push_cast; ring
  rw [split]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hP : ‖x‖ ≤ |P| := hx.trans (le_abs_self P)
  have b1 := mul_le_mul_of_nonneg_right q1 (norm_nonneg qs)
  have b2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q2 (abs_nonneg (J + δ))) (norm_nonneg qw)
  have b3 := mul_le_mul_of_nonneg_right (mul_le_mul hP q3 (abs_nonneg _) (abs_nonneg P)) (norm_nonneg qc)
  have a1 : 0 ≤ C1 / u ^ 2 := by positivity
  have a2 : 0 ≤ |J + δ| * (C2 / u ^ 2) := by positivity
  have a3 : 0 ≤ |P| * (C3 / u ^ 2) := by positivity
  have fin : (C1 + |J + δ| * C2 + |P| * C3) / u ^ 2 = C1 / u ^ 2 + |J + δ| * (C2 / u ^ 2) + |P| * (C3 / u ^ 2) := by ring
  rw [fin]
  nlinarith [mul_nonneg a1 (norm_nonneg qw), mul_nonneg a1 (norm_nonneg qc), mul_nonneg a2 (norm_nonneg qs), mul_nonneg a2 (norm_nonneg qc),
    mul_nonneg a3 (norm_nonneg qs), mul_nonneg a3 (norm_nonneg qw)]

end TwoReflections.Left
