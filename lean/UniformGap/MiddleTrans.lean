/-
"A Uniform Volume Gap at Equal Weights", Section 7.2: the transition interval in the proof of Lemma 7.3.
-/
import UniformGap.MiddleEnd

namespace UniformGap.MidSite

variable {A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ}
variable (H : MidSite A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂)
include H

/-- Sizes in the transition interval `1.5 A ≤ r ≤ 1.8 A`. -/
lemma trans_facts (hA : 100 ≤ A) (he : e ≤ A / 20) (hr : 3 / 2 * A ≤ r) (hr' : r ≤ 9 / 5 * A) :
    A / 20 ≤ et ∧ del ≤ 2 * et ∧ 2 ≤ w ∧ q ≤ 2 ∧ |c₂| ≤ 16 ∧ 1 / 5 ≤ ds ∧ |c₂ / w| ≤ 1 ∧ 0 ≤ c₁ / z ∧ c₁ / z ≤ 1 := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := H.tail hA he hr
  have h1 := H.Rr; have h2 := H.he; have h3 := H.hR; have h4 := H.s1; have hw1 := H.w1
  have het : A / 20 ≤ et := by linarith
  have hw2 : 2 ≤ w := by
    rcases H.hc₂ with ⟨hw, -⟩ | ⟨hw, hQ1, -⟩
    · exact hw
    · have h14 := H.het; rw [hw, hQ1, sub_self, mul_zero] at h14; linarith
  have hq : q ≤ 2 := by
    rcases H.hσ with h' | h'
    · exact (t8 h').2.1
    · have h5 := H.het; rw [h'] at h5; have h6 := H.hq
      by_contra h7; push Not at h7
      linarith [mul_lt_mul_of_pos_right h7 (by linarith : 0 < w)]
  have hc := H.c₂_ge; have hc' := (H.c₂_sign hw2).2.2 hq
  have hc₁0 := H.c₁0
  have hz0 : 0 < z := by linarith
  refine ⟨het, by linarith, hw2, hq, abs_le.2 ⟨by linarith, hc'⟩, ?_, ?_, by positivity, ?_⟩
  · have := H.ds_ge; have := H.Ar
    by_contra h5; push Not at h5
    linarith [mul_lt_mul_of_pos_right h5 (by linarith : 0 < A)]
  · rw [abs_div, abs_of_pos (by linarith : 0 < w), div_le_one (by linarith)]
    rcases H.hσ with h' | h'
    · exact abs_le.2 ⟨by linarith, by linarith [(t8 h').1, H.h1]⟩
    · have h5 := H.het; rw [h'] at h5
      exact abs_le.2 ⟨by linarith, by linarith [(H.c₂_sign hw2).2.1 (by linarith)]⟩
  · rw [div_le_one hz0]; linarith

/-- The transition for `σ = -1` or `h ≥ A`: here `C_y V` pays for everything. -/
lemma trans_one (hA : 100 ≤ A) (he : e ≤ A / 20) (hr : 3 / 2 * A ≤ r) (hr' : r ≤ 9 / 5 * A)
    (h' : σ = -1 ∨ A ≤ h) :
    3 * |D| + (del + et) * |X - σ * Y| ≤ 3 * M + 300 * et ^ 2 ∧ et ^ 2 ≤ 250 * (Cy * V) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := H.tail hA he hr
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := H.trans_facts hA he hr hr'
  have hd := H.del0; have hq0 := H.q0; have hp1 := H.p1; have hc₁0 := H.c₁0; have hCy := H.Cy0; have hV := H.V0
  have h1 := H.h1
  have hw0 : 0 < w := by linarith
  have hσ1 : |σ| = 1 := by rcases H.hσ with h | h <;> rw [h] <;> norm_num
  have hp6 := L2_le (by linarith : 0 ≤ p) t6
  have hq6 := L2_le hq0.le u4
  have hpL := L_le (by linarith : 0 ≤ p) t6
  have hqL := L_le hq0.le u4
  norm_num at hp6 hq6 hpL hqL
  have het5 : 5 ≤ et := by linarith
  have hsq : 5 * et ≤ et ^ 2 := by nlinarith only [het5]
  have hdsq : del ^ 2 ≤ 4 * et ^ 2 := by nlinarith only [u2, hd]
  constructor
  · have hD : |D| ≤ M + 34 * et ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hp6 (sq_nonneg del)
      have h3 := mul_le_mul_of_nonneg_left hq6 (sq_nonneg et)
      have h4 := abs_le.1 u5
      have h5 : 0 ≤ del ^ 2 * (1 + p) ^ 2 := by positivity
      have h6 : 0 ≤ et ^ 2 * (1 + q) ^ 2 := by positivity
      have := H.M8
      rw [H.hD, abs_le]; constructor <;> linarith
    have hXY : |X - σ * Y| ≤ 33 * et := by
      have h2 := mul_le_mul_of_nonneg_left hpL hd
      have h3 := mul_le_mul_of_nonneg_left hqL (by linarith : 0 ≤ et)
      have h4 : |σ * (c₂ / w)| ≤ 1 := by rw [abs_mul, hσ1, one_mul]; exact u7
      have h4 := abs_le.1 h4
      have h5 : 0 ≤ del * ((1 + p) * (1 + p ^ 2)) := by positivity
      have h6 : 0 ≤ et * ((1 + q) * (1 + q ^ 2)) := by positivity
      have h7 : X - σ * Y = del * ((1 + p) * (1 + p ^ 2)) + c₁ / z - et * ((1 + q) * (1 + q ^ 2)) - σ * (c₂ / w) := by
        rw [H.hX, H.hY, H.het]; ring
      rw [h7, abs_le]; constructor <;> linarith
    have h8 : (del + et) * |X - σ * Y| ≤ (3 * et) * (33 * et) := by
      apply mul_le_mul _ hXY (abs_nonneg _) (by linarith)
      linarith
    linarith
  · have hV' := H.V_et
    have hCw : w ≤ 250 * Cy := by
      rcases H.hσ with h2 | h2
      · have h3 : A ≤ h := by
          rcases h' with h3 | h3
          · rw [h2] at h3; norm_num at h3
          · exact h3
        have h4 := H.Cy_pos h2
        have h5 : 0 ≤ a * r * s := by have := H.a0; have := H.r1; have := H.s1; positivity
        have h6 : h * (1 / 5) ≤ h * ds := by gcongr
        have h7 := H.hr; rw [h2] at h7
        linarith [H.x2, H.s1, H.rs]
      · have h3 := (t9 h2).1; have h4 := (t9 h2).2
        have h5 := H.Cy_neg h2
        have h6 := H.g0; have h7 := H.a0; have h8 := H.s1; have h9 := H.Ar
        have h10 : 2 * w - s = 2 * h - r := by have := H.hr; have := H.hs; rw [h2] at *; linarith
        have haA : 47 / 100 ≤ a * A := by
          have h11 := H.ha; have h12 := H.R2A; have h13 := H.RA
          have h14 : R ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ (by linarith) h12 2
          have h15 := mul_le_mul_of_nonneg_left h14 h7
          have h16 : 47 / 100 * A ≤ (a * A) * A := by linarith [H.he]
          exact le_of_mul_le_mul_right h16 (by linarith)
        have h11 : a * s * (h / 10) ≤ a * s * (2 * w - s) := by rw [h10]; gcongr; linarith
        have h12 : 0 ≤ h * a * del := by positivity
        have h13 : 0 ≤ h * (1 - 2 * A * a) := by positivity
        have h14 : a * (A / 5) * (h / 10) ≤ a * (2 * del + s) * (h / 10) := by gcongr; linarith
        have h15 : 47 / 100 * h ≤ a * A * h := by gcongr
        linarith
    calc et ^ 2 ≤ V * w := hV'
      _ ≤ V * (250 * Cy) := by gcongr
      _ = _ := by ring

/-- The transition for `σ = 1` and `h ≤ A`: here the two coordinates cancel up to `h + e`. -/
lemma trans_two (hA : 100 ≤ A) (he : e ≤ A / 20) (hr : 3 / 2 * A ≤ r) (hr' : r ≤ 9 / 5 * A)
    (h' : σ = 1) (hhA : h ≤ A) :
    3 * |D| + (del + et) * |X - σ * Y| ≤ 3 * M + 510 * (et * (h + e)) ∧
      et * (h + e) ≤ 100 * (e * et ^ 2 / A + Cy * V) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := H.tail hA he hr
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := H.trans_facts hA he hr hr'
  obtain ⟨v1, -, v3⟩ := t8 h'
  have hd := H.del0; have hq0 := H.q0; have hp1 := H.p1; have hc₁0 := H.c₁0; have hCy := H.Cy0; have hV := H.V0
  have h1 := H.h1; have he0 := H.e0; have hs := H.s1
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hA0 : 0 < A := by linarith
  have het5 : 5 ≤ et := by linarith
  have hwet : et ≤ w := by linarith
  have hp6 := L2_le (by linarith : 0 ≤ p) t6
  have hpL := L_le (by linarith : 0 ≤ p) t6
  norm_num at hp6 hpL
  have hde : |del - et| ≤ 2 * (h + e) := abs_le.2 ⟨by linarith, by linarith⟩
  have hpq : |p - q| * A ≤ 8 * (h + e) := by
    have hc := H.hc; have h14 := H.het
    rw [h'] at hc h14
    have h21 : (p - q) * (z * w) = Q * (del - et) + (Q - P) * et := by
      have := H.hp; have := H.hq; have hz' : z = P - del := by linarith [H.hz, H.hP, H.hdel]
      have hw' : w = Q - et := by linarith
      calc (p - q) * (z * w) = (p * z) * w - (q * w) * z := by ring
        _ = P * (Q - et) - Q * (P - del) := by rw [H.hp, H.hq, ← hw', ← hz']
        _ = _ := by ring
    have h22 : |(p - q) * (z * w)| ≤ 11 / 2 * (h + e) * w := by
      have hQ : |Q| ≤ 2 * w := by rw [abs_of_nonneg (by linarith [H.Q1]), ← H.hq]; gcongr
      have hQP : |Q - P| ≤ 3 / 2 * (h + e) := abs_le.2 ⟨by linarith [H.hP, H.he], by linarith [H.hP, H.he]⟩
      rw [h21]
      calc |Q * (del - et) + (Q - P) * et| ≤ |Q| * |del - et| + |Q - P| * |et| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (2 * w) * (2 * (h + e)) + (3 / 2 * (h + e)) * w := by
            have : |et| ≤ w := by rw [abs_of_nonneg (by linarith)]; exact hwet
            gcongr
        _ = _ := by ring
    rw [abs_mul, abs_of_pos (by positivity : 0 < z * w)] at h22
    have h23 : |p - q| * z * w ≤ 11 / 2 * (h + e) * w := by linarith
    have h24 := le_of_mul_le_mul_right h23 hw0
    have h25 : |p - q| * (149 / 200 * A) ≤ |p - q| * z := by gcongr
    linarith
  have hd1 := L1_diff (by linarith : 0 ≤ p) hq0.le (by linarith) u4
  have heA : 0 < h + e := by linarith
  have key1 : et * |p - q| ≤ 4 * (h + e) := by
    have : et * |p - q| ≤ A / 2 * |p - q| := by gcongr
    linarith
  constructor
  · have hXY : |X - σ * Y| ≤ 90 * (h + e) := by
      have h7 : X - σ * Y = (del - et) * ((1 + p) * (1 + p ^ 2)) +
          et * ((1 + p) * (1 + p ^ 2) - (1 + q) * (1 + q ^ 2)) + (c₁ / z - c₂ / w) := by
        have h14 := H.het; rw [h'] at h14
        rw [H.hX, H.hY, h', h14]; ring
      have h8 : |(del - et) * ((1 + p) * (1 + p ^ 2))| ≤ 2 * (h + e) * 9 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + p) * (1 + p ^ 2))]
        gcongr; linarith
      have h9 : |et * ((1 + p) * (1 + p ^ 2) - (1 + q) * (1 + q ^ 2))| ≤ 17 * (4 * (h + e)) := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ et)]
        have := mul_le_mul_of_nonneg_left hd1.1 (by linarith : 0 ≤ et)
        linarith
      have h10 : |c₁ / z - c₂ / w| ≤ 2 := by
        have := abs_le.1 u7; exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [h7]
      refine (abs_add_three _ _ _).trans ?_
      linarith
    have hD : |D| ≤ M + 80 * (et * (h + e)) := by
      have h7 : D = M + (-((del - et) * ((del + et) * (1 + p) ^ 2)) - et * (et * ((1 + p) ^ 2 - (1 + q) ^ 2)) + (c₂ - c₁)) := by
        rw [H.hD]; ring
      have h8 : |(del - et) * ((del + et) * (1 + p) ^ 2)| ≤ 2 * (h + e) * ((3 * et) * 6) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (del + et) * (1 + p) ^ 2)]
        gcongr <;> linarith
      have h9 : |et * (et * ((1 + p) ^ 2 - (1 + q) ^ 2))| ≤ et * (6 * (4 * (h + e))) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ et)]
        have := mul_le_mul_of_nonneg_left hd1.2 (by linarith : 0 ≤ et)
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h10 : 5 * 1 ≤ et * (h + e) := by gcongr; linarith
      have h8 := abs_le.1 h8; have h9 := abs_le.1 h9; have h11 := abs_le.1 u5
      have := H.M8
      rw [h7, abs_le]; constructor <;> linarith
    have h8 : (del + et) * |X - σ * Y| ≤ (3 * et) * (90 * (h + e)) := by
      apply mul_le_mul _ hXY (abs_nonneg _) (by linarith)
      linarith
    have : 0 ≤ et * (h + e) := by positivity
    linarith
  · have h2 : et * e ≤ 20 * (e * et ^ 2 / A) := by
      have h3 : et * e * A ≤ 20 * (e * et ^ 2 / A) * A := by
        have : 20 * (e * et ^ 2 / A) * A = 20 * (e * et ^ 2) := by field_simp
        rw [this]
        have : 0 ≤ (e * et) * (20 * et - A) := mul_nonneg (by positivity) (by linarith)
        linarith
      exact le_of_mul_le_mul_right h3 hA0
    have h3 : et * h ≤ 100 * (Cy * V) := by
      have hC : h * (1 / 5) ≤ Cy := by
        have h4 := H.Cy_pos h'
        have h5 : 0 ≤ a * r * s := by have := H.a0; have := H.r1; have := H.s1; positivity
        have h6 : h * (1 / 5) ≤ h * ds := by gcongr
        linarith
      have hw2A : w ≤ 40 * et := by
        have h7 := H.hr; rw [h'] at h7; linarith [H.rs]
      have h4 : et ≤ 20 * V := by
        have h5 : 2 * et ^ 2 ≤ V * w := by
          have h14 := H.het; rw [h', one_mul] at h14
          have h15 : V * w = et ^ 2 * (1 + q ^ 2) := by rw [H.hV, h14]; field_simp
          have h16 : 1 ≤ q := by
            by_contra h17; push Not at h17
            linarith [mul_lt_mul_of_pos_right h17 hw0, H.hq]
          have h17 : 2 ≤ 1 + q ^ 2 := by nlinarith only [h16]
          rw [h15]; linarith [mul_le_mul_of_nonneg_left h17 (sq_nonneg et)]
        have h6 : V * w ≤ V * (40 * et) := by gcongr
        have h7 : et * et ≤ (20 * V) * et := by linarith
        exact le_of_mul_le_mul_right h7 (by linarith)
      calc et * h ≤ 20 * V * h := by gcongr
        _ = 100 * ((h * (1 / 5)) * V) := by ring
        _ ≤ 100 * (Cy * V) := by gcongr
    have h4 : 0 ≤ e * et ^ 2 / A := by positivity
    linarith

/-- **The transition** `1.5 A ≤ r ≤ 1.8 A` in Lemma 7.3: the change of the weight is at most `10⁵ 𝓔`. The second
part bounds the coefficients: `f' ≤ 3` and `|f̄| ≤ R - r`. -/
theorem transition (hA : 100 ≤ A) (he : e ≤ A / 20) (hr : 3 / 2 * A ≤ r) (hr' : r ≤ 9 / 5 * A) :
    3 * |D| + (del + et) * |X - σ * Y| ≤ 10 ^ 5 * E ∧ M / 5 ≤ E := by
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := H.trans_facts hA he hr hr'
  obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts
  have hM : 1 / 5 * M ≤ ds * M := by have := H.M8; gcongr
  refine ⟨?_, by linarith⟩
  by_cases h' : σ = -1 ∨ A ≤ h
  · have := H.trans_one hA he hr hr' h'; linarith
  · push Not at h'
    have := H.trans_two hA he hr hr' (H.hσ.resolve_right h'.1) h'.2.le; linarith

end UniformGap.MidSite
