/-
"A Uniform Volume Gap at Equal Weights", Section 7.2: the two estimates in the proof of Lemma 7.3 (restoring the margin near the
endpoint), for the endpoint `r ≥ 1.8 A` and for the transition `1.5 A ≤ r ≤ 1.8 A`.
-/
import UniformGap.MiddleSite

namespace UniformGap.MidSite

variable {A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ}
variable (H : MidSite A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂)

lemma L_le {v b : ℝ} (hv : 0 ≤ v) (hb : v ≤ b) : (1 + v) * (1 + v ^ 2) ≤ (1 + b) * (1 + b ^ 2) := by
  have := hv.trans hb; gcongr
lemma L2_le {v b : ℝ} (hv : 0 ≤ v) (hb : v ≤ b) : (1 + v) ^ 2 ≤ (1 + b) ^ 2 := by gcongr

lemma L1_diff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp2 : p ≤ 2) (hq2 : q ≤ 2) :
    |(1 + p) * (1 + p ^ 2) - (1 + q) * (1 + q ^ 2)| ≤ 17 * |p - q| ∧ |(1 + p) ^ 2 - (1 + q) ^ 2| ≤ 6 * |p - q| := by
  have h1 : (1 + p) * (1 + p ^ 2) - (1 + q) * (1 + q ^ 2) = (1 + p + q + p ^ 2 + p * q + q ^ 2) * (p - q) := by ring
  have h2 : (1 + p) ^ 2 - (1 + q) ^ 2 = (2 + p + q) * (p - q) := by ring
  have h3 : 0 ≤ 1 + p + q + p ^ 2 + p * q + q ^ 2 := by positivity
  rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg (by positivity : 0 ≤ 2 + p + q)]
  constructor
  · gcongr; nlinarith [mul_nonneg hp hq]
  · gcongr; linarith

include H

/-- `c₁ ≤ C` from `p² (p² - 1) ≤ 0.99 C` and `z ≥ 10`. -/
lemma c₁_le {C : ℝ} (hz : 10 ≤ z) (hC : p ^ 2 * (p ^ 2 - 1) ≤ 99 / 100 * C) (hC0 : 0 ≤ C) : c₁ ≤ C := by
  have h1 := H.hc₁
  have h3 : 0 < z ^ 2 - 1 := by nlinarith
  have h4 : p ^ 2 * (p ^ 2 - 1) * z ^ 2 ≤ 99 / 100 * C * z ^ 2 := by gcongr
  have h5 : c₁ * (z ^ 2 - 1) ≤ C * (z ^ 2 - 1) := by
    have : 0 ≤ C * (z ^ 2 - 100) := mul_nonneg hC0 (by nlinarith)
    linarith
  exact le_of_mul_le_mul_right h5 h3

/-- The sign of `c₂` is the sign of `Q - w`, for `w ≥ 2`; and `|c₂| ≤ 16` for `q ≤ 2`. -/
lemma c₂_sign (hw : 2 ≤ w) : (w ≤ Q → 0 ≤ c₂) ∧ (Q ≤ w → c₂ ≤ 0) ∧ (q ≤ 2 → c₂ ≤ 16) := by
  have h0 := H.hq; have h1 := H.q0
  have h2 : c₂ * (w ^ 2 - 1) = q ^ 2 * (q ^ 2 - 1) * w ^ 2 := by
    rcases H.hc₂ with h | h
    · exact h.2
    · linarith [h.1]
  have h3 : 0 < w ^ 2 - 1 := by nlinarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h4 : 1 ≤ q := by by_contra h5; nlinarith
    have : 0 ≤ q ^ 2 - 1 := by nlinarith
    have : 0 ≤ c₂ * (w ^ 2 - 1) := by rw [h2]; positivity
    exact nonneg_of_mul_nonneg_left this h3
  · have h4 : q ≤ 1 := by by_contra h5; nlinarith
    have : 0 ≤ 1 - q ^ 2 := by nlinarith
    have : 0 ≤ -c₂ * (w ^ 2 - 1) := by
      have : -c₂ * (w ^ 2 - 1) = q ^ 2 * (1 - q ^ 2) * w ^ 2 := by linarith
      rw [this]; positivity
    linarith [nonneg_of_mul_nonneg_left this h3]
  · have h4 : q ^ 2 * (q ^ 2 - 1) ≤ 12 := by
      have : q ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg q]
    have h5 : q ^ 2 * (q ^ 2 - 1) * w ^ 2 ≤ 12 * w ^ 2 := by gcongr
    nlinarith

/-- Facts shared by both parts: `r ≥ 1.5 A`, `e ≤ A/20`, `A ≥ 100`. -/
lemma tail (hA : 100 ≤ A) (he : e ≤ A / 20) (hr : 3 / 2 * A ≤ r) :
    2 * del + s ≤ A / 2 ∧ del ≤ A / 4 ∧ et = s + del - e ∧ et ≤ A / 2 ∧ 149 / 200 * A ≤ z ∧ p ≤ 7 / 5 ∧ c₁ ≤ 2 ∧
      (σ = 1 → h + A / 2 ≤ w ∧ q ≤ 2 ∧ s ≤ 2 * h) ∧ (σ = -1 → w ≤ h ∧ 19 / 20 * A ≤ h) := by
  have h1 := H.Ar; have h2 := H.s_eq; have h3 := H.s1; have h4 := H.del0; have h5 := H.hz; have h6 := H.hdel
  have h7 := H.hp; have h8 := H.hP; have h9 := H.p1; have h10 := H.e0; have hq := H.hq; have hQ := H.Q1
  have hz : 149 / 200 * A ≤ z := by linarith
  have hp : p ≤ 7 / 5 := by by_contra h; push Not at h; nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, hz, hp, ?_, fun h' => ?_, fun h' => ?_⟩
  · refine H.c₁_le (by linarith) ?_ (by norm_num)
    have h11 : p ^ 2 ≤ 49 / 25 := by nlinarith
    nlinarith
  · have hr' := H.hr; have hc := H.hc; have hs := H.hs; rw [h'] at hr' hc hs
    have hw : h + A / 2 ≤ w := by linarith [H.xA]
    refine ⟨hw, ?_, by linarith [H.hxw]⟩
    by_contra h12; push Not at h12
    have := H.cA; have := H.h1; nlinarith
  · have hr' := H.hr; have hc := H.hc; rw [h'] at hr' hc
    exact ⟨by linarith [H.xA], by linarith [H.he]⟩

set_option maxHeartbeats 800000 in
/-- **The endpoint** `r ≥ 1.8 A` in Lemma 7.3. -/
theorem endpoint (hA : 100 ≤ A) (he : e ≤ A / 20) (hr : 9 / 5 * A ≤ r) :
    4 / 5 * M - 1000 * E ≤ D - (del + et) * (X - σ * Y) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := H.tail hA he (by linarith)
  obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts
  have hM := H.M8; have hd := H.del0; have he0 := H.e0; have hs := H.s1; have hCy := H.Cy0; have hV := H.V0
  have hCd := H.Cy_del; have hp1 := H.p1; have hq0 := H.q0; have h1 := H.h1; have hw1 := H.w1
  have hAr := H.Ar
  have hz : 179 / 200 * A ≤ z := by linarith [H.hz, H.hdel]
  have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := by linarith
  have hA0 : 0 < A := by linarith
  have hp : p ≤ 9 / 8 := by have := H.hp; have := H.hP; by_contra h; push Not at h; nlinarith
  have hc₁ : c₁ ≤ 7 / 20 := by
    refine H.c₁_le (by linarith) ?_ (by norm_num)
    have h11 : p ^ 2 ≤ 81 / 64 := by nlinarith
    nlinarith
  have hc₁0 := H.c₁0
  have hc₂ := H.c₂_ge
  have hDr : del + et ≤ A / 5 := by linarith [H.Rr, H.R2A]
  have hcz : c₁ / z ≤ 1 / A := by rw [div_le_div_iff₀ hz0 hA0]; nlinarith
  have hcz0 : 0 ≤ c₁ / z := by positivity
  set L := (1 + p) * (1 + p ^ 2) with hL
  have hL0 : 0 ≤ L := by positivity
  have hL5 : L ≤ 5 := by
    calc L ≤ (1 + 9 / 8) * (1 + (9 / 8) ^ 2) := by rw [hL]; gcongr
      _ ≤ 5 := by norm_num
  have hp2 : (1 + p) ^ 2 ≤ 5 := by
    calc (1 + p) ^ 2 ≤ (1 + 9 / 8) ^ 2 := by gcongr
      _ ≤ 5 := by norm_num
  have hσY : σ * Y = et * ((1 + q) * (1 + q ^ 2)) + σ * (c₂ / w) := by rw [H.hY, H.het]; ring
  have hD0 : del ^ 2 * (1 + p) ^ 2 ≤ del ^ 2 * 5 := mul_le_mul_of_nonneg_left hp2 (sq_nonneg del)
  rcases le_or_gt et (del / 2) with hcase | hcase
  · -- `η ≤ δ/2`, so that `δ ≤ 2e`
    have h2e : del ≤ 2 * e := by linarith
    have hD : M - 5 * del ^ 2 - 7 / 20 - 1 / 3 ≤ D := by
      rw [H.hD]; have : 0 ≤ et ^ 2 * (1 + q) ^ 2 := by positivity
      linarith
    have hdd : del ^ 2 ≤ 2 * (e * del) := by
      have := mul_le_mul_of_nonneg_right h2e hd; linarith
    rcases le_or_gt (del + et) 0 with h0 | h0
    · have hX : 0 ≤ X := by linarith [H.X_ge]
      have hY : 0 ≤ (del + et) * (σ * Y) := by
        rcases H.hc₂ with ⟨hw, -⟩ | ⟨hw, hQ1, hc0⟩
        · refine mul_nonneg_of_nonpos_of_nonpos h0 ?_
          have hneg : et ≤ 0 := by linarith
          have h11 : et * ((1 + q) * (1 + q ^ 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
          have h12 : σ * (c₂ / w) ≤ 0 := by
            have h13 := H.c₂_sign hw; have h14 := H.het
            rcases H.hσ with h' | h' <;> rw [h'] at h14 ⊢
            · have := h13.2.1 (by linarith)
              have := div_nonpos_of_nonpos_of_nonneg this hw0.le; linarith
            · have := h13.1 (by linarith)
              have := div_nonneg this hw0.le; linarith
          rw [hσY]; linarith
        · have h14 := H.het; rw [hw, hQ1, sub_self, mul_zero] at h14
          have : del + et = 0 := by linarith
          rw [this, zero_mul]
      have : 0 ≤ -(del + et) * X := mul_nonneg (by linarith) hX
      linarith
    · have hX : (del + et) * X ≤ 3 / 2 * del * (5 * del) + 1 / 5 := by
        rw [H.hX, mul_add]
        have h11 : (del + et) * (del * L) ≤ 3 / 2 * del * (5 * del) := by
          have : del * L ≤ del * 5 := mul_le_mul_of_nonneg_left hL5 hd
          have h12 : 0 ≤ del * L := by positivity
          exact mul_le_mul (by linarith) (by linarith) h12 (by linarith)
        have h12 : (del + et) * (c₁ / z) ≤ A / 5 * (1 / A) := by gcongr
        have h13 : A / 5 * (1 / A) = 1 / 5 := by field_simp
        linarith
      have hY : -(3 / 2 * del * (4 * del)) - 2 / 15 - 3 / 2 * (Cy * max Y₂ 0) ≤ (del + et) * (σ * Y) := by
        have hm : 0 ≤ max Y₂ 0 := le_max_right _ _
        have hdd4 : (del + et) * (4 * del) ≤ 3 / 2 * del * (4 * del) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        rcases H.hσ with h' | h'
        · have hw := (t8 h').1
          have h14 := H.het; rw [h', one_mul] at h14
          have h15 : -(4 * del) ≤ et * ((1 + q) * (1 + q ^ 2)) := by
            rcases le_total 0 et with h16 | h16
            · have : 0 ≤ et * ((1 + q) * (1 + q ^ 2)) := by positivity
              linarith
            · have hq1 : q ≤ 1 := by
                have := H.hq; by_contra h17; push Not at h17
                have := mul_lt_mul_of_pos_right h17 hw0
                linarith
              have h17 : (1 + q) * (1 + q ^ 2) ≤ 4 := (L_le hq0.le hq1).trans (by norm_num)
              have h18 : et * 4 ≤ et * ((1 + q) * (1 + q ^ 2)) := mul_le_mul_of_nonpos_left h17 h16
              linarith
          have h19 : -(2 / 3 / A) ≤ c₂ / w := by
            rw [le_div_iff₀ hw0]
            have : 2 / 3 / A * w = 1 / 3 * (2 * w / A) := by ring
            have h20 : 1 ≤ 2 * w / A := by rw [le_div_iff₀ hA0]; linarith
            linarith
          have h21 : (del + et) * (-(4 * del) - 2 / 3 / A) ≤ (del + et) * (σ * Y) := by
            refine mul_le_mul_of_nonneg_left ?_ h0.le
            rw [hσY, h']; linarith
          have h22 : (del + et) * (2 / 3 / A) ≤ A / 5 * (2 / 3 / A) := by gcongr
          have h23 : A / 5 * (2 / 3 / A) = 2 / 15 := by field_simp; norm_num
          have := mul_nonneg hCy hm
          linarith
        · have hh := (t9 h').2
          have h14 := H.het; rw [h'] at h14
          have h15 : σ * Y = 4 * et - Y₂ := by rw [h', H.hY₂]; linarith
          have h16 : -(4 * del) - max Y₂ 0 ≤ σ * Y := by
            have := le_max_left Y₂ 0; rw [h15]; linarith
          have h17 := mul_le_mul_of_nonneg_left h16 h0.le
          have h18 : del ≤ Cy := by
            have : del * A ≤ Cy * A := by
              have := mul_nonneg hd (by linarith : 0 ≤ h - 19 / 20 * A); have := mul_nonneg hd hA0.le
              linarith
            exact le_of_mul_le_mul_right this hA0
          have h19 : (del + et) * max Y₂ 0 ≤ 3 / 2 * Cy * max Y₂ 0 :=
            mul_le_mul_of_nonneg_right (by linarith) hm
          linarith
      linarith
  · -- `η > δ/2`
    have het0 : 0 < et := by linarith
    have hw2 : 2 ≤ w := by
      rcases H.hc₂ with ⟨hw, -⟩ | ⟨hw, hQ1, -⟩
      · exact hw
      · have h14 := H.het; rw [hw, hQ1, sub_self, mul_zero] at h14; linarith
    have hsc : 0 ≤ σ * (c₂ / w) := by
      have h13 := H.c₂_sign hw2; have h14 := H.het
      rcases H.hσ with h' | h' <;> rw [h'] at h14 ⊢
      · have := div_nonneg (h13.1 (by linarith)) hw0.le; linarith
      · have := div_nonpos_of_nonpos_of_nonneg (h13.2.1 (by linarith)) hw0.le; linarith
    have hq2 : q ≤ 13 / 10 := by
      have h14 := H.hq; have h15 := H.hc
      rcases H.hσ with h' | h' <;> rw [h'] at h15
      · have hr' := H.hr; rw [h'] at hr'
        by_contra h16; push Not at h16
        have := mul_lt_mul_of_pos_right h16 hw0
        linarith [H.cA, H.xA]
      · have h14' := H.het; rw [h'] at h14'
        by_contra h16; push Not at h16
        have := mul_lt_mul_of_pos_right h16 hw0
        linarith
    set k := max (p - q) 0 with hk
    have hk0 : 0 ≤ k := le_max_right _ _
    have hpk : p - q ≤ k := le_max_left _ _
    -- the bound for `p - q`
    have hkb : k * A ≤ 2 * e + 4 * h * et / w := by
      have h20 : 0 ≤ 4 * h * et / w := by positivity
      rw [hk, max_mul_of_nonneg _ _ hA0.le]
      refine max_le ?_ (by linarith)
      have hc := H.hc; have h14 := H.het
      rcases H.hσ with h' | h' <;> rw [h'] at hc h14
      · have h21 : (p - q) * (z * w) = Q * (del - et) + (Q - P) * et := by
          have := H.hp; have := H.hq; have hz' : z = P - del := by linarith [H.hz, H.hP, H.hdel]
          have hw' : w = Q - et := by linarith
          calc (p - q) * (z * w) = (p * z) * w - (q * w) * z := by ring
            _ = P * (Q - et) - Q * (P - del) := by rw [H.hp, H.hq, ← hw', ← hz']
            _ = _ := by ring
        have h22 : Q * (del - et) + (Q - P) * et ≤ (13 / 10 * w) * e + 3 / 2 * h * et := by
          have h23 : Q ≤ 13 / 10 * w := by rw [← H.hq]; gcongr
          have h24 : Q * (del - et) ≤ Q * e := by have := H.Q1; gcongr; linarith
          have h25 : Q * e ≤ (13 / 10 * w) * e := by gcongr
          have h26 : (Q - P) * et ≤ 3 / 2 * h * et := by
            gcongr; linarith [H.hP, H.he]
          linarith
        rw [← sub_nonneg]
        have h27 : 0 ≤ (2 * e + 4 * h * et / w - (p - q) * A) * (z * w) := by
          have h28 : (2 * e + 4 * h * et / w - (p - q) * A) * (z * w) =
              2 * e * (z * w) + 4 * h * et * z - A * ((p - q) * (z * w)) := by field_simp
          rw [h28, h21]
          have h29 := mul_le_mul_of_nonneg_left h22 hA0.le
          have h30 : 0 ≤ (e * w) * (z - 179 / 200 * A) := mul_nonneg (by positivity) (by linarith)
          have h31 : 0 ≤ (h * et) * (z - 179 / 200 * A) := mul_nonneg (by positivity) (by linarith)
          have h32 : 0 ≤ (e * w) * A := by positivity
          have h33 : 0 ≤ (h * et) * A := by positivity
          linarith
        exact nonneg_of_mul_nonneg_left h27 (by positivity)
      · have hwh := (t9 h').1; have hh := (t9 h').2
        have h21 : 1 - q = et / w := by
          rw [eq_div_iff hw0.ne']; have := H.hq; linarith
        have h22 : p - 1 = del / z := by rw [eq_div_iff hz0.ne', H.pz]
        have h23 : p - q = del / z + et / w := by linarith
        have h24 : del / z * A ≤ 5 / 2 * et := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hz0]
          have : 0 ≤ et * (z - 179 / 200 * A) := mul_nonneg het0.le (by linarith)
          have : 0 ≤ (et - del / 2) * A := mul_nonneg (by linarith) hA0.le
          have : 0 ≤ et * A := by positivity
          linarith
        have h25 : et ≤ h * et / w := by
          rw [le_div_iff₀ hw0]; linarith only [mul_le_mul_of_nonneg_left hwh het0.le]
        have h26 : et / w * A ≤ 20 / 19 * (h * et / w) := by
          have : et / w * A ≤ et / w * (20 / 19 * h) := by gcongr; linarith
          have h27 : et / w * (20 / 19 * h) = 20 / 19 * (h * et / w) := by ring
          linarith
        have h28 : 4 * h * et / w = 4 * (h * et / w) := by ring
        rw [h23, add_mul, h28]; linarith
    -- the polynomials
    have hLq : L ≤ (1 + q) * (1 + q ^ 2) + 17 * k ∧ (1 + p) ^ 2 ≤ (1 + q) ^ 2 + 6 * k := by
      rcases le_total p q with h20 | h20
      · constructor
        · have : L ≤ (1 + q) * (1 + q ^ 2) := by rw [hL]; gcongr
          linarith
        · have : (1 + p) ^ 2 ≤ (1 + q) ^ 2 := by gcongr
          linarith
      · have h21 := L1_diff (by linarith : 0 ≤ p) hq0.le (by linarith) (by linarith)
        rw [abs_of_nonneg (by linarith : 0 ≤ p - q)] at h21
        have h22 := le_abs_self ((1 + p) * (1 + p ^ 2) - (1 + q) * (1 + q ^ 2))
        have h23 := le_abs_self ((1 + p) ^ 2 - (1 + q) ^ 2)
        constructor <;> linarith
    set Lq := (1 + q) * (1 + q ^ 2) with hLqd
    have hLq0 : 0 ≤ Lq := by positivity
    have hLq7 : Lq ≤ 7 := by
      calc Lq ≤ (1 + 13 / 10) * (1 + (13 / 10) ^ 2) := by rw [hLqd]; gcongr
        _ ≤ 7 := by norm_num
    have hq6 : (1 + q) ^ 2 ≤ 6 := by
      calc (1 + q) ^ 2 ≤ (1 + 13 / 10) ^ 2 := by gcongr
        _ ≤ 6 := by norm_num
    have hmain : -(63 * (k * (del * et))) - 26 * (e * del) ≤
        -(del ^ 2 * (1 + p) ^ 2) + et ^ 2 * (1 + q) ^ 2 + (del + et) * (et * Lq - del * L) := by
      have h20 := mul_le_mul_of_nonneg_left hLq.2 (sq_nonneg del)
      have h21 := mul_le_mul_of_nonneg_left hLq.1 (by positivity : 0 ≤ (del + et) * del)
      have h22 : k * del ^ 2 ≤ 2 * (k * (del * et)) := by
        have : 0 ≤ k * del * (2 * et - del) := mul_nonneg (by positivity) (by linarith)
        linarith
      have h23 : -(26 * (e * del)) ≤ (et - del) * ((del + et) * ((1 + q) ^ 2 + Lq)) := by
        have h26 : 0 ≤ (del + et) * ((1 + q) ^ 2 + Lq) := by positivity
        rcases le_total del et with h24 | h24
        · have := mul_nonneg (sub_nonneg.2 h24) h26; linarith
        · have h25 : (del + et) * ((1 + q) ^ 2 + Lq) ≤ (2 * del) * 13 := by
            apply mul_le_mul <;> first | linarith | positivity
          have h27 : (del - et) * ((del + et) * ((1 + q) ^ 2 + Lq)) ≤ e * ((2 * del) * 13) := by
            apply mul_le_mul <;> first | linarith
          linarith
      linarith only [h20, h21, h22, h23]
    have hkE : k * (del * et) ≤ e * del + 2 * (Cy * V) := by
      have h20 : k * (del * et) * A ≤ (e * del + 2 * (Cy * V)) * A := by
        have h21 := mul_le_mul_of_nonneg_right hkb (by positivity : 0 ≤ del * et)
        have h22 : (2 * e + 4 * h * et / w) * (del * et) = 2 * et * (e * del) + 2 * (2 * h * del) * (et ^ 2 / w) := by
          field_simp; ring
        have h23 : 2 * et * (e * del) ≤ A * (e * del) := by gcongr; linarith
        have h24 : et ^ 2 / w ≤ V := by rw [div_le_iff₀ hw0]; exact H.V_et
        have h25 : (2 * h * del) * (et ^ 2 / w) ≤ (Cy * A) * V := by
          apply mul_le_mul hCd h24 <;> positivity
        linarith
      exact le_of_mul_le_mul_right h20 hA0
    have hfin : D - (del + et) * (X - σ * Y) = M + (-(del ^ 2 * (1 + p) ^ 2) + et ^ 2 * (1 + q) ^ 2 +
        (del + et) * (et * Lq - del * L)) - c₁ + c₂ - (del + et) * (c₁ / z) + (del + et) * (σ * (c₂ / w)) := by
      rw [hσY, H.hD, H.hX]; ring
    have h30 : (del + et) * (c₁ / z) ≤ A / 5 * (1 / A) := by gcongr
    have h31 : A / 5 * (1 / A) = 1 / 5 := by field_simp
    have h32 : 0 ≤ (del + et) * (σ * (c₂ / w)) := mul_nonneg (by linarith) hsc
    rw [hfin]; linarith

end UniformGap.MidSite
