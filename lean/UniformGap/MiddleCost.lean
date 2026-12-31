/-
"A Uniform Volume Gap at Equal Weights", Section 7.4: equation (41), the cost of the neighbouring sources against `𝓔`, for each of
the bounds of `N_i`. Here `b ≤ min(x, T)`.
-/
import UniformGap.MiddleSmall

namespace UniformGap.MidSite

variable {A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ}
variable (H : MidSite A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂)
include H

lemma sizes {K : ℝ} (hK : K = A + h + Q) : A ≤ K ∧ h ≤ K ∧ Q ≤ K ∧ 0 < K ∧ x ≤ K ∧ h * A ≤ K ^ 2 ∧ A ^ 2 ≤ K ^ 2 := by
  have h1 := H.h1; have h2 := H.Q1; have h3 := H.A2; have h4 := H.xA
  have hAK : A ≤ K := by linarith
  have hhK : h ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  refine ⟨hAK, hhK, by linarith, by linarith, by linarith, ?_, by gcongr⟩
  calc h * A ≤ K * K := by gcongr
    _ = _ := by ring

/-- Sites with `x ≥ A/8` and `e ≥ T/4`. -/
lemma cost_e {K B b U : ℝ} (hK : K = A + h + Q) (hB : 4 ≤ B) (hBM : 2 * B ≤ M) (hb0 : 0 ≤ b) (hbT : b ≤ T)
    (he : T / 4 ≤ e) (hU : U = min h w) :
    b ^ 2 * (1 + del ^ 2 + U * (del + 1) + min U (del + 1) * V) ≤ 200 * (K ^ 2 * (E * (1 + min A Q / B))) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := H.sizes hK
  obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts
  have hA0 : 0 < A := by linarith [H.A2]
  have h1 := H.h1; have hw := H.w1; have hd := H.del0; have he0 := H.e0; have heA := H.eA; have hV := H.V0
  have hQ1 := H.Q1; have hx := H.x2; have hdx := H.hdel
  have hU0 : 0 ≤ U := by rw [hU]; exact le_min (by linarith) (by linarith)
  have hUh : U ≤ h := by rw [hU]; exact min_le_left _ _
  have hK2 : 0 < K ^ 2 := by positivity
  have hb2 : b ^ 2 ≤ 16 * e ^ 2 := by
    calc b ^ 2 ≤ (4 * e) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hE0 : 0 ≤ E := by linarith
  -- `e δ (δ + U)`
  have g1 : e ^ 2 * (del * (del + U)) ≤ K ^ 2 * (e * del) := by
    have : e * (del + U) ≤ K * K := by gcongr <;> linarith
    calc e ^ 2 * (del * (del + U)) = e * (del + U) * (e * del) := by ring
      _ ≤ K * K * (e * del) := by gcongr
      _ = _ := by ring
  -- `U V`
  have g2 : e ^ 2 * (min U (del + 1) * V) ≤ K ^ 2 * (2 * (Cy * V)) := by
    have h2 : min U (del + 1) ≤ h := (min_le_left _ _).trans hUh
    calc e ^ 2 * (min U (del + 1) * V) ≤ e ^ 2 * (h * V) := by gcongr
      _ = (2 * h * e ^ 2) * (V / 2) := by ring
      _ ≤ (Cy * (4 * A ^ 2)) * (V / 2) := by have := H.Cy_e; gcongr
      _ = A ^ 2 * (2 * (Cy * V)) := by ring
      _ ≤ _ := by gcongr
  -- `1 + U`
  have hds : e ^ 2 ≤ 2 * ds * A ^ 2 := by
    have h2 := H.g_ge; have h3 := H.ds_eq; have h4 := H.a0; have h5 := H.s1
    have h6 : 0 ≤ 2 * a * (2 * del + s) := by positivity
    have h7 : 2 * (1 - 2 * A * a) * A ^ 2 ≤ ds * A ^ 2 := by gcongr; linarith
    linarith
  have hmin : 0 < min A Q := lt_min hA0 (by linarith)
  have hUη : U ≤ min h Q + |et| := by
    have h2 : w ≤ Q + |et| := by
      have h3 : |et| = |Q - w| := by
        rw [H.het, abs_mul]; rcases H.hσ with h' | h' <;> rw [h'] <;> norm_num
      rw [h3]; linarith [neg_abs_le (Q - w)]
    rw [hU]
    rcases min_cases h Q with h3 | h3 <;> rw [h3.1]
    · exact (min_le_left _ _).trans (by linarith [abs_nonneg et])
    · exact (min_le_right _ _).trans h2
  have hη : |et| ≤ 1 + et ^ 2 := by rw [← sq_abs]; nlinarith only [sq_nonneg (|et| - 1), abs_nonneg et]
  have g3 : e ^ 2 * et ^ 2 ≤ K ^ 2 * (e * et ^ 2 / A) := by
    have h2 : e ^ 2 * et ^ 2 = e * A * (e * et ^ 2 / A) := by field_simp
    rw [h2]
    have : e * A ≤ K ^ 2 := by
      have : e * A ≤ A * A := by gcongr
      linarith
    gcongr
  have g4 : A ^ 2 * min h Q ≤ K ^ 2 * min A Q := by
    rcases min_cases A Q with h2 | h2 <;> rw [h2.1]
    · calc A ^ 2 * min h Q ≤ A ^ 2 * h := by gcongr; exact min_le_left _ _
        _ = h * A * A := by ring
        _ ≤ _ := by gcongr
    · calc A ^ 2 * min h Q ≤ A ^ 2 * Q := by gcongr; exact min_le_right _ _
        _ ≤ _ := by gcongr
  have hds0 := H.ds0
  have g5 : e ^ 2 * min h Q ≤ K ^ 2 * (E * (min A Q / B)) := by
    calc e ^ 2 * min h Q ≤ (2 * ds * A ^ 2) * min h Q := by gcongr
      _ = 2 * ds * (A ^ 2 * min h Q) := by ring
      _ ≤ 2 * ds * (K ^ 2 * min A Q) := by gcongr
      _ = K ^ 2 * ((ds * (2 * B)) * (min A Q / B)) := by field_simp
      _ ≤ K ^ 2 * ((ds * M) * (min A Q / B)) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have g6 : e ^ 2 ≤ K ^ 2 * E := by
    calc e ^ 2 ≤ 2 * ds * A ^ 2 := hds
      _ = A ^ 2 * (ds * 2) := by ring
      _ ≤ K ^ 2 * (ds * M) := by gcongr; linarith
      _ ≤ _ := by gcongr; linarith
  have hU2 : e ^ 2 * U ≤ e ^ 2 * (min h Q + (1 + et ^ 2)) := by gcongr; linarith
  have h7 : 0 ≤ 1 + del ^ 2 + U * (del + 1) + min U (del + 1) * V := by
    have : 0 ≤ min U (del + 1) := le_min hU0 (by linarith)
    positivity
  have h8 : K ^ 2 * (e * del) ≤ K ^ 2 * E := by gcongr; linarith
  have h9 : K ^ 2 * (2 * (Cy * V)) ≤ K ^ 2 * (2 * E) := by gcongr; linarith
  have h10 : K ^ 2 * (e * et ^ 2 / A) ≤ K ^ 2 * E := by gcongr; linarith
  have h11 : 0 ≤ K ^ 2 * E := by positivity
  have h12 : 0 ≤ K ^ 2 * (E * (min A Q / B)) := by positivity
  calc _ ≤ 16 * e ^ 2 * (1 + del ^ 2 + U * (del + 1) + min U (del + 1) * V) := by gcongr
    _ = 16 * (e ^ 2 + e ^ 2 * (del * (del + U)) + e ^ 2 * U + e ^ 2 * (min U (del + 1) * V)) := by ring
    _ ≤ 200 * (K ^ 2 * E + K ^ 2 * (E * (min A Q / B))) := by linarith
    _ = _ := by ring

/-- Facts for `e < T/4`. -/
lemma small_e (he : e < T / 4) :
    T / 2 < et ∧ 3 / 4 * T < s + del ∧ 3 / 8 ≤ a * A ∧ e ≤ 2 / 3 * A ∧ T ≤ 3 * A ∧ del + 1 ≤ T := by
  have h1 := H.T_eq; have h2 := H.hT; have h3 := H.rs; have h4 := H.r1; have h5 := H.hdel; have hx := H.xA
  have h6 := H.s1; have he0 := H.e0
  have hA0 : 0 < A := by linarith [H.A2]
  have he23 : e ≤ 2 / 3 * A := by linarith
  refine ⟨by linarith, by linarith, ?_, he23, by linarith [H.eA], by linarith⟩
  have h7 := H.ha; have h8 : R = 2 * A - e := by linarith [H.hR, H.he]
  have h9 : c = A - e := by linarith [H.he]
  have hR : 0 < R ^ 2 := pow_pos (by linarith) 2
  have h10 : 3 / 8 * R ^ 2 ≤ (a * A) * R ^ 2 := by
    have h11 : (a * A) * R ^ 2 = 2 * c * A := by rw [← h7]; ring
    rw [h11, h8, h9]
    have : 0 ≤ (2 * A - 3 * e) * (2 * A + e) := mul_nonneg (by linarith) (by linarith)
    linarith
  exact le_of_mul_le_mul_right h10 hR

/-- Sites with `x ≥ A/8`, `e < T/4`, and `σ = -1` or `h ≥ T/32`. -/
lemma cost_h {K b U : ℝ} (hK : K = A + h + Q) (hb0 : 0 ≤ b) (hbT : b ≤ T)
    (he : e < T / 4) (hU : U = min h w) (hcase : σ = -1 ∨ σ = 1 ∧ T / 32 ≤ h) :
    b ^ 2 * (1 + del ^ 2 + U * (del + 1) + min U (del + 1) * V) ≤ 400 * (K ^ 2 * E) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := H.sizes hK
  obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := H.small_e he
  have hA0 : 0 < A := by linarith [H.A2]
  have h1 := H.h1; have hw := H.w1; have hd := H.del0; have he0 := H.e0; have hV := H.V0
  have hs := H.s1; have hdx := H.hdel; have hx := H.x2; have ha0 := H.a0; have hC0 := H.Cy0; have hds0 := H.ds0
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hw0 : 0 < w := by linarith
  have hU0 : 0 ≤ U := by rw [hU]; exact le_min (by linarith) (by linarith)
  have hUh : U ≤ h := by rw [hU]; exact min_le_left _ _
  have hK2 : 0 < K ^ 2 := by positivity
  have hb2 : b ^ 2 ≤ T ^ 2 := by gcongr
  have hm : min U (del + 1) ≤ h := (min_le_left _ _).trans hUh
  have hm0 : 0 ≤ min U (del + 1) := le_min hU0 (by linarith)
  have hη2 : (T / 2) ^ 2 ≤ et ^ 2 := by gcongr
  rcases hcase with h' | ⟨h', hhT⟩
  · have hc := H.hc; have het := H.het; rw [h'] at hc het
    have hQ1 := H.Q1; have hQw : Q < w := by linarith
    have hh3 : A / 3 ≤ h := by linarith [H.he]
    have hw4 : w ≤ 4 * h := by 
      have h2 := H.hr; rw [h'] at h2; linarith [H.r1, H.xA]
    have hCy : 9 / 64 * (w * T) ≤ Cy * A := by
      have h2 := H.Cy_neg h'
      have h3 : w / 2 ≤ 2 * w - s := by linarith [H.s_eq]
      have h4 : a * s * (w / 2) ≤ a * s * (2 * w - s) := by gcongr
      have h5 : a * del * (w / 2) ≤ a * del * (4 * h) := by gcongr; linarith
      have h6 : 0 ≤ 2 * h * (1 - 2 * A * a) := by have := H.g0; positivity
      have h7 : a * (w / 2) * (3 / 4 * T) ≤ a * (w / 2) * (s + del) := by gcongr
      have h8 : a * (3 / 8 * (w * T)) ≤ Cy := by linarith
      have h9 : 3 / 8 * (3 / 8 * (w * T)) ≤ a * A * (3 / 8 * (w * T)) := by gcongr
      have h10 := mul_le_mul_of_nonneg_right h8 hA0.le
      linarith
    have hCV : 9 / 256 * T ^ 3 ≤ Cy * V * A := by
      have h2 : T ^ 2 / 4 ≤ V * w := by linarith [H.V_et]
      have h3 : 9 / 64 * T * (T ^ 2 / 4) ≤ 9 / 64 * T * (V * w) := by gcongr
      have h4 : 9 / 64 * (w * T) * V ≤ Cy * A * V := by gcongr
      linarith
    have hV2 : V ≤ 2 * T := by
      have hq := H.hq; have hq0 := H.q0
      have hq1 : q ≤ 1 := by
        by_contra h2; push Not at h2; linarith [mul_lt_mul_of_pos_right h2 hw0]
      have h2 : V * w ≤ 2 * T * w := by
        have h3 : V * w = (w - Q) * ((w - Q) * (1 + q ^ 2)) := by rw [H.hV]; field_simp; ring
        have h4 : (w - Q) * (1 + q ^ 2) ≤ w * 2 := by
          have : q ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
          gcongr <;> linarith
        have h5 : w - Q ≤ T := by linarith [H.T_eq]
        rw [h3]
        calc (w - Q) * ((w - Q) * (1 + q ^ 2)) ≤ T * (w * 2) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right h2 hw0
    have hN : 1 + del ^ 2 + U * (del + 1) + min U (del + 1) * V ≤ 6 * (K * T) := by
      have h2 : 1 * 1 ≤ K * T := by gcongr; linarith
      have h3 : del ^ 2 ≤ K * T := by rw [sq]; gcongr <;> linarith
      have h4 : U * (del + 1) ≤ K * T := by gcongr; linarith
      have h5 : min U (del + 1) * V ≤ K * (2 * T) := by gcongr; linarith
      linarith
    calc _ ≤ T ^ 2 * (6 * (K * T)) := by gcongr
      _ = K * (6 * T ^ 3) := by ring
      _ ≤ K * (200 * (E * K)) := by
        have : Cy * V * A ≤ E * K := by
          have h2 : Cy * V ≤ E := by linarith
          exact mul_le_mul h2 k1 hA0.le (by linarith)
        have : 0 ≤ E * K := mul_nonneg (by linarith) k4.le
        exact mul_le_mul_of_nonneg_left (by linarith) k4.le
      _ ≤ _ := by
        have : 0 ≤ K ^ 2 * E := by have := H.M8; have : 0 ≤ E := by linarith
                                   positivity
        linarith
  · have hc := H.hc; have het := H.het; rw [h'] at hc het
    have hwK : w ≤ K := by linarith
    have hCy : 3 / 4 * (h * T) ≤ Cy * A := by
      have h2 := H.Cy_pos h'
      have h3 : 0 ≤ a * r * s := by have := H.r1; positivity
      have h4 : h * (3 / 4 * T) ≤ h * (ds * A) := mul_le_mul_of_nonneg_left (by linarith [H.ds_ge]) (by linarith)
      have h5 := mul_le_mul_of_nonneg_right h2 hA0.le
      have : 0 ≤ a * r * s * A := by positivity
      linarith
    have hE0 : 0 ≤ E := by linarith
    have g1 : h * T ^ 3 ≤ 16 / 3 * (K ^ 2 * E) := by
      have h2 : T ^ 2 / 4 ≤ V * K := by
        have : V * w ≤ V * K := by gcongr
        linarith [H.V_et]
      have h3 : 3 / 4 * (h * T) * (T ^ 2 / 4) ≤ Cy * A * (V * K) := by gcongr
      have h4 : Cy * A * (V * K) ≤ E * (K * K) := by
        have : Cy * V ≤ E := by linarith
        calc Cy * A * (V * K) = Cy * V * (A * K) := by ring
          _ ≤ E * (K * K) := by gcongr
      linarith
    have g2 : T ^ 2 * (h * V) ≤ 4 * (K ^ 2 * E) := by
      have h3 : 3 / 4 * (h * T) * V ≤ Cy * A * V := by gcongr
      have h6 : 0 ≤ Cy * A * V := by positivity
      have h4 : h * T * V * T ≤ 4 / 3 * (Cy * A * V) * (3 * A) := mul_le_mul (by linarith) t5 hT0.le (by linarith)
      have h5 : Cy * V * A ^ 2 ≤ E * K ^ 2 := by gcongr; linarith
      linarith
    have hN : 1 + del ^ 2 + U * (del + 1) + min U (del + 1) * V ≤ 34 * (h * T) + h * V := by
      have h2 : 1 * 1 ≤ h * T := by gcongr
      have h3 : del ^ 2 ≤ (32 * h) * T := by rw [sq]; gcongr <;> linarith
      have h4 : U * (del + 1) ≤ h * T := by gcongr
      have h5 : min U (del + 1) * V ≤ h * V := by gcongr
      linarith
    calc _ ≤ T ^ 2 * (34 * (h * T) + h * V) := by gcongr
      _ = 34 * (h * T ^ 3) + T ^ 2 * (h * V) := by ring
      _ ≤ _ := by linarith [mul_nonneg hK2.le hE0]

/-- Sites with `σ = 1`, `h < T/32`, where the cancellation in `𝒟'` is used. -/
lemma cost_cancel {K b : ℝ} (hK : K = A + h + Q) (hb0 : 0 ≤ b) (hbx : b ≤ x) (hbT : b ≤ T)
    (he : e < T / 4) (h' : σ = 1) (hhT : h < T / 32) : b ^ 2 * ((h + e) * T) ≤ 8 * (K ^ 2 * E) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := H.sizes hK
  obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := H.small_e he
  have hA0 : 0 < A := by linarith [H.A2]
  have h1 := H.h1; have hw := H.w1; have hd := H.del0; have he0 := H.e0; have hV := H.V0; have hs := H.s1; have ha0 := H.a0; have hC0 := H.Cy0; have hds0 := H.ds0
  have hT0 : 0 < T := by linarith
  have hw0 : 0 < w := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hs2 : s ≤ 2 * h := by have := H.hs; rw [h'] at this; linarith [H.hxw]
  have hTd : T ≤ 2 * del := by linarith
  have hc := H.hc; have het := H.het; rw [h'] at hc het
  have hwK : w ≤ K := by linarith
  have hCy : 3 / 4 * (h * T) ≤ Cy * A := by
    have h2 := H.Cy_pos h'
    have h3 : 0 ≤ a * r * s := by have := H.r1; positivity
    have h4 : h * (3 / 4 * T) ≤ h * (ds * A) := mul_le_mul_of_nonneg_left (by linarith [H.ds_ge]) (by linarith)
    have h5 := mul_le_mul_of_nonneg_right h2 hA0.le
    have : 0 ≤ a * r * s * A := by positivity
    linarith
  have hη2 : (T / 2) ^ 2 ≤ et ^ 2 := by gcongr
  have g1 : h * T ^ 3 ≤ 16 / 3 * (K ^ 2 * (Cy * V)) := by
    have h2 : T ^ 2 / 4 ≤ V * K := by
      have : V * w ≤ V * K := by gcongr
      linarith [H.V_et]
    have h3 : 3 / 4 * (h * T) * (T ^ 2 / 4) ≤ Cy * A * (V * K) := by gcongr
    have h4 : Cy * A * (V * K) ≤ Cy * V * (K * K) := by
      calc Cy * A * (V * K) = Cy * V * (A * K) := by ring
        _ ≤ Cy * V * (K * K) := by gcongr
    linarith
  have g2 : b ^ 2 * (e * T) ≤ K ^ 2 * (2 * (e * del)) := by
    have : e * T ≤ 2 * (e * del) := by
      have := mul_le_mul_of_nonneg_left hTd he0; linarith
    have hbK : b ≤ K := hbx.trans k5
    gcongr
  have g3 : b ^ 2 * (h * T) ≤ T ^ 2 * (h * T) := by gcongr
  have h5 : K ^ 2 * E = K ^ 2 * (e * del) + K ^ 2 * (Cy * V) + K ^ 2 * (ds * M + e * et ^ 2 / A + ds * X₂ + Cy * max Y₂ 0) := by
    rw [hE]; ring
  have h6 : 0 ≤ K ^ 2 * (ds * M + e * et ^ 2 / A + ds * X₂ + Cy * max Y₂ 0) := by positivity
  have h7 : 0 ≤ K ^ 2 * (e * del) := by positivity
  have h8 : 0 ≤ K ^ 2 * (Cy * V) := by positivity
  linarith

/-- Sites with `x ≤ A/8`, first estimate. The number `κ` is `A^{1/3}`. -/
lemma cost_small {K b m κ χ : ℝ} (hK : K = A + h + Q) (hb0 : 0 ≤ b) (hbx : b ≤ x) (hxA : x ≤ A / 8)
    (hcase : A / 4 ≤ e ∨ x / 8 ≤ h) (hm : 0 < m) (hmx : m ≤ x) (hκ : 0 ≤ κ) (hκA : κ ^ 3 = A)
    (hχ : χ = min κ (A / m)) :
    b ^ 2 * ((x + h) * X + h * V) ≤ 200 * (K ^ 2 * (E * (1 + h / K * χ))) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := H.sizes hK
  obtain ⟨j1, j2, j3, j4⟩ := H.small_E (by linarith [H.x2])
  obtain ⟨i1, i2, i3, i4⟩ := H.X_small hxA
  have h1 := H.h1; have hd := H.del0; have he0 := H.e0; have hV := H.V0; have hx := H.x2; have hM := H.M8
  have hA0 : 0 < A := by linarith
  have hx0 : 0 < x := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hhV : 0 ≤ h * V := by positivity
  have heA : 0 ≤ e * A := by positivity
  have hw := H.w1
  have hE0 : 0 ≤ E := by linarith
  have hEA : A ^ 2 / 32 ≤ E := by
    by_cases h2 : A / 4 ≤ e
    · have : A / 4 * A ≤ e * A := by gcongr
      linarith
    · push Not at h2
      have h3 := hcase.resolve_left (not_le.2 h2)
      have h4 : 5 / 8 * A ≤ et := by linarith [H.s_eq, H.hdel, H.s1]
      have h5 : w ≤ 9 * h := by
        have h6 := H.hr; have h7 := H.hs; have := H.r1; have := H.s1
        rcases H.hσ with h' | h' <;> rw [h'] at h6 h7 <;> linarith
      have h6 : (5 / 8 * A) ^ 2 ≤ et ^ 2 := by gcongr
      have h7 : V * w ≤ V * (9 * h) := by gcongr
      have : 0 ≤ A ^ 2 := by positivity
      linarith [H.V_et]
  have hb2 : b ^ 2 ≤ x ^ 2 := by gcongr
  have hx2 : x ^ 2 ≤ K ^ 2 := by gcongr
  have hχ0 : 0 ≤ χ := by rw [hχ]; exact le_min hκ (by positivity)
  have g1 : x ^ 2 * (x * X) ≤ 160 * (K ^ 2 * E) := by
    have h2 : A ^ 2 * A ^ 2 ≤ K ^ 2 * (32 * E) := by gcongr; linarith
    linarith
  have g2 : x ^ 2 * X ≤ 160 * (E * (A * χ)) := by
    have hA2 : x * (x ^ 2 * X) ≤ 160 * (E * A ^ 2) := by
      have h2 : A ^ 2 * A ^ 2 ≤ A ^ 2 * (32 * E) := by gcongr; linarith
      linarith
    rcases min_cases κ (A / m) with h2 | h2 <;> rw [h2.1] at hχ <;> rw [hχ]
    · rcases le_total x (κ ^ 2) with h3 | h3
      · have h4 : x ^ 2 ≤ A * κ := by
          calc x ^ 2 ≤ (κ ^ 2) ^ 2 := by gcongr
            _ = κ ^ 3 * κ := by ring
            _ = _ := by rw [hκA]
        calc x ^ 2 * X ≤ (A * κ) * E := by gcongr; linarith
          _ ≤ _ := by
            have : 0 ≤ E * (A * κ) := by positivity
            linarith
      · have h4 : A ^ 2 ≤ x * (A * κ) := by
          calc A ^ 2 = κ ^ 2 * (A * κ) := by rw [← hκA]; ring
            _ ≤ _ := by gcongr
        have h5 : x * (x ^ 2 * X) ≤ x * (160 * (E * (A * κ))) := by
          have : E * A ^ 2 ≤ E * (x * (A * κ)) := by gcongr
          linarith
        exact le_of_mul_le_mul_left h5 hx0
    · have h4 : A ^ 2 ≤ x * (A * (A / m)) := by
        have h5 : x * (A * (A / m)) = x / m * A ^ 2 := by ring
        have h6 : 1 ≤ x / m := by rw [le_div_iff₀ hm]; linarith
        rw [h5]
        have := mul_le_mul_of_nonneg_right h6 (sq_nonneg A); linarith
      have h5 : x * (x ^ 2 * X) ≤ x * (160 * (E * (A * (A / m)))) := by
        have : E * A ^ 2 ≤ E * (x * (A * (A / m))) := by gcongr
        linarith
      exact le_of_mul_le_mul_left h5 hx0
  have g3 : x ^ 2 * (h * X) ≤ 160 * (K ^ 2 * (E * (h / K * χ))) := by
    calc x ^ 2 * (h * X) = h * (x ^ 2 * X) := by ring
      _ ≤ h * (160 * (E * (A * χ))) := by gcongr
      _ ≤ h * (160 * (E * (K * χ))) := by gcongr
      _ = _ := by field_simp
  have g4 : x ^ 2 * (h * V) ≤ K ^ 2 * E := by gcongr; linarith
  have h5 : 0 ≤ K ^ 2 * (E * (h / K * χ)) := by positivity
  have h6 : 0 ≤ K ^ 2 * E := by positivity
  calc _ ≤ x ^ 2 * ((x + h) * X + h * V) := by gcongr
    _ = x ^ 2 * (x * X) + x ^ 2 * (h * X) + x ^ 2 * (h * V) := by ring
    _ ≤ 200 * (K ^ 2 * E + K ^ 2 * (E * (h / K * χ))) := by linarith
    _ = _ := by ring

/-- Sites with `x ≤ A/8`, `e < A/4` and `h < x/8`. -/
lemma cost_small_cancel {K b : ℝ} (hK : K = A + h + Q) (hb0 : 0 ≤ b) (hbx : b ≤ x) (hxA : x ≤ A / 8)
    (he : e < A / 4) (hh : h < x / 8) :
    b ^ 2 * ((h + e * x / A) * X + h * V) ≤ 100 * (K ^ 2 * E) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := H.sizes hK
  obtain ⟨j1, j2, j3, j4⟩ := H.small_E (by linarith [H.x2])
  obtain ⟨i1, i2, i3, i4⟩ := H.X_small hxA
  have h1 := H.h1; have hd := H.del0; have he0 := H.e0; have hV := H.V0; have hx := H.x2; have hM := H.M8
  have hA0 : 0 < A := by linarith
  have hx0 : 0 < x := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hhV : 0 ≤ h * V := by positivity
  have heA : 0 ≤ e * A := by positivity
  have hw := H.w1
  have hw0 : 0 < w := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hb2 : b ^ 2 ≤ x ^ 2 := by gcongr
  have hx2 : x ^ 2 ≤ K ^ 2 := by gcongr
  have hK2 : 0 < K ^ 2 := by positivity
  have h' : σ = 1 := by
    rcases H.hσ with h' | h'
    · exact h'
    · exfalso; have hc := H.hc; rw [h'] at hc; linarith [H.he, H.Q1]
  -- `V ≥ X/50`
  have hXV : X ≤ 50 * V := by
    have hc := H.hc; have het := H.het; rw [h'] at hc het
    have hw9 : w ≤ 9 / 8 * x := by have := H.hs; rw [h'] at this; linarith [H.s1]
    have hQ : 3 / 4 * A ≤ Q := by linarith [H.he]
    have hη : 5 / 8 * A ≤ Q - w := by have := H.hs; rw [h'] at this; linarith [H.s1, H.he]
    have h2 : V * w ^ 3 = (Q - w) ^ 2 * (w ^ 2 + Q ^ 2) := by
      rw [H.hV, ← H.hq]; field_simp
    have h3 : (5 / 8 * A) ^ 2 * ((3 / 4 * A) ^ 2) ≤ V * w ^ 3 := by
      rw [h2]; gcongr; linarith [sq_nonneg w, pow_le_pow_left₀ (by positivity) hQ 2]
    have h4 : V * w ^ 3 ≤ V * (9 / 8 * x) ^ 3 := by gcongr
    have h5 : x ^ 3 * X ≤ x ^ 3 * (50 * V) := by
      have : 0 ≤ x ^ 3 * V := by positivity
      linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have g1 : x ^ 2 * (h * X) ≤ K ^ 2 * (50 * E) := by
    have : h * X ≤ h * (50 * V) := by gcongr
    exact mul_le_mul hx2 (by linarith) (by positivity) hK2.le
  have g2 : x ^ 2 * (e * x / A * X) ≤ 10 * (K ^ 2 * E) := by
    calc x ^ 2 * (e * x / A * X) = e / A * (x ^ 3 * X) := by ring
      _ ≤ e / A * (5 * A ^ 4) := by gcongr
      _ = A ^ 2 * (10 * (e * A / 2)) := by field_simp; ring
      _ ≤ K ^ 2 * (10 * E) := by gcongr; linarith
      _ = _ := by ring
  have g3 : x ^ 2 * (h * V) ≤ K ^ 2 * E := by gcongr; linarith
  have h6 : 0 ≤ K ^ 2 * E := by positivity
  calc _ ≤ x ^ 2 * ((h + e * x / A) * X + h * V) := by gcongr
    _ = x ^ 2 * (h * X) + x ^ 2 * (e * x / A * X) + x ^ 2 * (h * V) := by ring
    _ ≤ _ := by linarith

end UniformGap.MidSite
