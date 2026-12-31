/-
"A Uniform Volume Gap at Equal Weights", Section 7.3: the transition `A/2 - 1 < t ≤ A + 1` in the proof of Lemma 7.4.
-/
import UniformGap.MiddleCoeff

namespace UniformGap.MidSite

lemma L1_diff' {p q b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp2 : p ≤ b) (hq2 : q ≤ b) :
    |(1 + p) * (1 + p ^ 2) - (1 + q) * (1 + q ^ 2)| ≤ (1 + 2 * b + 3 * b ^ 2) * |p - q| ∧
      |(1 + p) ^ 2 - (1 + q) ^ 2| ≤ (2 + 2 * b) * |p - q| := by
  have h1 : (1 + p) * (1 + p ^ 2) - (1 + q) * (1 + q ^ 2) = (1 + p + q + p ^ 2 + p * q + q ^ 2) * (p - q) := by ring
  have h2 : (1 + p) ^ 2 - (1 + q) ^ 2 = (2 + p + q) * (p - q) := by ring
  have h3 : 0 ≤ 1 + p + q + p ^ 2 + p * q + q ^ 2 := by positivity
  have hb : 0 ≤ b := hp.trans hp2
  rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg (by positivity : 0 ≤ 2 + p + q)]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h4 : p ^ 2 ≤ b ^ 2 := by gcongr
    have h5 : q ^ 2 ≤ b ^ 2 := by gcongr
    have h6 : p * q ≤ b * b := by gcongr
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _); linarith

variable {A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ}
variable (H : MidSite A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂)
include H

/-- Facts for `h ≤ A/100`: `Q ≤ 1.01 A`; the differences `P - Q` and `δ - (Q - w)` are at most `2(e + h)`. -/
lemma small_h (hh : h ≤ A / 100) :
    100 ≤ A ∧ Q ≤ 101 / 100 * A ∧ |Q - P| ≤ 2 * (e + h) ∧ |w - x| ≤ h - 1 ∧ (e < h → σ = 1 ∧ A ≤ Q) ∧
      Q - P ≤ 3 / 2 * h ∧ (|Q - w| ≤ 101 / 100 * A → |del - (Q - w)| ≤ 2 * (e + h)) := by
  have h1 := H.h1; have hc := H.hc; have he := H.he; have hP := H.hP; have hQ := H.Q1; have he0 := H.e0
  have hr := H.hr; have hs := H.hs; have hr1 := H.r1; have hs1 := H.s1; have hxw := H.hxw; have hcA := H.cA
  have hd := H.hdel; have hd0 := H.del0; have hc0 := H.c0; have hx := H.x2
  have hA : 100 ≤ A := by linarith
  rcases H.hσ with h' | h' <;> rw [h'] at hc hr hs
  · refine ⟨hA, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      fun h2 => ⟨h', by linarith⟩, by linarith, fun _ => abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine ⟨hA, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      fun h2 => by linarith, by linarith, fun h2 => ?_⟩
    have h2 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `C_y ≥ h d_*/2` as soon as `x ≤ A/2 + h`, in the form `C_y ≥ 0.98 h`. -/
lemma Cy_ds_small (hh : h ≤ A / 100) (hx : x ≤ 51 / 100 * A) : 98 / 100 * h ≤ Cy ∧ 98 / 100 ≤ ds := by
  have h1 := H.Cy_del; have hd := H.hdel; have h2 := H.ds_ge; have h3 := H.s1; have h4 := H.h1
  have hA0 : 0 < A := by linarith [H.A2]
  constructor
  · have h5 : 98 / 100 * h * A ≤ Cy * A := by
      have : h * (49 / 100 * A) ≤ h * del := by gcongr; linarith
      linarith
    exact le_of_mul_le_mul_right h5 hA0
  · have h5 : 98 / 100 * A ≤ ds * A := by linarith
    exact le_of_mul_le_mul_right h5 hA0

/-- In the transition the two profiles differ by `O(e + h)`. -/
lemma add_trans_profiles (hh : h ≤ A / 100) (hx : A / 4 ≤ x) (hx' : x ≤ 51 / 100 * A) :
    |X - Y| ≤ 5500 * (e + h) ∧ |D| ≤ M + 560 * (A * (e + h)) ∧ M / 2 + 24 / 100 * (A * (e + h)) ≤ E := by
  obtain ⟨hA, hQ, hQP, hwx, hσ, hQP', hde⟩ := H.small_h hh
  obtain ⟨hCy, hds⟩ := H.Cy_ds_small hh hx'
  have hA0 : 0 < A := by linarith
  have h1 := H.h1; have he0 := H.e0; have hwx := abs_le.1 hwx; have hp0 := H.p1; have hq0 := H.q0; have hQ1 := H.Q1
  have hz1 : 49 / 200 * A ≤ z := by linarith [H.hz]
  have hw1 : 24 / 100 * A ≤ w := by linarith
  have hw2 : w ≤ 52 / 100 * A := by linarith
  have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := by linarith
  have hp : p ≤ 17 / 4 := by
    by_contra h2; push Not at h2
    linarith [mul_lt_mul_of_pos_right h2 hz0, H.hp, H.hP]
  have hq : q ≤ 17 / 4 := by
    by_contra h2; push Not at h2
    linarith [mul_lt_mul_of_pos_right h2 hw0, H.hq]
  have hdel := H.hdel; have hd0 := H.del0
  have hQw : |Q - w| ≤ 77 / 100 * A := abs_le.2 ⟨by linarith, by linarith⟩
  have hde := hde (by linarith)
  have heh : 1 ≤ e + h := by linarith
  have hpq : |p - q| * A ≤ 63 * (e + h) := by
    have h21 : (p - q) * (z * w) = Q * (del - (Q - w)) + (Q - P) * (Q - w) := by
      have hz' : z = P - del := by linarith [H.hz, H.hP, H.hdel]
      calc (p - q) * (z * w) = (p * z) * w - (q * w) * z := by ring
        _ = P * w - Q * (P - del) := by rw [H.hp, H.hq, ← hz']
        _ = _ := by ring
    have h22 : |p - q| * (z * w) ≤ 18 / 5 * (e + h) * A := by
      rw [← abs_of_pos (by positivity : 0 < z * w), ← abs_mul, h21]
      calc |Q * (del - (Q - w)) + (Q - P) * (Q - w)| ≤ |Q| * |del - (Q - w)| + |Q - P| * |Q - w| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (101 / 100 * A) * (2 * (e + h)) + (2 * (e + h)) * (77 / 100 * A) := by
            have : |Q| ≤ 101 / 100 * A := by rw [abs_of_nonneg (by linarith)]; exact hQ
            gcongr
        _ ≤ _ := by have : 0 ≤ (e + h) * A := by positivity
                    linarith
    have h23 : (49 / 200 * A) * (24 / 100 * A) ≤ z * w := by gcongr
    have h24 := mul_le_mul_of_nonneg_left h23 (abs_nonneg (p - q))
    have h25 : |p - q| * A * A ≤ 63 * (e + h) * A := by
      have : 0 ≤ (e + h) * A := by positivity
      linarith
    exact le_of_mul_le_mul_right h25 hA0
  obtain ⟨g1, g2⟩ := L1_diff' (by linarith : 0 ≤ p) hq0.le hp hq
  norm_num at g1 g2
  have hL := L_le (by linarith : 0 ≤ p) hp
  have hL2 := L2_le (by linarith : 0 ≤ p) hp
  norm_num at hL hL2
  have hc1 : |c₁| ≤ 400 := by
    rw [abs_of_nonneg H.c₁0]
    refine H.c₁_le (by linarith) ?_ (by norm_num)
    have h2 : p ^ 2 ≤ (17 / 4) ^ 2 := by gcongr
    calc p ^ 2 * (p ^ 2 - 1) ≤ (17 / 4) ^ 2 * ((17 / 4) ^ 2 - 1) := by
          apply mul_le_mul h2 (by linarith) (by nlinarith only [hp0]) (by norm_num)
      _ ≤ _ := by norm_num
  have hc2 : |c₂| ≤ 400 := by
    have h2 : c₂ * (w ^ 2 - 1) = q ^ 2 * (q ^ 2 - 1) * w ^ 2 := by
      rcases H.hc₂ with h | h
      · exact h.2
      · linarith [h.1]
    have h3 : q ^ 2 ≤ (17 / 4) ^ 2 := by gcongr
    have h4 : q ^ 2 * (q ^ 2 - 1) ≤ 320 := by nlinarith only [h3, sq_nonneg q]
    have h5 : q ^ 2 * (q ^ 2 - 1) * w ^ 2 ≤ 320 * w ^ 2 := by gcongr
    have h6 : 24 ≤ w := by linarith
    have h7 : c₂ * (w ^ 2 - 1) ≤ 400 * (w ^ 2 - 1) := by nlinarith only [h2, h5, h6]
    have := H.c₂_ge
    exact abs_le.2 ⟨by linarith, le_of_mul_le_mul_right h7 (by nlinarith only [h6])⟩
  have hc1z : |c₁ / z| ≤ 17 := by
    rw [abs_div, abs_of_pos hz0, div_le_iff₀ hz0]; linarith
  have hc2w : |c₂ / w| ≤ 17 := by
    rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have h7 : X - Y = (del - (Q - w)) * ((1 + p) * (1 + p ^ 2)) +
        (Q - w) * ((1 + p) * (1 + p ^ 2) - (1 + q) * (1 + q ^ 2)) + (c₁ / z - c₂ / w) := by
      rw [H.hX, H.hY]; ring
    have h8 : |(del - (Q - w)) * ((1 + p) * (1 + p ^ 2))| ≤ 2 * (e + h) * 101 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + p) * (1 + p ^ 2))]
      gcongr; linarith
    have h9 : |(Q - w) * ((1 + p) * (1 + p ^ 2) - (1 + q) * (1 + q ^ 2))| ≤ (77 / 100 * A) * (64 * |p - q|) := by
      rw [abs_mul]
      have := abs_nonneg (p - q)
      exact mul_le_mul hQw (by linarith) (abs_nonneg _) (by positivity)
    have h10 : |c₁ / z - c₂ / w| ≤ 34 := by
      have := abs_le.1 hc1z; have := abs_le.1 hc2w; exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [h7]
    refine (abs_add_three _ _ _).trans ?_
    linarith
  · have het2 : et ^ 2 = (Q - w) ^ 2 := by rw [H.het, mul_pow, sq σ, H.σσ, one_mul]
    have h7 : D = M + (-((del - (Q - w)) * ((del + (Q - w)) * (1 + p) ^ 2)) -
        (Q - w) ^ 2 * ((1 + p) ^ 2 - (1 + q) ^ 2) + (c₂ - c₁)) := by
      rw [H.hD, het2]; ring
    have h8 : |(del - (Q - w)) * ((del + (Q - w)) * (1 + p) ^ 2)| ≤ 2 * (e + h) * ((152 / 100 * A) * 28) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + p) ^ 2)]
      have : |del + (Q - w)| ≤ 152 / 100 * A := by
        have := abs_le.1 hQw; exact abs_le.2 ⟨by linarith, by linarith⟩
      gcongr; linarith
    have h9 : |(Q - w) ^ 2 * ((1 + p) ^ 2 - (1 + q) ^ 2)| ≤ (77 / 100 * A) ^ 2 * (21 / 2 * |p - q|) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs (Q - w)]
      gcongr
    have h10 : (77 / 100 * A) ^ 2 * (21 / 2 * |p - q|) ≤ 400 * (A * (e + h)) := by
      have h11 := mul_le_mul_of_nonneg_left hpq hA0.le
      have : 0 ≤ A * (e + h) := by positivity
      linarith
    have h10' : 100 * 1 ≤ A * (e + h) := by gcongr
    have h8 := abs_le.1 h8; have h9 := abs_le.1 h9; have h11 := abs_le.1 hc1; have h12 := abs_le.1 hc2
    have := H.M8
    rw [h7, abs_le]; constructor <;> linarith
  · obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts
    have hM : 98 / 100 * M ≤ ds * M := by have := H.M8; gcongr
    have hM8 := H.M8
    rcases le_or_gt h e with h2 | h2
    · have h3 : e * (49 / 100 * A) ≤ e * del := by gcongr; linarith
      have h4 : A * h ≤ A * e := by gcongr
      linarith
    · obtain ⟨-, hAQ⟩ := hσ h2
      have h3 : 2 / 5 * A ≤ V := by
        have h4 := H.V_et
        have h5 : et ^ 2 = (Q - w) ^ 2 := by rw [H.het, mul_pow, sq σ, H.σσ, one_mul]
        have h6 : (48 / 100 * A) ^ 2 ≤ (Q - w) ^ 2 := by gcongr; linarith
        have h7 : V * w ≤ V * (52 / 100 * A) := by have := H.V0; gcongr
        have h8 : 2 / 5 * A * A ≤ V * A := by
          have : 0 ≤ A * A := by positivity
          linarith
        exact le_of_mul_le_mul_right h8 hA0
      have h4 : 98 / 100 * h * (2 / 5 * A) ≤ Cy * V := by
        have := H.Cy0; gcongr
      have h5 : e * (49 / 100 * A) ≤ e * del := by gcongr; linarith
      have : 0 ≤ h * A := by positivity
      have : 0 ≤ e * A := by positivity
      linarith

omit H in
/-- The addition of Lemma 7.4 without its factor `10⁻⁶/h`. -/
lemma add_values {A t : ℝ} (hA : 100 ≤ A) (h0 : 1 ≤ t) (h1 : t ≤ A + 1) :
    |((t + 1) * clamp (2 - 2 * ((t + 1) / A)) - (t - 1) * clamp (2 - 2 * ((t - 1) / A))) / 2| ≤ 3 ∧
      |((t + 1) * clamp (2 - 2 * ((t + 1) / A)) + (t - 1) * clamp (2 - 2 * ((t - 1) / A))) / 2| ≤ A / 2 := by
  have hA0 : 0 < A := by linarith
  have key : ∀ v, 0 ≤ v → v * clamp (2 - 2 * (v / A)) ≤ A / 2 := by
    intro v hv
    have hk0 := clamp_nonneg (2 - 2 * (v / A)); have hk1 := clamp_le_one (2 - 2 * (v / A))
    rcases le_total v (A / 2) with h2 | h2
    · have : v * clamp (2 - 2 * (v / A)) ≤ v * 1 := by gcongr
      linarith
    · rcases le_total v A with h3 | h3
      · have h4 : clamp (2 - 2 * (v / A)) ≤ 2 - 2 * (v / A) := by
          refine max_le ?_ (min_le_right _ _)
          have : v / A ≤ 1 := by rw [div_le_one hA0]; exact h3
          linarith
        have h5 : v * clamp (2 - 2 * (v / A)) ≤ v * (2 - 2 * (v / A)) := by gcongr
        have h6 : A / 2 - v * (2 - 2 * (v / A)) = (2 * v - A) ^ 2 / (2 * A) := by field_simp; ring
        have : 0 ≤ (2 * v - A) ^ 2 / (2 * A) := by positivity
        linarith
      · rw [clamp_of_le, mul_zero]
        · linarith
        · have : 1 ≤ v / A := by rw [le_div_iff₀ hA0]; linarith
          linarith
  have k1 := key (t + 1) (by linarith); have k2 := key (t - 1) (by linarith)
  have hy : 2 - 2 * ((t - 1) / A) = 2 - 2 * ((t + 1) / A) + 4 / A := by field_simp; ring
  rw [hy] at k2 ⊢
  set y := 2 - 2 * ((t + 1) / A)
  have hA4 : 0 < 4 / A := by positivity
  have h4 := clamp_nonneg y; have h5 := clamp_le_one y
  have h6 := clamp_nonneg (y + 4 / A); have h7 := clamp_le_one (y + 4 / A)
  have h8 := clamp_mono (by linarith : y ≤ y + 4 / A)
  have h9 := clamp_diff (by linarith : y ≤ y + 4 / A)
  set k := clamp y
  set k' := clamp (y + 4 / A)
  have h10 : t * (k' - k) ≤ (A + 1) * (4 / A) := by
    apply mul_le_mul <;> linarith
  have h11 : (A + 1) * (4 / A) = 4 + 4 / A := by field_simp
  have h12 : 4 / A ≤ 1 := by rw [div_le_one hA0]; linarith
  have h13 : 0 ≤ t * (k' - k) := mul_nonneg (by linarith) (by linarith)
  have h14 : 0 ≤ (t + 1) * k := mul_nonneg (by linarith) h4
  have h15 : 0 ≤ (t - 1) * k' := mul_nonneg (by linarith) h6
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The change by the addition of Lemma 7.4 for `t = x + w - h > A/2 - 1`, without its factor `10⁻⁶/h`. -/
theorem add_trans (hh : h ≤ A / 100) {t : ℝ} (ht : t = x + w - h) (ht' : A / 2 - 1 < t) :
    -(3 * 10 ^ 4 * E) ≤
      ((t + 1) * clamp (2 - 2 * ((t + 1) / A)) - (t - 1) * clamp (2 - 2 * ((t - 1) / A))) / 2 * D +
      ((t + 1) * clamp (2 - 2 * ((t + 1) / A)) + (t - 1) * clamp (2 - 2 * ((t - 1) / A))) / 2 * (X - Y) := by
  obtain ⟨hA, hQ, hQP, hwx, hσ, hQP', hde⟩ := H.small_h hh
  have hA0 : 0 < A := by linarith
  have hwx := abs_le.1 hwx
  have hE0 : 0 ≤ E := by obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts; linarith
  rcases le_or_gt t (A + 1) with h1 | h1
  · obtain ⟨f1, f2⟩ := add_values hA (by linarith : 1 ≤ t) h1
    have hxw := H.hxw
    obtain ⟨g1, g2, g3⟩ := H.add_trans_profiles hh (by linarith) (by linarith)
    set u := ((t + 1) * clamp (2 - 2 * ((t + 1) / A)) - (t - 1) * clamp (2 - 2 * ((t - 1) / A))) / 2
    set v := ((t + 1) * clamp (2 - 2 * ((t + 1) / A)) + (t - 1) * clamp (2 - 2 * ((t - 1) / A))) / 2
    have h2 : |u * D| ≤ 3 * (M + 560 * (A * (e + h))) := by rw [abs_mul]; gcongr
    have h3 : |v * (X - Y)| ≤ A / 2 * (5500 * (e + h)) := by rw [abs_mul]; gcongr
    have h2 := (abs_le.1 h2).1; have h3 := (abs_le.1 h3).1
    have := H.M8
    have : 0 ≤ A * (e + h) := by have := H.e0; have := H.h1; positivity
    linarith
  · have hz : ∀ v, t - 1 ≤ v → clamp (2 - 2 * (v / A)) = 0 := by
      intro v hv
      apply clamp_of_le
      have : 1 ≤ v / A := by rw [le_div_iff₀ hA0]; linarith
      linarith
    rw [hz _ le_rfl, hz _ (by linarith)]
    have : 0 ≤ 3 * 10 ^ 4 * E := by positivity
    linarith

end UniformGap.MidSite
