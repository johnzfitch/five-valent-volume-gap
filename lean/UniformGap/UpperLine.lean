/-
"A Uniform Volume Gap at Equal Weights", Section 5: the initial line for `D₀ ≥ 0`, the line after the bend and
the lower bound of `ρ`, in real variables. Notation as in `UpperReal.lean`.
-/
import UniformGap.UpperReal

namespace UniformGap.UpperReal

/-! ### The initial line, `D₀ ≥ 0` -/

/-- The identity `eq:basicline` of the TeX, the line with `γ = 1/16`. -/
theorem basic_line (M z w P Q Vz Vw β : ℝ) :
    (15 / 16 * (2 * (z - P) + β) + ((z - P) - (w - Q) + β) / 16 + β) * Vz -
      (15 / 16 * (2 * (z - P) + β) + ((z - P) - (w - Q) + β) / 16 - β) * Vw +
      1 / 16 * margin M z w P Q Vz Vw =
    1 / 16 * (M + (2 * (w ^ 2 - Q ^ 2) - Q * Vw) - (2 * (z ^ 2 - P ^ 2) - P * Vz)) +
      2 * ((z - P) - (w - Q) + β) * Vz + 31 / 16 * ((w - Q) * Vz - (z - P) * Vw) := by
  unfold margin; ring

/-- The estimate `eq:deep` of the TeX: `y < 0`. -/
theorem init_neg {M z w P Q Vz Vw β : ℝ} (hl : 0 ≤ z - P) (hy : w - Q ≤ 0) (hβ : 0 ≤ β)
    (hQ : 0 ≤ Q) (h1 : z - P ≤ Vz) (h2 : Vz ≤ 52 / 11 * (z - P)) (h3 : Vw ≤ 4 * (w - Q))
    (h4 : 2 * (z ^ 2 - P ^ 2) - P * Vz ≤ 8 * (z - P) ^ 2) :
    1 / 16 * (M + 2 * (w - Q) ^ 2) ≤
      (15 / 16 * (2 * (z - P) + β) + ((z - P) - (w - Q) + β) / 16 + β) * Vz -
      (15 / 16 * (2 * (z - P) + β) + ((z - P) - (w - Q) + β) / 16 - β) * Vw +
      1 / 16 * margin M z w P Q Vz Vw := by
  rw [basic_line]
  have a1 : 2 * (w - Q) ^ 2 ≤ 2 * (w ^ 2 - Q ^ 2) - Q * Vw := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hQ]
  have a2 : ((z - P) - (w - Q)) * (z - P) ≤ ((z - P) - (w - Q) + β) * Vz :=
    mul_le_mul (by linarith) h1 hl (by linarith)
  have a3 : (w - Q) * (52 / 11 * (z - P)) ≤ (w - Q) * Vz := mul_le_mul_of_nonpos_left h2 hy
  have a4 := mul_le_mul_of_nonneg_left h3 hl
  have a5 : 0 ≤ (z - P) * -(w - Q) := mul_nonneg hl (by linarith)
  nlinarith [sq_nonneg (z - P)]

/-- The adverse difference, case `t ≥ v`. -/
theorem adverse_ge {l y t v D₀ : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) (hv : 0 ≤ v) (hvt : v ≤ t)
    (ht : t ≤ 1) (hD : 0 ≤ D₀) (hly : l - y ≤ D₀) :
    l ^ 2 * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) - y ^ 2 * (2 + 3 * v + 2 * v ^ 2 + v ^ 3) ≤
      2 * l * D₀ * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) + 10 * l * y * (t - v) := by
  have ht0 : 0 ≤ t := hv.trans hvt
  have hv1 : v ≤ 1 := hvt.trans ht
  have hd : 0 ≤ t - v := by linarith
  have h2 : (2 + 3 * t + 2 * t ^ 2 + t ^ 3) - (2 + 3 * v + 2 * v ^ 2 + v ^ 3) ≤ 10 * (t - v) := by
    have : 3 + 2 * (t + v) + (t ^ 2 + t * v + v ^ 2) ≤ 10 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hd]
  have h2' : 0 ≤ (2 + 3 * t + 2 * t ^ 2 + t ^ 3) - (2 + 3 * v + 2 * v ^ 2 + v ^ 3) := by
    have := pow_le_pow_left₀ hv hvt 2
    have := pow_le_pow_left₀ hv hvt 3
    linarith
  have hH : 0 ≤ 2 + 3 * t + 2 * t ^ 2 + t ^ 3 := by positivity
  have hHv : 0 ≤ 2 + 3 * v + 2 * v ^ 2 + v ^ 3 := by positivity
  generalize 2 + 3 * t + 2 * t ^ 2 + t ^ 3 = S at *
  generalize 2 + 3 * v + 2 * v ^ 2 + v ^ 3 = T at *
  have hlD : 0 ≤ 2 * l * D₀ * S := by positivity
  rcases le_total y l with h | h
  · have a1 : (l ^ 2 - y ^ 2) * S ≤ 2 * l * D₀ * S := by
      apply mul_le_mul_of_nonneg_right _ hH
      nlinarith [mul_le_mul_of_nonneg_right hly (show 0 ≤ l + y by linarith)]
    have a2 : y ^ 2 * (S - T) ≤ l * y * (10 * (t - v)) :=
      mul_le_mul (by nlinarith) h2 h2' (by positivity)
    nlinarith
  · have a1 : l ^ 2 * T ≤ y ^ 2 * T := mul_le_mul_of_nonneg_right (by nlinarith) hHv
    have a2 : l ^ 2 * (S - T) ≤ l * y * (10 * (t - v)) :=
      mul_le_mul (by nlinarith) h2 h2' (by positivity)
    nlinarith

/-- The adverse difference, case `v ≥ t`. -/
theorem adverse_le {l y t v D₀ : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (htv : t ≤ v)
    (hD : 0 ≤ D₀) (hly : l - y ≤ D₀) :
    l ^ 2 * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) - y ^ 2 * (2 + 3 * v + 2 * v ^ 2 + v ^ 3) ≤
      2 * l * D₀ * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) := by
  have h2 : 2 + 3 * t + 2 * t ^ 2 + t ^ 3 ≤ 2 + 3 * v + 2 * v ^ 2 + v ^ 3 := by
    have := pow_le_pow_left₀ ht0 htv 2
    have := pow_le_pow_left₀ ht0 htv 3
    linarith
  have hH : 0 ≤ 2 + 3 * t + 2 * t ^ 2 + t ^ 3 := by positivity
  generalize 2 + 3 * t + 2 * t ^ 2 + t ^ 3 = S at *
  generalize 2 + 3 * v + 2 * v ^ 2 + v ^ 3 = T at *
  have hlD : 0 ≤ 2 * l * D₀ * S := by positivity
  have a3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg y)
  rcases le_total y l with h | h
  · have a1 : (l ^ 2 - y ^ 2) * S ≤ 2 * l * D₀ * S := by
      apply mul_le_mul_of_nonneg_right _ hH
      nlinarith [mul_le_mul_of_nonneg_right hly (show 0 ≤ l + y by linarith)]
    linarith
  · have a1 : l ^ 2 * S ≤ y ^ 2 * S := mul_le_mul_of_nonneg_right (by nlinarith) hH
    linarith

/-- The claim `E ≥ (5/9)(D₀ + y(t - v))` for `t ≥ v`. Here `k₀ = H - td`. -/
theorem E_ge {w t v D₀ k₀ e : ℝ} (hw : 1 ≤ w) (hv : 0 ≤ v) (hv1 : v ≤ 1) (hvt : v ≤ t)
    (hD : 0 ≤ D₀) (hk : 1 ≤ k₀) (hwk : w * (t - v) = k₀ - D₀)
    (he : e ≤ 0 ∨ 2 ≤ w ∧ e * (w ^ 2 - 1) = w * (1 - v ^ 2) * v ^ 2) :
    5 / 9 * (D₀ + (w - v * w) * (t - v)) ≤
      D₀ * (1 + t + t ^ 2 + t ^ 3) +
        (w - v * w) * ((1 + t + t ^ 2 + t ^ 3) - (1 + v + v ^ 2 + v ^ 3)) - e := by
  have ht0 : 0 ≤ t := hv.trans hvt
  have hd : 0 ≤ t - v := by linarith
  have hy : 0 ≤ w - v * w := by nlinarith
  have hyd : 0 ≤ (w - v * w) * (t - v) := mul_nonneg hy hd
  have hD1 : D₀ ≤ D₀ * (1 + t + t ^ 2 + t ^ 3) := by
    nlinarith [mul_nonneg hD (show 0 ≤ t + t ^ 2 + t ^ 3 by positivity)]
  have hconv : (t - v) * (1 + 2 * v + 3 * v ^ 2) ≤
      (1 + t + t ^ 2 + t ^ 3) - (1 + v + v ^ 2 + v ^ 3) := by
    have : (1 + t + t ^ 2 + t ^ 3) - (1 + v + v ^ 2 + v ^ 3) - (t - v) * (1 + 2 * v + 3 * v ^ 2) =
        (t - v) ^ 2 * (1 + t + 2 * v) := by ring
    have h2 : 0 ≤ (t - v) ^ 2 * (1 + t + 2 * v) := by positivity
    linarith
  have hconv' := mul_le_mul_of_nonneg_left hconv hy
  have hbig : (w - v * w) * (t - v) ≤ (w - v * w) * ((t - v) * (1 + 2 * v + 3 * v ^ 2)) := by
    nlinarith [mul_nonneg hyd (show 0 ≤ 2 * v + 3 * v ^ 2 by positivity)]
  rcases he with he | ⟨hw2, he⟩
  · linarith
  have hwe := corr_le hw2 he
  have he0 := corr_nonneg (by linarith) hv hv1 he
  rcases le_total (1 / 2) D₀ with h | h
  · have : e ≤ 1 / 6 := by nlinarith
    linarith
  · have h1 : 1 / 2 ≤ w * (t - v) := by linarith
    have hw1 : 0 < w ^ 2 - 1 := by nlinarith
    have key : e ≤ 4 / 9 * ((w - v * w) * ((t - v) * (1 + 2 * v + 3 * v ^ 2))) := by
      by_contra hh
      push Not at hh
      have a1 := mul_lt_mul_of_pos_right hh hw1
      rw [he] at a1
      have a2 : 3 * ((1 + v) * v ^ 2) ≤ 1 + 2 * v + 3 * v ^ 2 := by
        nlinarith [mul_nonneg hv (mul_nonneg hv (sub_nonneg.2 hv1)), mul_nonneg hv (sub_nonneg.2 hv1)]
      have a3 : 0 ≤ (1 + v) * v ^ 2 := by positivity
      have b1 : w * (1 - v ^ 2) * v ^ 2 = (w - v * w) * ((1 + v) * v ^ 2) := by ring
      have b2 : (w - v * w) * ((1 + v) * v ^ 2) ≤
          (w - v * w) * ((1 + v) * v ^ 2) * (2 * (w * (t - v))) :=
        le_mul_of_one_le_right (mul_nonneg hy a3) (by linarith)
      have b3 : 2 * w ≤ 4 / 3 * (w ^ 2 - 1) := by nlinarith
      have b4 : (w - v * w) * (t - v) * ((1 + v) * v ^ 2) * (2 * w) ≤
          (w - v * w) * (t - v) * ((1 + v) * v ^ 2) * (4 / 3 * (w ^ 2 - 1)) :=
        mul_le_mul_of_nonneg_left b3 (mul_nonneg hyd a3)
      have b5 : (w - v * w) * (t - v) * (w ^ 2 - 1) * (3 * ((1 + v) * v ^ 2)) ≤
          (w - v * w) * (t - v) * (w ^ 2 - 1) * (1 + 2 * v + 3 * v ^ 2) :=
        mul_le_mul_of_nonneg_left a2 (mul_nonneg hyd hw1.le)
      nlinarith
    linarith

/-- The claim `E ≥ (5/6)E₀ ≥ 5 D₀ H₂(t)/96` for `v > t`. -/
theorem E_le {z w t v D₀ k₀ e H : ℝ} (hw : 0 < w) (hz : 0 < z) (ht0 : 0 ≤ t) (ht : t ≤ 1)
    (htv : t ≤ v) (hk : 1 ≤ k₀) (hwk : w * (t - v) = k₀ - D₀) (hH : 0 ≤ H)
    (hkH : H * (1 - t) ≤ k₀) (he : e ≤ 1 / 6)
    (hc : D₀ ≤ 3 * H ∨ z + w ≤ 2 * (t * z + v * w)) :
    5 / 96 * (D₀ * (2 + 3 * t + 2 * t ^ 2 + t ^ 3)) ≤
      D₀ * (1 + t + t ^ 2 + t ^ 3) +
        (w - v * w) * ((1 + t + t ^ 2 + t ^ 3) - (1 + v + v ^ 2 + v ^ 3)) - e := by
  have hv : 0 ≤ v := ht0.trans htv
  have hD : k₀ ≤ D₀ := by nlinarith [mul_nonneg hw.le (sub_nonneg.2 htv)]
  obtain ⟨T, hT⟩ : ∃ T, T = v ^ 3 + t * v ^ 2 + t ^ 2 * v + t ^ 3 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have e0 : D₀ * (1 + t + t ^ 2 + t ^ 3) +
        (w - v * w) * ((1 + t + t ^ 2 + t ^ 3) - (1 + v + v ^ 2 + v ^ 3)) =
      k₀ * (1 + t + t ^ 2 + t ^ 3) + (D₀ - k₀) * T := by
    have h1 : D₀ = k₀ - w * (t - v) := by linarith
    rw [h1, hT]; ring
  rw [e0]
  have hS : 0 ≤ t + t ^ 2 + t ^ 3 := by positivity
  have h1 : 1 ≤ k₀ * (1 + t + t ^ 2 + t ^ 3) + (D₀ - k₀) * T := by
    nlinarith [mul_nonneg (show 0 ≤ k₀ by linarith) hS, mul_nonneg (sub_nonneg.2 hD) hT0]
  have key : D₀ * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) / 16 ≤
      k₀ * (1 + t + t ^ 2 + t ^ 3) + (D₀ - k₀) * T := by
    have hH1 : (2 + 3 * t + 2 * t ^ 2 + t ^ 3) / 16 ≤ 1 + t + t ^ 2 + t ^ 3 := by
      nlinarith [pow_nonneg ht0 2, pow_nonneg ht0 3]
    have viaT (h : (2 + 3 * t + 2 * t ^ 2 + t ^ 3) / 16 ≤ T) :
        D₀ * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) / 16 ≤
          k₀ * (1 + t + t ^ 2 + t ^ 3) + (D₀ - k₀) * T := by
      nlinarith [mul_le_mul_of_nonneg_left hH1 (show 0 ≤ k₀ by linarith),
        mul_le_mul_of_nonneg_left h (sub_nonneg.2 hD)]
    have t2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht
    have t3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht
    rcases le_total (1 / 2) t with h | h
    · apply viaT
      have a1 := pow_le_pow_left₀ (by norm_num) (h.trans htv) 3
      have a2 := pow_le_pow_left₀ (by norm_num) h 3
      have a3 : (1 / 2 : ℝ) * (1 / 2) ^ 2 ≤ t * v ^ 2 :=
        mul_le_mul h (pow_le_pow_left₀ (by norm_num) (h.trans htv) 2) (by norm_num) ht0
      have a4 : (1 / 2 : ℝ) ^ 2 * (1 / 2) ≤ t ^ 2 * v :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) h 2) (h.trans htv) (by norm_num) (sq_nonneg t)
      rw [hT]
      norm_num at a1 a2 a3 a4
      linarith
    · rcases hc with hc | hc
      · have t2 : t ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ ht0 h 2
        have t3 : t ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ ht0 h 3
        have t4 : t ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ ht0 h 4
        have b1 : H * (1 - t) * (1 + t + t ^ 2 + t ^ 3) ≤ k₀ * (1 + t + t ^ 2 + t ^ 3) :=
          mul_le_mul_of_nonneg_right hkH (by positivity)
        have b2 : H * (1 - t) * (1 + t + t ^ 2 + t ^ 3) = H * (1 - t ^ 4) := by ring
        have b3 : H * (15 / 16) ≤ H * (1 - t ^ 4) :=
          mul_le_mul_of_nonneg_left (by norm_num at t4; linarith) hH
        have b4 : D₀ * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) ≤ 3 * H * 5 :=
          mul_le_mul hc (by norm_num at t2 t3; linarith) (by positivity) (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.2 hD) hT0]
      · apply viaT
        have hv2 : 1 / 2 ≤ v := by
          by_contra hh
          push Not at hh
          nlinarith [mul_lt_mul_of_pos_right hh hw, mul_le_mul_of_nonneg_right h hz.le]
        have a1 := pow_le_pow_left₀ (by norm_num) hv2 3
        have a3 : t * (1 / 2) ^ 2 ≤ t * v ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hv2 2) ht0
        have a4 : t ^ 2 * (1 / 2) ≤ t ^ 2 * v := mul_le_mul_of_nonneg_left hv2 (sq_nonneg t)
        rw [hT]
        norm_num at a1 a3 a4
        nlinarith [pow_nonneg ht0 3, pow_nonneg ht0 2]
  linarith

set_option maxHeartbeats 600000 in
/-- **Section 5.4**, `y ≥ 0`: `2W ≥ (M - 1/3)/16`. -/
theorem init_pos {M z w t v ez ew β H : ℝ} (hz : 0 < z) (hw : 1 ≤ w) (ht0 : 0 ≤ t) (ht : t ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hβ : 1 ≤ β) (hβH : β = H - (z - w))
    (hd : -(z - w) ≤ H - 1) (hD : 0 ≤ (z - t * z) - (w - v * w) + β) (hez : 0 ≤ ez)
    (he : ew ≤ 0 ∨ 2 ≤ w ∧ ew * (w ^ 2 - 1) = w * (1 - v ^ 2) * v ^ 2)
    (hc : v * w ≤ t * z + 2 * H ∨ z + w ≤ 2 * (t * z + v * w))
    {Vz Vw : ℝ} (hVz : Vz = z * (1 - t ^ 4) + ez) (hVw : Vw = w * (1 - v ^ 4) + ew) :
    1 / 16 * (M - 1 / 3) ≤
      (15 / 16 * (2 * (z - t * z) + β) + ((z - t * z) - (w - v * w) + β) / 16 + β) * Vz -
      (15 / 16 * (2 * (z - t * z) + β) + ((z - t * z) - (w - v * w) + β) / 16 - β) * Vw +
      1 / 16 * margin M z w (t * z) (v * w) Vz Vw := by
  rw [basic_line]
  have hl : 0 ≤ z - t * z := by nlinarith
  have hy : 0 ≤ w - v * w := by nlinarith
  have hwe : w * ew ≤ 1 / 3 := by
    rcases he with he | ⟨h2, he⟩
    · nlinarith
    · exact corr_le h2 he
  have hQe : v * w * ew ≤ 1 / 3 := by
    rcases le_total ew 0 with h | h
    · nlinarith [mul_nonneg hv (show 0 ≤ w by linarith)]
    · nlinarith [mul_le_mul_of_nonneg_right hv1 (mul_nonneg (show 0 ≤ w by linarith) h)]
  have he6 : ew ≤ 1 / 6 := by
    rcases he with he | ⟨h2, he⟩
    · linarith
    · by_contra hh; push Not at hh; nlinarith
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = (z - t * z) - (w - v * w) + β := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = H - t * (z - w) := ⟨_, rfl⟩
  have hk : 1 ≤ k₀ := by
    rw [hk₀]
    rcases le_total 0 (z - w) with h | h
    · nlinarith
    · nlinarith
  have hkH : H * (1 - t) ≤ k₀ := by rw [hk₀]; nlinarith
  have hwk : w * (t - v) = k₀ - D₀ := by rw [hk₀, hD₀, hβH]; ring
  rw [← hD₀] at hD ⊢
  have hly : (z - t * z) - (w - v * w) ≤ D₀ := by linarith
  have hezc : 0 ≤ (t * z / 16 + 2 * D₀ + 31 / 16 * (w - v * w)) * ez := by
    have : 0 ≤ t * z := by positivity
    exact mul_nonneg (by linarith) hez
  have expand : 1 / 16 * (M + (2 * (w ^ 2 - (v * w) ^ 2) - v * w * Vw) -
      (2 * (z ^ 2 - (t * z) ^ 2) - t * z * Vz)) + 2 * D₀ * Vz +
      31 / 16 * ((w - v * w) * Vz - (z - t * z) * Vw) =
      1 / 16 * (M - v * w * ew) - 1 / 16 * ((z - t * z) ^ 2 * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) -
        (w - v * w) ^ 2 * (2 + 3 * v + 2 * v ^ 2 + v ^ 3)) +
      1 / 16 * (D₀ * (z - t * z) * (1 + t + t ^ 2 + t ^ 3)) +
      31 / 16 * ((z - t * z) * (D₀ * (1 + t + t ^ 2 + t ^ 3) +
        (w - v * w) * ((1 + t + t ^ 2 + t ^ 3) - (1 + v + v ^ 2 + v ^ 3)) - ew)) +
      (t * z / 16 + 2 * D₀ + 31 / 16 * (w - v * w)) * ez := by
    rw [hVz, hVw]; ring
  rw [expand]
  have hlD : 0 ≤ D₀ * (z - t * z) := mul_nonneg hD hl
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht
  have t3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht
  rcases le_total v t with h | h
  · have a1 := mul_le_mul_of_nonneg_left (E_ge hw hv hv1 h hD hk hwk he) hl
    have a2 := adverse_ge hl hy hv h ht hD hly
    have a3 : 0 ≤ D₀ * (z - t * z) * (1 + t + t ^ 2 + t ^ 3) := mul_nonneg hlD (by positivity)
    have a4 : D₀ * (z - t * z) * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) ≤ D₀ * (z - t * z) * 8 :=
      mul_le_mul_of_nonneg_left (by linarith) hlD
    have a5 : 0 ≤ (z - t * z) * ((w - v * w) * (t - v)) :=
      mul_nonneg hl (mul_nonneg hy (by linarith))
    nlinarith
  · have hc' : D₀ ≤ 3 * H ∨ z + w ≤ 2 * (t * z + v * w) :=
      hc.imp_left fun h => by rw [hD₀, hβH]; linarith
    have a1 := mul_le_mul_of_nonneg_left
      (E_le (by linarith) hz ht0 ht h hk hwk (by linarith) hkH he6 hc') hl
    have a2 := adverse_le hl hy ht0 h hD hly
    have a4 : D₀ * (z - t * z) * (4 / 9 * (2 + 3 * t + 2 * t ^ 2 + t ^ 3)) ≤
        D₀ * (z - t * z) * (1 + t + t ^ 2 + t ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ hlD
      nlinarith [mul_nonneg (show 0 ≤ 1 + t by linarith) (sq_nonneg t),
        mul_nonneg (show 0 ≤ 1 + t by linarith) (sq_nonneg (1 - 2 * t))]
    have a5 : 0 ≤ D₀ * (z - t * z) * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) :=
      mul_nonneg hlD (by positivity)
    nlinarith

end UniformGap.UpperReal
