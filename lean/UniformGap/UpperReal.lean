/-
"A Uniform Volume Gap at Equal Weights", Section 5: the inequalities of the source estimate in real variables.

Notation of the paper: `l = z - P`, `y = w - Q`, `t = P/z`, `v = Q/w`, `β = H - d`, `D₀ = l - y + β`,
`V_z = l(1 + t)(1 + t²) + e_z`, `V_w = y(1 + v)(1 + v²) + e_w`. The quantity `margin` is `𝒟`.
-/
import Mathlib.Tactic

namespace UniformGap.UpperReal

/-- `𝒟 = M + I_w - I_z`. -/
def margin (M z w P Q Vz Vw : ℝ) : ℝ :=
  M + (2 * (w ^ 2 - Q ^ 2) - w * Vw) - (2 * (z ^ 2 - P ^ 2) - z * Vz)

/-! ### The corrections -/

/-- `w e_w ≤ 1/3` for `w ≥ 2`. -/
theorem corr_le {w v e : ℝ} (hw : 2 ≤ w) (h : e * (w ^ 2 - 1) = w * (1 - v ^ 2) * v ^ 2) :
    w * e ≤ 1 / 3 := by
  have h1 : 0 < w ^ 2 - 1 := by nlinarith
  have h2 : w * e * (w ^ 2 - 1) = w ^ 2 * ((1 - v ^ 2) * v ^ 2) := by linear_combination w * h
  have h3 : (1 - v ^ 2) * v ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (v ^ 2 - 1 / 2)]
  by_contra hh
  push Not at hh
  nlinarith [mul_lt_mul_of_pos_right hh h1, mul_le_mul_of_nonneg_left h3 (sq_nonneg w)]

theorem corr_nonneg {w v e : ℝ} (hw : 1 < w) (hv0 : 0 ≤ v) (hv : v ≤ 1)
    (h : e * (w ^ 2 - 1) = w * (1 - v ^ 2) * v ^ 2) : 0 ≤ e := by
  have h1 : 0 < w ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ w * (1 - v ^ 2) * v ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (sq_nonneg v)
  rw [← h] at h2
  exact nonneg_of_mul_nonneg_left h2 h1

theorem corr_nonpos {w v e : ℝ} (hw : 1 < w) (hv : 1 ≤ v)
    (h : e * (w ^ 2 - 1) = w * (1 - v ^ 2) * v ^ 2) : e ≤ 0 := by
  have h1 : 0 < w ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ w * (v ^ 2 - 1) * v ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (sq_nonneg v)
  by_contra hh
  push Not at hh
  nlinarith [mul_pos hh h1]

/-! ### Clipping, `D₀ < 0` -/

/-- The continuous part of `4W_a - M` is nonnegative. This replaces the two integrations of the
paper: after homogenization it is a quadratic form in `(l, D)` with
nonpositive discriminant. -/
theorem clip_cont {l y t v D : ℝ} (hl : 0 ≤ l) (hD : 0 ≤ D) (hy : l + D ≤ y) (hv : 0 ≤ v)
    (hvt : v ≤ t) (ht : t ≤ 1) :
    0 ≤ y ^ 2 * (2 + 3 * v + 2 * v ^ 2 + v ^ 3) - l ^ 2 * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) +
      3 * l * y * ((1 + t + t ^ 2 + t ^ 3) - (1 + v + v ^ 2 + v ^ 3)) -
      4 * D * l * (1 + t + t ^ 2 + t ^ 3) := by
  have ht0 : 0 ≤ t := hv.trans hvt
  have hv1 : v ≤ 1 := hvt.trans ht
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = t - v := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = t + v := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = t ^ 2 + t * v + v ^ 2 := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hδs : δ ≤ s := by linarith
  have hds : δ * s ≤ q := by rw [hδ, hs, hq]; nlinarith [mul_nonneg ht0 hv]
  have hdq : δ * q ≤ 1 := by
    have : δ * q = t ^ 3 - v ^ 3 := by rw [hδ, hq]; ring
    rw [this]
    linarith [pow_le_one₀ (n := 3) ht0 ht, pow_nonneg hv 3]
  have hdisc : δ * (1 + s + q) ^ 2 ≤ 8 * (s + 2 * q) := by
    have h1 : δ * (1 + s + q) ^ 2 ≤ δ * (3 * (1 + s ^ 2 + q ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (1 - s), sq_nonneg (1 - q), sq_nonneg (s - q)]) hδ0
    have h2 : δ * s * s ≤ q * s := mul_le_mul_of_nonneg_right hds hs0
    have h3 : δ * q * q ≤ 1 * q := mul_le_mul_of_nonneg_right hdq hq0
    have h4 : q * s ≤ q * 2 := mul_le_mul_of_nonneg_left (by linarith) hq0
    nlinarith
  have hlin : -(δ * (1 + s + q)) ≤ 3 * v + v ^ 2 - v ^ 3 - t - t ^ 2 - t ^ 3 := by
    have h1 : δ * (1 + s + q) = t - v + (t ^ 2 - v ^ 2) + (t ^ 3 - v ^ 3) := by
      rw [hδ, hs, hq]; ring
    have h2 : v ^ 3 ≤ v := by
      nlinarith [mul_nonneg hv (mul_nonneg hv (sub_nonneg.2 hv1)), mul_nonneg hv (sub_nonneg.2 hv1)]
    linarith
  have hquad : 0 ≤ δ * (s + 2 * q) * l ^ 2 - δ * (1 + s + q) * (l * D) + 2 * D ^ 2 := by
    nlinarith [sq_nonneg (4 * D - δ * (1 + s + q) * l),
      mul_nonneg (mul_nonneg hδ0 (sub_nonneg.2 hdisc)) (sq_nonneg l)]
  have hbase : 0 ≤ (l + D) ^ 2 * (2 + 3 * v + 2 * v ^ 2 + v ^ 3) -
      l ^ 2 * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) +
      3 * l * (l + D) * ((1 + t + t ^ 2 + t ^ 3) - (1 + v + v ^ 2 + v ^ 3)) -
      4 * D * l * (1 + t + t ^ 2 + t ^ 3) := by
    have e : (l + D) ^ 2 * (2 + 3 * v + 2 * v ^ 2 + v ^ 3) -
      l ^ 2 * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) +
      3 * l * (l + D) * ((1 + t + t ^ 2 + t ^ 3) - (1 + v + v ^ 2 + v ^ 3)) -
      4 * D * l * (1 + t + t ^ 2 + t ^ 3) = δ * (s + 2 * q) * l ^ 2 +
        (3 * v + v ^ 2 - v ^ 3 - t - t ^ 2 - t ^ 3) * (l * D) +
        (2 + 3 * v + 2 * v ^ 2 + v ^ 3) * D ^ 2 := by
      rw [hδ, hs, hq]; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right hlin (mul_nonneg hl hD)
    have h2 : 0 ≤ (3 * v + 2 * v ^ 2 + v ^ 3) * D ^ 2 := by positivity
    nlinarith
  have hH : 0 ≤ (1 + t + t ^ 2 + t ^ 3) - (1 + v + v ^ 2 + v ^ 3) := by
    have := pow_le_pow_left₀ hv hvt 2
    have := pow_le_pow_left₀ hv hvt 3
    linarith
  have hstep : 0 ≤ (y - (l + D)) * ((y + (l + D)) * (2 + 3 * v + 2 * v ^ 2 + v ^ 3) +
      3 * l * ((1 + t + t ^ 2 + t ^ 3) - (1 + v + v ^ 2 + v ^ 3))) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by positivity))
      (mul_nonneg (by linarith) hH))
  linarith

/-- The full affine line of slope `1/2`: `4W_a ≥ M - 1`. -/
theorem clip_affine {M z w t v ez ew D β : ℝ} (hz : 0 < z) (hw : 2 ≤ w) (hv : 0 ≤ v)
    (ht : t ≤ 1) (hD : 0 ≤ D) (hβ : 0 ≤ β) (hvt : v ≤ t)
    (hy : w - v * w = (z - t * z) + D + β) (hez : 0 ≤ ez) (hew : 0 ≤ ew) (hew' : w * ew ≤ 1 / 3)
    (hL : 0 ≤ (z - t * z) + (3 * β - D) / 2) :
    M - 1 ≤ 2 * ((z - t * z) + (β - D) / 2 + β) * (z * (1 - t ^ 4) + ez) -
      2 * ((z - t * z) + (β - D) / 2 - β) * (w * (1 - v ^ 4) + ew) +
      margin M z w (t * z) (v * w) (z * (1 - t ^ 4) + ez) (w * (1 - v ^ 4) + ew) := by
  have hl : 0 ≤ z - t * z := by nlinarith
  have h := clip_cont (y := w - v * w) hl hD (by linarith) hv hvt ht
  have hβ' : β = (w - v * w) - (z - t * z) - D := by linarith
  have h1 : 0 ≤ (2 * ((z - t * z) + (3 * β - D) / 2) + z) * ez := mul_nonneg (by linarith) hez
  have h2 : (3 * (z - t * z) + v * w) * ew ≤ 3 * w * ew :=
    mul_le_mul_of_nonneg_right (by nlinarith) hew
  subst hβ'
  unfold margin
  nlinarith

/-- Both outputs clipped: `2W₀ ≥ M`. The hypothesis is `L ≤ 1/2`. -/
theorem clip_zero {M z w t v ez ew D β : ℝ} (hz : 0 < z) (hv : 0 ≤ v)
    (ht0 : 0 ≤ t) (ht : t ≤ 1) (hβ : 1 ≤ β)
    (hy : w - v * w = (z - t * z) + D + β) (hez : 0 ≤ ez) (hew' : w * ew ≤ 1 / 3)
    (hL : (z - t * z) + (β - D) / 2 ≤ 1 / 2) :
    M ≤ margin M z w (t * z) (v * w) (z * (1 - t ^ 4) + ez) (w * (1 - v ^ 4) + ew) := by
  have hl : 0 ≤ z - t * z := by nlinarith
  have hy3 : 3 * (z - t * z) + 1 ≤ w - v * w := by linarith
  have e : margin M z w (t * z) (v * w) (z * (1 - t ^ 4) + ez) (w * (1 - v ^ 4) + ew) =
      M + (w - v * w) ^ 2 * (1 + v) ^ 2 - w * ew - (z - t * z) ^ 2 * (1 + t) ^ 2 + z * ez := by
    unfold margin; ring
  rw [e]
  have h1 : (z - t * z) ^ 2 * (1 + t) ^ 2 ≤ (z - t * z) ^ 2 * 4 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have h2 : (w - v * w) ^ 2 * 1 ≤ (w - v * w) ^ 2 * (1 + v) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have h3 : (3 * (z - t * z) + 1) ^ 2 ≤ (w - v * w) ^ 2 := by nlinarith
  nlinarith [mul_nonneg hz.le hez]

/-- **Section 5.3**: the clipped line of slope `1/2`, `2W ≥ (M - 1)/2`. -/
theorem clip_case {M z w t v ez ew D β : ℝ} (hM : 0 ≤ M) (hz : 0 < z) (hw : 2 ≤ w) (hv : 0 ≤ v)
    (ht0 : 0 ≤ t) (ht : t ≤ 1) (hD : 0 ≤ D) (hβ : 1 ≤ β) (hvt : v ≤ t)
    (hy : w - v * w = (z - t * z) + D + β) (hez : 0 ≤ ez) (hew : 0 ≤ ew) (hew' : w * ew ≤ 1 / 3)
    {L ap am Vz Vw : ℝ} (hL : L = (z - t * z) + (β - D) / 2) (hap : ap = max 0 (L + 1 / 2))
    (ham : am = max 0 (L - 1 / 2)) (hVz : Vz = z * (1 - t ^ 4) + ez)
    (hVw : Vw = w * (1 - v ^ 4) + ew) :
    (M - 1) / 2 ≤ ((ap + am) / 2 + β) * Vz - ((ap + am) / 2 - β) * Vw +
      (1 - (ap - am) / 2) * margin M z w (t * z) (v * w) Vz Vw := by
  have hl : 0 ≤ z - t * z := by nlinarith
  have hv1 : v ≤ 1 := hvt.trans ht
  have hVz0 : 0 ≤ Vz := by
    rw [hVz]
    have : t ^ 4 ≤ 1 := pow_le_one₀ ht0 ht
    exact add_nonneg (mul_nonneg hz.le (by linarith)) hez
  have hVw0 : 0 ≤ Vw := by
    rw [hVw]
    have : v ^ 4 ≤ 1 := pow_le_one₀ hv hv1
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) hew
  have affine (h : -(1 / 2) ≤ L) : M - 1 ≤ 2 * (L + β) * Vz - 2 * (L - β) * Vw +
      margin M z w (t * z) (v * w) Vz Vw := by
    have := clip_affine (M := M) hz hw hv ht hD (by linarith) hvt hy hez hew hew'
      (by linarith)
    rw [hL, hVz, hVw]
    linarith
  rcases le_total (1 / 2) L with h | h
  · rw [max_eq_right (by linarith)] at hap ham
    subst hap ham
    linarith [affine (by linarith)]
  · have zero := clip_zero (M := M) hz hv ht0 ht hβ hy hez hew' (hL ▸ h)
    rw [← hVz, ← hVw] at zero
    rw [max_eq_left (by linarith)] at ham
    rcases le_total L (-(1 / 2)) with g | g
    · rw [max_eq_left (by linarith)] at hap
      subst hap ham
      nlinarith [mul_nonneg (show 0 ≤ β by linarith) hVz0,
        mul_nonneg (show 0 ≤ β by linarith) hVw0]
    · rw [max_eq_right (by linarith)] at hap
      have h1 := affine (by linarith)
      obtain ⟨θ, hθ⟩ : ∃ θ, θ = L + 1 / 2 := ⟨_, rfl⟩
      have hL' : L = θ - 1 / 2 := by linarith
      rw [← hθ] at hap
      rw [hL'] at h1
      have t0 : 0 ≤ θ := by linarith
      have t1 : 0 ≤ 1 - θ := by linarith
      subst hap ham
      generalize margin M z w (t * z) (v * w) Vz Vw = X at *
      have e : ((ap + 0) / 2 + β) * Vz - ((ap + 0) / 2 - β) * Vw + (1 - (ap - 0) / 2) * X =
          (1 - ap) * X + ap * ((2 * (ap - 1 / 2 + β) * Vz - 2 * (ap - 1 / 2 - β) * Vw + X) / 2) +
          (1 - ap) * β * Vz + ap * (1 - ap) * Vz + (1 - ap) * (β - ap) * Vw := by ring
      rw [e]
      have p1 : 0 ≤ (1 - ap) * β * Vz := by positivity
      have p2 : 0 ≤ ap * (1 - ap) * Vz := by positivity
      have p3 : 0 ≤ (1 - ap) * (β - ap) * Vw :=
        mul_nonneg (mul_nonneg t1 (by linarith)) hVw0
      nlinarith [mul_le_mul_of_nonneg_left zero t1, mul_le_mul_of_nonneg_left h1 t0]

end UniformGap.UpperReal
