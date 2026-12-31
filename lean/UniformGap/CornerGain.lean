/-
"A Uniform Volume Gap at Equal Weights", Section 6: the size of `χ`, and the first part of the proof of Lemma 6.2,
the two gains (32) shared by the two lower multipliers.
-/
import UniformGap.CornerSite

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-- The comparisons between `A`, `B`, `P`, `K` used in Section 6. -/
lemma scale_facts (hc : c.Pairing) :
    3 / 2 ≤ c.A ∧ c.B + 1 ≤ 4 / 3 * c.A ^ 2 ∧ c.A ^ 2 ≤ 2 * ((c.B + c.m) * c.m) ∧ c.m + 1 < c.A ∧
      c.K = c.A + c.h + c.Q ∧ 0 < c.K ∧ c.P = c.A - 1 / 2 := by
  obtain ⟨hB, hm, -, -, -, -, ha, -⟩ := pairing_basic hc
  obtain ⟨hK, -, -, h1, h2, -⟩ := scales hc
  have hP := (cut_position hc).1
  have hA : c.A = c.P + 1 / 2 := rfl
  have hh := one_le_h hc
  have hQ := one_le_Q hc
  rw [ha] at h1 h2
  refine ⟨by linarith, ?_, by linarith, by linarith, hK, by linarith, by linarith⟩
  nlinarith

/-- `B^{1/4}` as a number. -/
lemma exists_fourth (hc : c.Pairing) :
    ∃ t : ℝ, 1 ≤ t ∧ t ^ 4 = c.B ∧ √c.B = t ^ 2 ∧ c.B ^ (1 / 4 : ℝ) = t := by
  have hB := (pairing_basic hc).1
  have h4 : (c.B ^ (1 / 4 : ℝ)) ^ 4 = c.B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  refine ⟨c.B ^ (1 / 4 : ℝ), Real.one_le_rpow (by linarith) (by norm_num), h4, ?_, rfl⟩
  conv_lhs => rw [← h4]
  rw [show (c.B ^ (1 / 4 : ℝ)) ^ 4 = ((c.B ^ (1 / 4 : ℝ)) ^ 2) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- `A^{1/3}` as a number. -/
lemma exists_third (hc : c.Pairing) :
    ∃ s : ℝ, 1 ≤ s ∧ s ^ 3 = c.A ∧ c.A ^ (1 / 3 : ℝ) = s := by
  have hA := (scale_facts hc).1
  refine ⟨c.A ^ (1 / 3 : ℝ), Real.one_le_rpow (by linarith) (by norm_num), ?_, rfl⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num

theorem chi_bounds_aux (hc : c.Pairing) : 1 ≤ c.chi ∧ c.chi ≤ 2 * c.B ^ (1 / 4 : ℝ) := by
  obtain ⟨t, ht, ht4, -, ht'⟩ := exists_fourth hc
  obtain ⟨s, hs, hs3, hs'⟩ := exists_third hc
  obtain ⟨hA, -, hA2, hAm, -⟩ := scale_facts hc
  have hm := (pairing_basic hc).2.1
  have hm0 : 0 < c.m := by linarith
  rw [ht']
  unfold Spins.chi
  rw [hs']
  refine ⟨le_min hs ?_, ?_⟩
  · rw [le_div_iff₀ hm0]; linarith
  · rw [← ht4] at hA2
    rcases le_or_gt c.m (t ^ 2) with h | h
    · refine (min_le_left _ _).trans ?_
      have h1 : c.A ^ 2 ≤ (2 * t ^ 3) ^ 2 := by
        have h2 : (t ^ 4 + c.m) * c.m ≤ (t ^ 4 + t ^ 2) * t ^ 2 := by gcongr
        have h3 : t ^ 4 ≤ t ^ 6 := pow_le_pow_right₀ ht (by norm_num)
        nlinarith
      have h2 : c.A ≤ 2 * t ^ 3 := le_of_sq_le_sq h1 (by positivity)
      have h3 : s ^ 3 ≤ (2 * t) ^ 3 := by
        have : 0 ≤ t ^ 3 := by positivity
        rw [hs3, mul_pow]; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
    · refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ hm0]
      refine le_of_sq_le_sq ?_ (by positivity)
      have h1 : t ^ 2 * t ^ 2 * c.m ≤ t ^ 2 * c.m * c.m := by
        have := mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ t ^ 2 * c.m)
        nlinarith
      have h2 : 1 * c.m ^ 2 ≤ t ^ 2 * c.m ^ 2 := by gcongr; nlinarith
      nlinarith

lemma one_le_chi (hc : c.Pairing) : 1 ≤ c.chi := (chi_bounds_aux hc).1

/-- `K ≤ 13 (A + h)` and `K ≤ 1313 h` at the corner. -/
lemma K_le (hc : c.Pairing) (hh : c.A / 100 ≤ c.h) (hQ : c.Q ≤ 12 * (c.A + c.h)) :
    c.K ≤ 13 * (c.A + c.h) ∧ c.K ≤ 1313 * c.h := by
  have hK := (scale_facts hc).2.2.2.2.1
  constructor <;> linarith

/-- The first gain, before the square root. -/
lemma gain_base (hc : c.Pairing) (hh : c.A / 100 ≤ c.h) (hQ : c.Q ≤ 12 * (c.A + c.h))
    {i : ℤ × ℤ} (hi : i ∈ c.low) {W : ℝ} (hW1 : 6 / 10 ^ 7 * c.B ≤ W)
    (hW2 : ex i ≤ c.A / 2 → c.B / 10 ^ 4 ≤ W) : 2 / 10 ^ 8 * (c.B * c.K) ≤ (ex i + c.h) * W := by
  obtain ⟨hK1, hK2⟩ := K_le hc hh hQ
  have hB := (pairing_basic hc).1
  have hm := (pairing_basic hc).2.1
  have hxm := (low_facts hc hi).2.2.2.2.1
  have hh1 := one_le_h hc
  have hK0 := (scale_facts hc).2.2.2.2.2.1
  rcases le_total (ex i) (c.A / 2) with h | h
  · calc 2 / 10 ^ 8 * (c.B * c.K) ≤ c.K / 1313 * (c.B / 10 ^ 4) := by
          have := mul_pos (by linarith : 0 < c.B) hK0; linarith
      _ ≤ (ex i + c.h) * W := mul_le_mul (by linarith) (hW2 h) (by linarith) (by linarith)
  · calc 2 / 10 ^ 8 * (c.B * c.K) ≤ c.K / 26 * (6 / 10 ^ 7 * c.B) := by
          have := mul_pos (by linarith : 0 < c.B) hK0; linarith
      _ ≤ (ex i + c.h) * W := mul_le_mul (by linarith) hW1 (by linarith) (by linarith)

/-- **Equation (32)**, first part. -/
lemma gain_sqrt (hc : c.Pairing) (hh : c.A / 100 ≤ c.h) (hQ : c.Q ≤ 12 * (c.A + c.h))
    {i : ℤ × ℤ} (hi : i ∈ c.low) {W : ℝ} (hW1 : 6 / 10 ^ 7 * c.B ≤ W)
    (hW2 : ex i ≤ c.A / 2 → c.B / 10 ^ 4 ≤ W) {t : ℝ} (h1 : t ≤ ex i) (h2 : t ≤ ew i)
    (h3 : t ≤ c.h) : 1 / 10 ^ 8 * √t * (c.B * c.K) ≤ c.rho i * W := by
  have hB := (pairing_basic hc).1
  have h4 := gain_base hc hh hQ hi hW1 hW2
  have h5 := low_rho_ge hc hi h1 h2 h3
  calc 1 / 10 ^ 8 * √t * (c.B * c.K) = 1 / 2 * √t * (2 / 10 ^ 8 * (c.B * c.K)) := by ring
    _ ≤ 1 / 2 * √t * ((ex i + c.h) * W) := by gcongr
    _ = 1 / 2 * (ex i + c.h) * √t * W := by ring
    _ ≤ c.rho i * W := mul_le_mul_of_nonneg_right h5 (by linarith)

/-- **Equation (32)**, second part, for `w ≥ √B / 128`. -/
lemma gain_chi (hc : c.Pairing) (hh : c.A / 100 ≤ c.h) (hQ : c.Q ≤ 12 * (c.A + c.h))
    {i : ℤ × ℤ} (hi : i ∈ c.low) {W : ℝ} (hW1 : 6 / 10 ^ 7 * c.B ≤ W)
    (hW2 : ex i ≤ c.A / 2 → c.B / 10 ^ 4 ≤ W)
    (hW3 : ex i ≤ c.A / 8 → c.A ^ 4 / (512 * ex i ^ 3) ≤ W) (hw : √c.B / 128 ≤ ew i) :
    2 / 10 ^ 10 * (1 + c.chi) * (c.B * c.K) ≤ c.rho i * W := by
  obtain ⟨hχ1, hχ2⟩ := chi_bounds_aux hc
  obtain ⟨t, ht, ht4, ht2, ht'⟩ := exists_fourth hc
  obtain ⟨s, hs, hs3, hs'⟩ := exists_third hc
  have hχs : c.chi ≤ s := by rw [← hs']; exact min_le_left _ _
  rw [ht'] at hχ2
  rw [ht2] at hw
  obtain ⟨hA, hBA, -, -, -, hK0, -⟩ := scale_facts hc
  obtain ⟨hK1, hK2⟩ := K_le hc hh hQ
  obtain ⟨-, -, -, -, hxm, -, hw1, htri, -⟩ := low_facts hc hi
  have hm := (pairing_basic hc).2.1
  have hB := (pairing_basic hc).1
  have hBK : 0 < c.B * c.K := mul_pos (by linarith) hK0
  have hχA : c.chi ^ 2 ≤ c.A := by
    rw [← hs3]; nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 hs)]
  rcases le_or_gt (c.chi ^ 2 / 200) (ex i) with h | h
  · have e1 : (c.chi / 23) ^ 2 = c.chi ^ 2 / 529 := by ring
    have e2 : c.chi ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (by linarith) hχ2 2
    have e3 : 0 ≤ c.chi ^ 2 := sq_nonneg _
    have h1 := gain_sqrt hc hh hQ hi hW1 hW2 (t := (c.chi / 23) ^ 2) (by linarith) (by linarith)
      (by linarith)
    rw [Real.sqrt_sq (by linarith)] at h1
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_right (by linarith) hBK.le
  · have hx8 : ex i ≤ c.A / 8 := by linarith
    have hx0 : 0 < ex i := by linarith
    have h1 := low_rho_ge hc hi (le_refl (ex i)) (by linarith) (by linarith)
    have hW := hW3 hx8
    obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 < y ∧ y ^ 2 = ex i := ⟨√(ex i), by positivity, Real.sq_sqrt hx0.le⟩
    have hsy : √(ex i) = y := by rw [← hy]; exact Real.sqrt_sq hy0.le
    have hys : y ≤ s := by
      refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith
    rw [hsy] at h1
    have hh1 := one_le_h hc
    have h2 : 1 / 2 * c.h * y ≤ c.rho i := le_trans (by gcongr; linarith) h1
    have h3 : s ^ 12 / (512 * y ^ 6) ≤ W := by
      refine le_trans (le_of_eq ?_) hW
      rw [← hs3, ← hy]; ring_nf
    have h4 : s ^ 7 ≤ s ^ 12 / y ^ 5 := by
      rw [le_div_iff₀ (by positivity)]
      calc s ^ 7 * y ^ 5 ≤ s ^ 7 * s ^ 5 := by gcongr
        _ = s ^ 12 := by ring
    have h5 : c.h / 1024 * s ^ 7 ≤ c.rho i * W := by
      calc c.h / 1024 * s ^ 7 ≤ c.h / 1024 * (s ^ 12 / y ^ 5) := by gcongr
        _ = 1 / 2 * c.h * y * (s ^ 12 / (512 * y ^ 6)) := by field_simp; norm_num
        _ ≤ c.rho i * W := mul_le_mul h2 h3 (by positivity) (le_trans (by positivity) h2)
    refine le_trans ?_ h5
    have h6 : c.B ≤ 2 * s ^ 6 := by
      have : c.A ^ 2 = s ^ 6 := by rw [← hs3]; ring
      rw [← this]; nlinarith
    calc 2 / 10 ^ 10 * (1 + c.chi) * (c.B * c.K)
        ≤ 2 / 10 ^ 10 * (2 * s) * (2 * s ^ 6 * (1313 * c.h)) := by gcongr; linarith
      _ = 10504 / 10 ^ 10 * (c.h * s ^ 7) := by ring
      _ ≤ _ := by
          have : 0 ≤ c.h * s ^ 7 := by positivity
          linarith

end UniformGap
