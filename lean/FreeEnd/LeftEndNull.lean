/-
The left end, part 20: for `m = 0` the class `Sl` contains only zero: the estimate at the corner, then the contraction.
-/
import FreeEnd.LeftEndZero

namespace FreeEnd.LeftEnd

open Set HalfStrip HalfStrip.Corner MeasureTheory Filter Topology
open scoped ENNReal

/-- The bound with the exponent `3/8` at the corner. -/
theorem null_star {n : ℝ} {P : ℝ × ℝ → ℝ} (hP : Sl 0 n P) : ∃ C, 0 ≤ C ∧ ∀ p ∈ box 1 1, |P p| ≤ C * (p.1 * p.2) ^ (3 / 8 : ℝ) := by
  obtain ⟨γ, hγ, hb⟩ := hP.bd
  have h1π : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨C₁, h1, H1⟩ := hb 1 1 h1π
  obtain ⟨C₂, h2, H2⟩ := Corner.potential_bound 0 n 0 0
  set h : ℝ × ℝ → ℝ := fun p => cc 0 n p * P p with hh
  have hi : IntegrableOn h (box 1 1) := (gd_of 0 n hP.cont hγ hb 2).int 1 (by norm_num) 1 h1π
  have hF : ∀ p ∈ box 1 1, P p = dprim h p := fun p hp => hP.eq p.1 p.2 (box_om h1π hp)
  have hcw : ContinuousOn cw Om := (quad_cont 0).2.2.1.mono fun p hp => ⟨hp.1, hp.2.1⟩
  set g : ℝ × ℝ → ℝ := fun p => (cc 0 n p + cw p) * P p with hg
  have hgb : ∀ p ∈ box 1 1, |g p| ≤ C₂ * C₁ := fun p hp => by
    have h12 : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.2.1
    have h12' : p.1 * p.2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have k1 : |cc 0 n p + cw p| ≤ C₂ := by
      have := H2 p hp
      rw [← abs_neg] at this
      convert this using 2; rw [cc_eq]; ring
    have k2 : |P p| ≤ C₁ := (H1 p hp).trans (mul_le_of_le_one_right h1 (Real.rpow_le_one h12.le h12' hγ.le))
    rw [hg]; simp only
    rw [abs_mul]; exact mul_le_mul k1 k2 (abs_nonneg _) h2
  have : IsFiniteMeasure (volume.restrict (box 1 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_box_lt_top 1 1⟩
  have hgL : MemLp g 2 (volume.restrict (box 1 1)) :=
    MemLp.of_bound (((((cc_cont' 0 n).add hcw).mul hP.cont).mono (box_om h1π)).aestronglyMeasurable (measurableSet_box _ _)) (C₂ * C₁)
      ((ae_restrict_mem (measurableSet_box _ _)).mono hgb)
  obtain ⟨γ₁, -, -, K, hK, H⟩ := star 0 one_pos le_rfl hγ hi hF hgL (.of_forall fun p => by simp only [hh, hg]; push_cast; ring) (C := C₁) (fun p hp => by
    have h12 : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.2.1
    rw [abs_mul, abs_of_nonneg (cw_nonneg hp.1.1.le hp.2.1.le), Real.rpow_sub_one h12.ne']
    calc _ ≤ (p.1 * p.2)⁻¹ * (C₁ * (p.1 * p.2) ^ γ) := mul_le_mul (cw_le hp.1.1 hp.2.1) (H1 p hp) (abs_nonneg _) (by positivity)
      _ = _ := by ring)
  have H8 := H 8 le_rfl
  refine ⟨4 / 3 * √(K * 8 ^ 2), by positivity, fun p hp => ?_⟩
  rw [hF p hp]
  refine dprim_bound (by positivity) hi (le_trans ?_ H8) hp
  refine le_trans (le_of_eq ?_) (lintegral_mono_set (box_subset_quad 1 1))
  refine setLIntegral_congr_fun (measurableSet_box _ _) fun q hq => ?_
  rw [den_zero (box_subset_quad _ _ hq), indicator_of_mem hq]
  norm_num

/-- **For `m = 0` only the solution zero.** -/
theorem null_zero {n : ℝ} {P : ℝ × ℝ → ℝ} (hP : Sl 0 n P) : ∀ p ∈ Om, P p = 0 := by
  rintro ⟨s₀, t₀⟩ hO
  obtain ⟨γ, hγ, hb⟩ := hP.bd
  obtain ⟨C₀, h0, H0⟩ := null_star hP
  set S := s₀ with hS
  set T := t₀ with hTd
  have hS0 : 0 < S := hO.1
  have hT0 : 0 < T := hO.2.1
  have hT : T < Real.pi := hO.2.2
  obtain ⟨C₁, h1, H1⟩ := hb S T hT
  have hi := (gd_of 0 n hP.cont hγ hb (S + 1)).int S (by linarith) T hT
  have heq : ∀ p ∈ box S T, P p = dprim (fun p => cc 0 n p * P p) p := fun p hp => hP.eq p.1 p.2 (box_om hT hp)
  -- The bound by a power of `r`.
  have hr : ∀ p ∈ box S T, |P p| ≤ (C₀ + C₁ * (S * T) ^ γ) * (p.1 ^ 2 + p.2 ^ 2) ^ (3 / 8 : ℝ) := fun p hp => by
    have hs : 0 < p.1 := hp.1.1
    have ht : 0 < p.2 := hp.2.1
    have q0 : 0 ≤ C₁ * (S * T) ^ γ := by positivity
    by_cases h : p ∈ box 1 1
    · refine (H0 p h).trans (mul_le_mul (by linarith) (Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (p.1 - p.2), mul_pos hs ht]) (by norm_num)) (by positivity) (by positivity))
    · have h2 : 1 ≤ p.1 ^ 2 + p.2 ^ 2 := by
        by_contra hc
        push Not at hc
        exact h ⟨⟨hs, by nlinarith⟩, ht, by nlinarith⟩
      have h3 : |P p| ≤ C₁ * (S * T) ^ γ := (H1 p hp).trans (by
        have := mul_le_mul hp.1.2 hp.2.2 ht.le hS0.le
        gcongr)
      have h4 := Real.one_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 3 / 8)
      nlinarith [abs_nonneg (P p)]
  obtain ⟨K, hK, HK⟩ := side_bound (m := 0) (n := n) hT (by positivity) (by norm_num) (by norm_num) hi heq hr
  -- The potential.
  obtain ⟨C₂, h2, H2⟩ := Corner.potential_bound 0 n 0 0
  obtain ⟨C₃, h3, H3⟩ := cc_cw 0 n S T hT
  have hc : ∀ p ∈ box S T, |cc 0 n p| ≤ cw p + (C₂ + C₃) := fun p hp => by
    have hs : 0 < p.1 := hp.1.1
    have ht : 0 < p.2 := hp.2.1
    have c0 := cw_nonneg (p := p) hs.le ht.le
    by_cases h : p ∈ box 1 1
    · have k1 : |cc 0 n p + cw p| ≤ C₂ := by
        have := H2 p h
        rw [← abs_neg] at this
        convert this using 2; rw [cc_eq]; ring
      have := abs_le.1 k1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have h2 : 1 ≤ p.1 ^ 2 + p.2 ^ 2 := by
        by_contra hc
        push Not at hc
        exact h ⟨⟨hs, by nlinarith⟩, ht, by nlinarith⟩
      have k1 : cw p ≤ 1 := by
        rw [cw, div_le_one (by positivity)]
        nlinarith [sq_nonneg (p.1 - p.2), mul_pos hs ht]
      have := H3 p hp
      nlinarith
  set l := C₂ + C₃ + 2 with hl
  have hl0 : 0 ≤ l := by positivity
  -- The weight.
  have hw : ∀ p ∈ box S T, |P p| ≤ 2 * K * ws l p := fun p hp => by
    have hs : 0 < p.1 := hp.1.1
    have ht : 0 < p.2 := hp.2.1
    have e1 : 1 ≤ Real.exp (l * (p.1 + p.2)) := Real.one_le_exp (by positivity)
    set b := p.1 ^ 2 * p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) with hbd
    have b0 : 0 ≤ b := by positivity
    have key : ∀ x : ℝ, 0 < x → x ^ 2 ≤ 2 * b → x ^ (2 * (3 / 8) : ℝ) ≤ 2 * b ^ (3 / 8 : ℝ) := fun x hx h => by
      rw [Real.rpow_mul hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine (Real.rpow_le_rpow (by positivity) h (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) b0]
      have : (2 : ℝ) ^ (3 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at this
      push_cast
      gcongr
    have k : |P p| ≤ K * (2 * b ^ (3 / 8 : ℝ)) := by
      rcases le_total p.1 p.2 with h | h
      · refine (HK p hp).1.trans (mul_le_mul_of_nonneg_left (key _ hs ?_) hK)
        rw [hbd, mul_div_assoc', le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg p.1) (sub_nonneg.2 (pow_le_pow_left₀ hs.le h 2))]
      · refine (HK p hp).2.trans (mul_le_mul_of_nonneg_left (key _ ht ?_) hK)
        rw [hbd, mul_div_assoc', le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg p.2) (sub_nonneg.2 (pow_le_pow_left₀ ht.le h 2))]
    have b1 : 0 ≤ b ^ (3 / 8 : ℝ) := by positivity
    refine k.trans ?_
    rw [ws, ← hbd]
    nlinarith [mul_nonneg (mul_nonneg hK b1) (sub_nonneg.2 e1)]
  -- The contraction.
  have step : ∀ k : ℕ, ∀ p ∈ box S T, |P p| ≤ 2 * K * (16 / 33) ^ k * ws l p := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      rintro ⟨s, t⟩ hp
      have hs : 0 < s := hp.1.1
      have ht : 0 < t := hp.2.1
      have hsub := box_subset hp
      rw [heq _ hp, ws_eq hl0 hs ht, dprim, dprim, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (Integrable.const_mul ((wk_int hl0 S T).mono_set hsub) _) ((ae_restrict_mem (measurableSet_box _ _)).mono fun q hq => ?_)
      have hq' := hsub hq
      have hs' : 0 < q.1 := hq.1.1
      have ht' : 0 < q.2 := hq.2.1
      have w0 := (ws_le hl0 hq').1
      have a0 : 0 ≤ wa q := by unfold wa; positivity
      have a1 : 0 ≤ wa q.swap := by unfold wa; simp only [Prod.fst_swap, Prod.snd_swap]; positivity
      have a2 : wa q * wa q.swap = 9 / 16 * cw q := by unfold wa cw; simp only [Prod.fst_swap, Prod.snd_swap]; field_simp; ring
      have k1 : 33 / 16 * (cw q + (C₂ + C₃)) ≤ 3 / 2 * cw q + (wa q + l) * (wa q.swap + l) := by
        have : 33 / 16 * (C₂ + C₃) ≤ l * l := by rw [hl]; nlinarith
        nlinarith [mul_nonneg hl0 a0, mul_nonneg hl0 a1]
      rw [Real.norm_eq_abs, abs_mul]
      have hM : 0 ≤ 2 * K * (16 / 33) ^ k := by positivity
      calc _ ≤ (16 / 33 * (3 / 2 * cw q + (wa q + l) * (wa q.swap + l))) * (2 * K * (16 / 33) ^ k * ws l q) :=
            mul_le_mul ((hc q hq').trans (by linarith)) (ih q hq') (abs_nonneg _) (by have := cw_nonneg (p := q) hs'.le ht'.le; positivity)
        _ = _ := by rw [wk]; ring
  have hp : ((s₀, t₀) : ℝ × ℝ) ∈ box S T := ⟨⟨hS0, le_rfl⟩, hT0, le_rfl⟩
  have lim : Tendsto (fun k : ℕ => 2 * K * (16 / 33 : ℝ) ^ k * ws l (s₀, t₀)) atTop (𝓝 (2 * K * 0 * ws l (s₀, t₀))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).mul_const _
  have := ge_of_tendsto' lim fun k => step k _ hp
  rw [mul_zero, zero_mul] at this
  exact abs_nonpos_iff.1 this

end FreeEnd.LeftEnd
