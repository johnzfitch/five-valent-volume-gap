/-
The right end, part 3: the image of the explicit source differs from `h(s) / √π` by at most a constant times `ε^{1/2}` in `L²`, `ε = 2 e^S`.
-/
import PrescribedMean.RightSource

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- The angular majorant. -/
noncomputable def ww (ε t : ℝ) : ℝ := ε ^ 2 / (Real.sin t ^ 2 + ε ^ 2) + ε + ε ^ 2 / (Real.cos t ^ 2 + ε ^ 2)

theorem inv_sqrt_pi_le : 1 / √Real.pi ≤ 1 := by
  rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])

theorem abs_incl {x r : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h2 : 0 ≤ r) : |x + r - x * r| ≤ x + r :=
  abs_le.2 ⟨by nlinarith [mul_nonneg h0 h2, mul_nonneg h2 (sub_nonneg.2 h1)], by nlinarith [mul_nonneg h0 h2]⟩

theorem alg_D {g x x' M P Q A X Y Y' W β r L : ℝ} (hg2 : g ≤ 2) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hr : 0 ≤ r) (h1 : |x| ≤ M) (h2 : |x'| ≤ M)
    (hP : |P| ≤ Q) (hA : |A| ≤ 1) (hX : |X| ≤ β) (hY : |Y| ≤ r) (hY' : |Y'| ≤ (1 + L) * β) (hW : |W| ≤ 12 * (1 + L) * r) :
    g * |x' * (P * X - A * Y) + x * (P * (X - Y') + A * W)| ≤ 2 * M * ((3 + L) * (Q * β) + 13 * (1 + L) * r) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans h1
  have g1 : |P * X - A * Y| ≤ Q * β + 1 * r := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]; gcongr
  have g2 : |P * (X - Y') + A * W| ≤ Q * (β + (1 + L) * β) + 1 * (12 * (1 + L) * r) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul A]; gcongr
    exact (abs_sub _ _).trans (add_le_add hX hY')
  calc _ ≤ 2 * (M * (Q * β + 1 * r) + M * (Q * (β + (1 + L) * β) + 1 * (12 * (1 + L) * r))) := by
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul x]; gcongr
    _ = 2 * M * ((3 + L) * (Q * β) + (13 + 12 * L) * r) := by ring
    _ ≤ _ := by gcongr; linarith

set_option maxHeartbeats 1000000 in
theorem src_err (lam : ℤ) : ∃ C > 0, ∀ {ε S M s t : ℝ} {h h' : ℝ → ℝ}, 2 * Real.exp S = ε → s ∈ Icc S (S + 1) → (∀ s, HasDerivAt h (h' s) s) →
    |h s| ≤ M → |h' s| ≤ M → |endOp (rightV lam) (src lam ε h) (s, t) - h s / √Real.pi| ≤ C * M * ww ε t := by
  set L : ℝ := |(lam : ℝ)|
  have hL : 0 ≤ L := abs_nonneg _
  refine ⟨72 * (3 + L) * (1 + L) + 52 * (1 + L) * (18 * (1 + L ^ 2)) + 1 + 18 * (1 + L ^ 2), by positivity, ?_⟩
  intro ε S M s t h h' hεS hs hh h1 h2
  have hε : 0 < ε := by rw [← hεS]; positivity
  have hM : 0 ≤ M := (abs_nonneg _).trans h1
  have hes : 2 * Real.exp s ≤ 3 * ε := by
    have : Real.exp s ≤ Real.exp S * Real.exp 1 := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 hs.2
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos S]
  set u : ℝ := Real.exp (-s) / 2 with hudef
  have hu : 0 < u := by positivity
  have hu1 : 1 / u = 2 * Real.exp s := by rw [div_eq_iff hu.ne']; exact (exp_mul s).symm
  set b := bb lam s t with hbdef
  have hbu : b - lam = u * Real.cos t := by rw [hbdef, bb]; ring
  have hbL : |b - u * Real.cos t| ≤ L := by rw [← hbu]; simp [L]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := factor_bounds (S0 := Real.sin t) (c := Real.cos t) hε (Real.sin_sq_add_cos_sq t) hu hL hbL
  set q := 1 / (Real.sin t ^ 2 + ε ^ 2) with hq
  set r := 1 / (b ^ 2 + 1) with hr
  set β := (1 + |b|) / (b ^ 2 + 1) with hβ
  have q0 : 0 < q := by positivity
  have r0 : 0 < r := by positivity
  have β0 : 0 < β := by positivity
  have hes0 := Real.exp_pos s
  have hqs : q * Real.sin t ^ 2 ≤ 1 := by rw [hq, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; nlinarith [sq_nonneg ε]
  have k1 : 2 * Real.exp s * q * β ≤ 18 * (1 + L) * (ε ^ 2 * q + ε) := by
    rw [hu1] at f6
    calc 2 * Real.exp s * q * β ≤ 2 * Real.exp s * q * (2 * (1 + L) * (2 * Real.exp s + Real.sin t ^ 2)) := by gcongr
      _ = 2 * (1 + L) * ((2 * Real.exp s) ^ 2 * q + 2 * Real.exp s * (q * Real.sin t ^ 2)) := by ring
      _ ≤ 2 * (1 + L) * ((3 * ε) ^ 2 * q + 3 * ε * 1) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos hε (by positivity : 0 < 1 + L), mul_nonneg hL hε.le]
  have k2 : r ≤ 18 * (1 + L ^ 2) * (ε ^ 2 / (Real.cos t ^ 2 + ε ^ 2)) := by
    have hue : 1 ≤ 3 * ε * u := by
      calc 1 = 2 * Real.exp s * u := (exp_mul s).symm
        _ ≤ _ := by gcongr
    have h3 : Real.cos t ^ 2 ≤ 9 * ε ^ 2 * (u * Real.cos t) ^ 2 := by
      calc Real.cos t ^ 2 = 1 ^ 2 * Real.cos t ^ 2 := by ring
        _ ≤ (3 * ε * u) ^ 2 * Real.cos t ^ 2 := by gcongr
        _ = _ := by ring
    have h4 : (u * Real.cos t) ^ 2 ≤ 2 * b ^ 2 + 2 * L ^ 2 := by
      rw [← hbu, show L ^ 2 = (lam : ℝ) ^ 2 from sq_abs _]; nlinarith [sq_nonneg (b + lam)]
    rw [hr, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h5 : 9 * (2 * b ^ 2 + 2 * L ^ 2) + 1 ≤ 18 * ((1 + L ^ 2) * (b ^ 2 + 1)) := by nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg b)]
    calc Real.cos t ^ 2 + ε ^ 2 ≤ 9 * ε ^ 2 * (2 * b ^ 2 + 2 * L ^ 2) + ε ^ 2 := by gcongr; exact h3.trans (by gcongr)
      _ = ε ^ 2 * (9 * (2 * b ^ 2 + 2 * L ^ 2) + 1) := by ring
      _ ≤ ε ^ 2 * (18 * ((1 + L ^ 2) * (b ^ 2 + 1))) := by gcongr
      _ = _ := by ring
  have hAs : aa ε t * Real.sin t = 1 - ε ^ 2 * q := by rw [aa, hq]; field_simp; ring
  have hx1 : ε ^ 2 * q ≤ 1 := by rw [hq, mul_one_div, div_le_one (by positivity)]; nlinarith [sq_nonneg (Real.sin t)]
  have hx0 : 0 ≤ ε ^ 2 * q := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; nlinarith [sq_nonneg b]
  have hAb : |aa ε t * Real.sin t| ≤ 1 := by rw [hAs]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hbr : b ^ 2 / (b ^ 2 + 1) = 1 - r := by rw [hr]; field_simp; ring
  have hP : |2 * Real.exp s * (Real.cos t * (ε ^ 2 - Real.sin t ^ 2) / (Real.sin t ^ 2 + ε ^ 2) ^ 2)| ≤ 2 * Real.exp s * q := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp s)]; gcongr
  have hV : |rightV lam (s, t) * src lam ε h (s, t) - h s / √Real.pi| ≤ M * (ε ^ 2 * q + r) := by
    rw [V_src, hAs, ← hbdef, hbr, show h s / √Real.pi * ((1 - ε ^ 2 * q) * (1 - r)) - h s / √Real.pi = -(h s * (1 / √Real.pi) * (ε ^ 2 * q + r - ε ^ 2 * q * r)) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / √Real.pi)]
    have h3 : |ε ^ 2 * q + r - ε ^ 2 * q * r| ≤ ε ^ 2 * q + r := abs_incl hx0 hx1 r0.le
    calc _ ≤ M * 1 * (ε ^ 2 * q + r) := by gcongr; exact inv_sqrt_pi_le
      _ = _ := by ring
  have hD : |deriv (fun s => deriv (fun t => src lam ε h (s, t)) t) s| ≤ 2 * M * ((3 + L) * (2 * Real.exp s * q * β) + 13 * (1 + L) * r) := by
    rw [src_st lam hε hh, ← hbdef, hbu, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / √Real.pi)]
    have g3 : 2 / √Real.pi ≤ 2 := by have := inv_sqrt_pi_le; rw [show 2 / √Real.pi = 2 * (1 / √Real.pi) by ring]; linarith
    exact alg_D g3 hL (by positivity) r0.le h1 h2 hP hAb f3 f2 f4 f5
  have e0 : endOp (rightV lam) (src lam ε h) (s, t) - h s / √Real.pi =
      2 * deriv (fun s => deriv (fun t => src lam ε h (s, t)) t) s + (rightV lam (s, t) * src lam ε h (s, t) - h s / √Real.pi) := by rw [endOp]; ring
  rw [e0]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  set w2 := ε ^ 2 / (Real.cos t ^ 2 + ε ^ 2) with hw2
  have w20 : 0 ≤ w2 := by positivity
  have hww : ww ε t = ε ^ 2 * q + ε + w2 := by rw [ww, hq, mul_one_div]
  calc _ ≤ 2 * (2 * M * ((3 + L) * (18 * (1 + L) * (ε ^ 2 * q + ε)) + 13 * (1 + L) * (18 * (1 + L ^ 2) * w2))) + M * (ε ^ 2 * q + 18 * (1 + L ^ 2) * w2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hD.trans ?_) zero_le_two) (hV.trans ?_) <;> gcongr
    _ = M * ((72 * (3 + L) * (1 + L)) * (ε ^ 2 * q + ε) + 52 * (1 + L) * (18 * (1 + L ^ 2)) * w2 + ε ^ 2 * q + 18 * (1 + L ^ 2) * w2) := by ring
    _ ≤ M * ((72 * (3 + L) * (1 + L)) * (ε ^ 2 * q + ε + w2) + 52 * (1 + L) * (18 * (1 + L ^ 2)) * (ε ^ 2 * q + ε + w2) + (ε ^ 2 * q + ε + w2) +
          18 * (1 + L ^ 2) * (ε ^ 2 * q + ε + w2)) := by
          have c1 : 0 ≤ 72 * (3 + L) * (1 + L) := by positivity
          have c2 : 0 ≤ 52 * (1 + L) * (18 * (1 + L ^ 2)) := by positivity
          have c3 : 0 ≤ 18 * (1 + L ^ 2) := by positivity
          have d1 := mul_le_mul_of_nonneg_left (show ε ^ 2 * q + ε ≤ ε ^ 2 * q + ε + w2 by linarith) c1
          have d2 := mul_le_mul_of_nonneg_left (show w2 ≤ ε ^ 2 * q + ε + w2 by linarith) c2
          have d3 := mul_le_mul_of_nonneg_left (show w2 ≤ ε ^ 2 * q + ε + w2 by linarith) c3
          exact mul_le_mul_of_nonneg_left (by linarith) hM
    _ = _ := by rw [hww]; ring

theorem integral_bell {ε : ℝ} (hε : 0 < ε) (a : ℝ) : Integrable (fun t => ε ^ 2 / ((2 / Real.pi * (t - a)) ^ 2 + ε ^ 2)) ∧
    ∫ t, ε ^ 2 / ((2 / Real.pi * (t - a)) ^ 2 + ε ^ 2) = Real.pi ^ 2 / 2 * ε := by
  have hp := Real.pi_pos
  have e : (fun t => ε ^ 2 / ((2 / Real.pi * (t - a)) ^ 2 + ε ^ 2)) = fun t => (fun y => (1 + (2 / (Real.pi * ε) * y) ^ 2)⁻¹) (t - a) := by
    funext t; field_simp; ring
  have h1 : Integrable fun y : ℝ => (1 + (2 / (Real.pi * ε) * y) ^ 2)⁻¹ := integrable_inv_one_add_sq.comp_mul_left' (by positivity)
  rw [e]
  refine ⟨h1.comp_sub_right a, ?_⟩
  rw [integral_sub_right_eq_self (fun y : ℝ => (1 + (2 / (Real.pi * ε) * y) ^ 2)⁻¹) a, Measure.integral_comp_mul_left (fun y : ℝ => (1 + y ^ 2)⁻¹), integral_univ_inv_one_add_sq,
    smul_eq_mul, abs_of_pos (by positivity)]
  field_simp

theorem integral_ww {ε : ℝ} (hε : 0 < ε) : ∫ t in Ioo 0 Real.pi, ww ε t ≤ 20 * ε := by
  have hp := Real.pi_pos
  let g : ℝ → ℝ → ℝ := fun a t => ε ^ 2 / ((2 / Real.pi * (t - a)) ^ 2 + ε ^ 2)
  have hg : ∀ a, Integrable (g a) := fun a => (integral_bell hε a).1
  have hgi : ∀ a, ∫ t in Ioo 0 Real.pi, g a t ≤ Real.pi ^ 2 / 2 * ε := fun a =>
    (setIntegral_le_integral (hg a) (Eventually.of_forall fun t => by simp only [g]; positivity)).trans_eq (integral_bell hε a).2
  have hc : Integrable (fun _ : ℝ => ε) (volume.restrict (Ioo 0 Real.pi)) := integrable_const _
  have hb : ∀ t ∈ Ioo 0 Real.pi, ww ε t ≤ ((g 0 t + g Real.pi t) + ε) + g (Real.pi / 2) t := by
    intro t ht
    have k1 : ε ^ 2 / (Real.sin t ^ 2 + ε ^ 2) ≤ g 0 t + g Real.pi t := by
      rcases le_total t (Real.pi / 2) with h | h
      · have h3 := Real.mul_le_sin ht.1.le h
        have : ε ^ 2 / (Real.sin t ^ 2 + ε ^ 2) ≤ g 0 t := by
          have h0 : 0 ≤ 2 / Real.pi * (t - 0) := by have := ht.1; rw [sub_zero]; positivity
          simp only [g]; gcongr; rwa [sub_zero]
        have h4 : 0 ≤ g Real.pi t := by simp only [g]; positivity
        linarith
      · have h3 := Real.mul_le_sin (x := Real.pi - t) (by linarith [ht.2]) (by linarith)
        rw [Real.sin_pi_sub] at h3
        have : ε ^ 2 / (Real.sin t ^ 2 + ε ^ 2) ≤ g Real.pi t := by
          have h0 : 0 ≤ 2 / Real.pi * (Real.pi - t) := by have := ht.2; have : 0 ≤ Real.pi - t := by linarith
                                                          positivity
          simp only [g]; rw [show (2 / Real.pi * (t - Real.pi)) ^ 2 = (2 / Real.pi * (Real.pi - t)) ^ 2 by ring]; gcongr
        have h4 : 0 ≤ g 0 t := by simp only [g]; positivity
        linarith
    have k2 : ε ^ 2 / (Real.cos t ^ 2 + ε ^ 2) ≤ g (Real.pi / 2) t := by
      have h3 : 2 / Real.pi * |t - Real.pi / 2| ≤ |Real.cos t| := by
        have h5 : |t - Real.pi / 2| ≤ Real.pi / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h4 := Real.mul_le_sin (abs_nonneg (t - Real.pi / 2)) h5
        refine h4.trans (le_of_eq ?_)
        rw [← Real.cos_pi_div_two_sub]
        rcases abs_cases (t - Real.pi / 2) with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h, show Real.pi / 2 - (t - Real.pi / 2) = Real.pi - t by ring, Real.cos_pi_sub, abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [ht.2]))]
        · rw [h, show Real.pi / 2 - -(t - Real.pi / 2) = t by ring, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith⟩)]
      simp only [g]
      rw [← sq_abs (Real.cos t), ← sq_abs (2 / Real.pi * (t - Real.pi / 2)), abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
      gcongr
    rw [ww]; linarith
  have hi1 : Integrable (fun t => ((g 0 t + g Real.pi t) + ε) + g (Real.pi / 2) t) (volume.restrict (Ioo 0 Real.pi)) :=
    (((hg 0).add (hg _)).restrict.add hc).add (hg _).restrict
  calc ∫ t in Ioo 0 Real.pi, ww ε t ≤ ∫ t in Ioo 0 Real.pi, (((g 0 t + g Real.pi t) + ε) + g (Real.pi / 2) t) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => by simp only [ww, Pi.zero_apply]; positivity) hi1 ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hb))
    _ = (∫ t in Ioo 0 Real.pi, g 0 t) + (∫ t in Ioo 0 Real.pi, g Real.pi t) + ε * Real.pi + ∫ t in Ioo 0 Real.pi, g (Real.pi / 2) t := by
        have a1 : Integrable (fun t => g 0 t + g Real.pi t) (volume.restrict (Ioo 0 Real.pi)) := ((hg 0).add (hg _)).restrict
        have a2 : Integrable (fun t => g 0 t + g Real.pi t + ε) (volume.restrict (Ioo 0 Real.pi)) := a1.add hc
        rw [integral_add a2 (hg _).restrict, integral_add a1 hc, integral_add (hg 0).restrict (hg _).restrict]
        simp [hp.le]; ring
    _ ≤ Real.pi ^ 2 / 2 * ε + Real.pi ^ 2 / 2 * ε + ε * Real.pi + Real.pi ^ 2 / 2 * ε := by gcongr <;> exact hgi _
    _ ≤ _ := by
        have := Real.pi_lt_d2
        have h2 : Real.pi ^ 2 * (3 / 2) + Real.pi ≤ 20 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h2 hε.le]

end PrescribedMean.Right
