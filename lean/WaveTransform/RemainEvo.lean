/-
Theorem 8.1, right end, part 4: the evolution from `s = ∞`. A Gronwall estimate for the tower `T (l+1) = q l - (σu/2) T l`, `∂_v T l = q l`, when the mean of the lowest function is zero.
-/
import WaveTransform.RemainVolt

namespace WaveTransform.REvo

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right RTow

variable {σ : ℝ}

theorem int_uu {r S : ℝ} : ∫ s in r..S, uu s = uu r - uu S := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s ∈ uIcc r S) => (uu_deriv s).neg) ((by have := continuous_uu; fun_prop : Continuous fun s => -(-uu s)).intervalIntegrable r S)
  simp only [neg_neg, Pi.neg_apply] at this; rw [this]; ring

/-- Gronwall from above, for a function of two variables. -/
theorem gron {q : ℝ → ℝ → ℝ} (hq : Continuous fun p : ℝ × ℝ => q p.1 p.2) {K R s S : ℝ} (hK : 0 < K) (hR : 0 ≤ R) (hs : s ≤ S)
    (h : ∀ r ∈ Icc s S, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ A ≥ 0, (∀ r' ∈ Icc s S, ∀ w ∈ Icc (-1 : ℝ) 1, |q r' w| ≤ A * Real.exp (2 * K * uu r')) → |q r v| ≤ R + ∫ r' in r..S, K * uu r' * (A * Real.exp (2 * K * uu r'))) :
    ∀ r ∈ Icc s S, ∀ v ∈ Icc (-1 : ℝ) 1, |q r v| ≤ 2 * Real.exp (2 * K * uu s) * R := by
  have hcu := continuous_uu
  obtain ⟨⟨r₀, v₀⟩, ⟨hr0, hv0⟩, hmax⟩ := ((isCompact_Icc (a := s) (b := S)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_isMaxOn ⟨(s, 0), ⟨le_rfl, hs⟩, by norm_num, by norm_num⟩
    (hq.abs.mul (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-(2 * K * uu p.1)))).continuousOn
  set A := |q r₀ v₀| * Real.exp (-(2 * K * uu r₀)) with hA
  have hA0 : 0 ≤ A := by positivity
  have ee : ∀ r, Real.exp (-(2 * K * uu r)) * Real.exp (2 * K * uu r) = 1 := fun r => by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : ∀ r' ∈ Icc s S, ∀ w ∈ Icc (-1 : ℝ) 1, |q r' w| ≤ A * Real.exp (2 * K * uu r') := fun r' hr' w hw => by
    have := isMaxOn_iff.1 hmax (r', w) ⟨hr', hw⟩
    calc |q r' w| = |q r' w| * Real.exp (-(2 * K * uu r')) * Real.exp (2 * K * uu r') := by rw [mul_assoc, ee, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have h2 := h r₀ hr0 v₀ hv0 A hA0 h1
  have h3 : ∫ r' in r₀..S, K * uu r' * (A * Real.exp (2 * K * uu r')) = A / 2 * Real.exp (2 * K * uu r₀) - A / 2 * Real.exp (2 * K * uu S) := by
    have hd : ∀ r, HasDerivAt (fun r => -(A / 2 * Real.exp (2 * K * uu r))) (K * uu r * (A * Real.exp (2 * K * uu r))) r := fun r =>
      ((((uu_deriv r).const_mul (2 * K)).exp.const_mul (A / 2)).neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) ((by fun_prop : Continuous fun r' => K * uu r' * (A * Real.exp (2 * K * uu r'))).intervalIntegrable _ _)]
    ring
  have h4 : |q r₀ v₀| = A * Real.exp (2 * K * uu r₀) := by rw [hA, mul_assoc, ee, mul_one]
  rw [h3, h4] at h2
  have h5 : 0 ≤ A / 2 * Real.exp (2 * K * uu S) := by positivity
  have h6 : 1 ≤ Real.exp (2 * K * uu r₀) := Real.one_le_exp (by have := uu_pos r₀; positivity)
  have h7 : A ≤ 2 * R := by nlinarith
  intro r hr v hv
  refine (h1 r hr v hv).trans ?_
  have h8 : Real.exp (2 * K * uu r) ≤ Real.exp (2 * K * uu s) := Real.exp_le_exp.2 (by
    have : uu r ≤ uu s := by have := hr.1; simp only [uu]; gcongr
    gcongr)
  calc _ ≤ 2 * R * Real.exp (2 * K * uu s) := by gcongr
    _ = _ := by ring

/-- The whole tower. -/
theorem evo (k n : ℕ) {B : ℝ} (hB : 0 ≤ B) : ∃ C, 0 ≤ C ∧ ∀ (T q : ℕ → ℝ → ℝ → ℝ) (σ s S R : ℝ), |σ| = 1 → 0 ≤ R → s ≤ S → uu s ≤ B →
    (∀ l, Continuous fun p : ℝ × ℝ => T l p.1 p.2) → (∀ l, Continuous fun p : ℝ × ℝ => q l p.1 p.2) →
    (∀ l, k ≤ l → ∀ r v, T (l + 1) r v = q l r v - σ * uu r / 2 * T l r v) →
    (∀ r ∈ Icc s S, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ D, (∀ w ∈ Icc (-1 : ℝ) 1, |q k r w| ≤ D) → |T k r v| ≤ 2 * D) →
    (∀ l, k ≤ l → l ≤ k + n → ∀ r ∈ Icc s S, ∀ v ∈ Icc (-1 : ℝ) 1, |q l r v| ≤ R + ∫ r' in r..S, (B + 2 * l + 1) * uu r' * |T l r' v|) →
    ∀ r ∈ Icc s S, ∀ v ∈ Icc (-1 : ℝ) 1, |T (k + n) r v| ≤ C * R ∧ |q (k + n) r v| ≤ C * R := by
  have hcu := continuous_uu
  induction n with
  | zero =>
    set K := 2 * (B + 2 * k + 1) with hK
    have hK0 : 0 < K := by positivity
    refine ⟨2 * (2 * Real.exp (2 * K * B)), by positivity, fun T q σ s S R hσ hR hs hu hT hq hr hm hi r hrs v hv => ?_⟩
    have g := gron (hq k) hK0 hR hs fun r hr v hv A hA hA' => by
      refine (hi k le_rfl le_rfl r hr v hv).trans (add_le_add le_rfl ?_)
      have := hT k
      refine intervalIntegral.integral_mono_on hr.2 (Continuous.intervalIntegrable (by have := (hT k).comp (by fun_prop : Continuous fun r : ℝ => (r, v)); simp only [Function.comp_def] at this; fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun r' hr' => ?_
      have hr'' : r' ∈ Icc s S := ⟨hr.1.trans hr'.1, hr'.2⟩
      have := hm r' hr'' v hv _ (hA' r' hr'')
      have hu0 := uu_pos r'
      calc (B + 2 * k + 1) * uu r' * |T k r' v| ≤ (B + 2 * k + 1) * uu r' * (2 * (A * Real.exp (2 * K * uu r'))) := by gcongr
        _ = _ := by rw [hK]; ring
    have g' : ∀ w ∈ Icc (-1 : ℝ) 1, |q k r w| ≤ 2 * Real.exp (2 * K * B) * R := fun w hw => (g r hrs w hw).trans (by gcongr)
    refine ⟨(hm r hrs v hv _ g').trans (le_of_eq (by ring)), (g' v hv).trans ?_⟩
    have : 0 ≤ 2 * Real.exp (2 * K * B) * R := by positivity
    linarith
  | succ n ih =>
    obtain ⟨C, hC, hc⟩ := ih
    set K := B + 2 * ((k + (n + 1) : ℕ) : ℝ) + 1 with hK
    refine ⟨(1 + B) * C + (1 + K * ((1 + B) * C) * B), by positivity, fun T q σ s S R hσ hR hs hu hT hq hr hm hi => ?_⟩
    have h0 := hc T q σ s S R hσ hR hs hu hT hq hr hm fun l h1 h2 => hi l h1 (by omega)
    have h1 : ∀ r ∈ Icc s S, ∀ v ∈ Icc (-1 : ℝ) 1, |T (k + (n + 1)) r v| ≤ (1 + B) * C * R := fun r hrs v hv => by
      obtain ⟨a1, a2⟩ := h0 r hrs v hv
      rw [show k + (n + 1) = k + n + 1 by ring, hr (k + n) (by omega)]
      have hur : uu r ≤ B := le_trans (by have := hrs.1; simp only [uu]; gcongr) hu
      have hb : |σ * uu r / 2| ≤ B := by rw [abs_div, abs_mul, hσ, one_mul, abs_of_pos (uu_pos r), abs_two]; linarith [uu_pos r]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      calc _ ≤ C * R + B * (C * R) := by gcongr
        _ = _ := by ring
    intro r hrs v hv
    have h2 : |q (k + (n + 1)) r v| ≤ (1 + K * ((1 + B) * C) * B) * R := by
      refine (hi (k + (n + 1)) (by omega) le_rfl r hrs v hv).trans ?_
      have h3 : ∫ r' in r..S, K * uu r' * |T (k + (n + 1)) r' v| ≤ ∫ r' in r..S, K * ((1 + B) * C * R) * uu r' := by
        have h4 := (hT (k + (n + 1))).comp (by fun_prop : Continuous fun r : ℝ => (r, v))
        simp only [Function.comp_def] at h4
        refine intervalIntegral.integral_mono_on hrs.2 (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun r' hr' => ?_
        have hu0 := uu_pos r'
        calc _ ≤ K * uu r' * ((1 + B) * C * R) := by gcongr; exact h1 r' ⟨hrs.1.trans hr'.1, hr'.2⟩ v hv
          _ = _ := by ring
      rw [intervalIntegral.integral_const_mul, int_uu] at h3
      have h5 : uu r - uu S ≤ B := by have : uu r ≤ uu s := by { have := hrs.1; simp only [uu]; gcongr }
                                      linarith [uu_pos S]
      have h6 : K * ((1 + B) * C * R) * (uu r - uu S) ≤ K * ((1 + B) * C * R) * B := mul_le_mul_of_nonneg_left h5 (by positivity)
      linarith
    have p1 : 0 ≤ (1 + B) * C * R := by positivity
    have p2 : 0 ≤ (1 + K * ((1 + B) * C) * B) * R := by positivity
    rw [add_mul]
    exact ⟨(h1 r hrs v hv).trans (by linarith), h2.trans (by linarith)⟩

/-- A function of `v` with mean zero over `v = -cos t` is bounded by its derivative. -/
theorem osc {f f' : ℝ → ℝ} (hf : ∀ v, HasDerivAt f (f' v) v) (h0 : ∫ t in Ioo 0 Real.pi, f (-Real.cos t) = 0) {v D : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) (hD : ∀ w ∈ Icc (-1 : ℝ) 1, |f' w| ≤ D) : |f v| ≤ 2 * D := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD v hv)
  have hc : Continuous f := continuous_iff_continuousAt.2 fun v => (hf v).continuousAt
  have h1 : ∀ w ∈ Icc (-1 : ℝ) 1, |f v - f w| ≤ 2 * D := fun w hw => by
    have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (hf x).hasDerivWithinAt) hD hw hv
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    refine this.trans ?_
    have : |v - w| ≤ 2 := abs_le.2 ⟨by linarith [hv.1, hw.2], by linarith [hv.2, hw.1]⟩
    nlinarith
  have hi : IntegrableOn (fun t => f (-Real.cos t)) (Ioo 0 Real.pi) := ((by fun_prop : Continuous fun t => f (-Real.cos t)).integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioo_subset_Icc_self
  have h2 : ∫ t in Ioo 0 Real.pi, (f v - f (-Real.cos t)) = Real.pi * f v := by
    rw [integral_sub (integrable_const _) hi, h0, sub_zero]; simp [Real.pi_pos.le]
  have h3 : ‖∫ t in Ioo 0 Real.pi, (f v - f (-Real.cos t))‖ ≤ 2 * D * (volume : Measure ℝ).real (Ioo 0 Real.pi) :=
    norm_setIntegral_le_of_norm_le_const (by simp) fun t _ => h1 _ (abs_le.1 (by rw [abs_neg]; exact Real.abs_cos_le_one t))
  rw [h2, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] at h3
  have h4 : (volume : Measure ℝ).real (Ioo 0 Real.pi) = Real.pi := by simp [Measure.real, Real.pi_pos.le]
  rw [h4, mul_comm] at h3
  exact le_of_mul_le_mul_right h3 Real.pi_pos

end WaveTransform.REvo
