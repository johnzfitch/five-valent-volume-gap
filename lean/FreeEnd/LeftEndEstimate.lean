/-
The left end, part 9: the potential is `O(e^{-s})`, Gronwall's inequality for the slices of `F_t` for `s ≥ 2`, and the estimate at the left end.
-/
import FreeEnd.LeftEndAbsorb

namespace FreeEnd.LeftEnd

open MeasureTheory Set HalfStrip HalfStrip.Corner
open scoped ENNReal ContDiff

/-- The potential for `c = 0` decays. -/
theorem pot_decay (m n : ℝ) : ∃ C, 0 ≤ C ∧ ∀ s, 1 ≤ s → ∀ t ∈ Icc 0 Real.pi, |potential m n 0 0 (s, t)| ≤ C * Real.exp (-s) := by
  refine ⟨9 * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|), by positivity, fun s hs t ht => ?_⟩
  set X := Real.cosh s with hX
  set Y := Real.cos t with hY
  have h1 : Real.sinh s ≤ X := by rw [hX]; linarith [Real.cosh_sub_sinh s, Real.exp_pos (-s)]
  have h2 : 3 / 2 ≤ X := by
    have a1 := cosh_sub_one s
    have a2 : s / 2 ≤ Real.sinh (s / 2) := Real.self_le_sinh_iff.2 (by linarith)
    nlinarith
  have h3 : Real.exp s ≤ 2 * X := by rw [hX, Real.cosh_eq]; linarith [Real.exp_pos (-s)]
  have hY1 : -1 ≤ Y := Real.neg_one_le_cos t
  have hY2 : Y ≤ 1 := Real.cos_le_one t
  have s0 : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.2 (by linarith)
  have t0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have t1 := Real.sin_le_one t
  have hX0 : 0 < X := by linarith
  have key : ∀ a Z : ℝ, X / 3 ≤ Z → |a / Z ^ 2| ≤ |a| * (9 / X ^ 2) := fun a Z hZ => by
    have hZ0 : 0 < Z := by linarith
    rw [abs_div, abs_of_pos (by positivity : 0 < Z ^ 2), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have k1 := key (1 - 4 * m ^ 2) (X - Y) (by linarith)
  have k2 := key (4 * n ^ 2 - 1) (X + Y) (by linarith)
  have e : potential m n 0 0 (s, t) = Real.sinh s * Real.sin t / 2 * ((1 - 4 * m ^ 2) / (X - Y) ^ 2 + (4 * n ^ 2 - 1) / (X + Y) ^ 2) := by
    simp only [potential, ← hX, ← hY]; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have k3 : Real.sinh s * Real.sin t / 2 ≤ X / 2 := by nlinarith
  calc _ ≤ X / 2 * (|1 - 4 * m ^ 2| * (9 / X ^ 2) + |4 * n ^ 2 - 1| * (9 / X ^ 2)) :=
        mul_le_mul k3 ((abs_add_le _ _).trans (add_le_add k1 k2)) (abs_nonneg _) (by positivity)
    _ = 9 * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|) * (1 / (2 * X)) := by field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos s) h3

/-- The estimate for `s ≥ 2`. -/
theorem far (m n : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (closed : Prop) (F : ℝ × ℝ → ℝ), IsCore closed F → ∀ s, 2 ≤ s →
    nsq (ft F) s ≤ C * (nsq (ft F) 2 + (1 + s) * ∫ x in (2 : ℝ)..s, nsq (stripL m n 0 0 F) x) := by
  obtain ⟨D, hD0, hD⟩ := pot_decay m n
  have hpi := Real.pi_gt_three
  set D' := D * (Real.pi ^ 2 + 1) / 2 with hD'
  have hD'0 : 0 ≤ D' := by positivity
  refine ⟨Real.exp (1 + D'), by positivity, fun closed F hF T hT => ?_⟩
  have hG := stripL_cont hF m n 0 0
  set G := stripL m n 0 0 F with hGd
  obtain ⟨i1, -⟩ := nsq_int hG (by norm_num : (0 : ℝ) ≤ 2) hT
  set η := 1 / (1 + T) with hη
  have hT1 : 0 < 1 + T := by linarith
  have hη0 : 0 < η := by positivity
  have hFc := hF.1.continuous
  have hmc := (mx_smooth hF.1).continuous
  have hfc := (ft_smooth hF.1).continuous
  have key : ∀ x ∈ Ioo 2 T, ∫ t in (0 : ℝ)..Real.pi, 2 * ft F (x, t) * mx F (x, t) ≤ (η + D' * Real.exp (-x)) * nsq (ft F) x + (1 + T) * nsq G x := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have c1 : Continuous fun t => ft F (x, t) ^ 2 := by fun_prop
    have c2 : Continuous fun t => 2 * ft F (x, t) * mx F (x, t) := by fun_prop
    have ig : IntervalIntegrable (fun t => G (x, t) ^ 2) volume 0 Real.pi := slice_ii (k := fun p => G p ^ 2) (hG.pow 2) hx0
    set E := D * Real.exp (-x) with hE
    have hE0 : 0 ≤ E := by positivity
    have hu := nsq_nonneg (ft F) x
    set u := nsq (ft F) x with hud
    have b1 : ∀ t ∈ Icc 0 Real.pi, 2 * ft F (x, t) * mx F (x, t) ≤ (η + E / 2) * ft F (x, t) ^ 2 + (1 + T) * G (x, t) ^ 2 + E / 2 * (Real.pi * u) := fun t ht => by
      have h1 := hD x (by linarith [hx.1]) t ht
      have h2 := sq_le_ft hF.1 hF.2.2.2.2.1 hx0 ht
      have h3 := stripL_eq m n 0 0 F (x, t)
      rw [← hGd] at h3
      have h4 : 2 * mx F (x, t) = G (x, t) - potential m n 0 0 (x, t) * F (x, t) := by rw [h3]; ring
      have h5 : -(potential m n 0 0 (x, t) * (ft F (x, t) * F (x, t))) ≤ E * (|ft F (x, t)| * |F (x, t)|) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_mul]; gcongr
      have h6 : |ft F (x, t)| * |F (x, t)| ≤ (ft F (x, t) ^ 2 + Real.pi * u) / 2 := by
        nlinarith [sq_nonneg (|ft F (x, t)| - |F (x, t)|), sq_abs (ft F (x, t)), sq_abs (F (x, t))]
      have h7 : ft F (x, t) * G (x, t) ≤ η * ft F (x, t) ^ 2 + (1 + T) * G (x, t) ^ 2 := by
        have h8 : η * (1 + T) = 1 := by rw [hη]; field_simp
        have h9 : 0 ≤ η * (ft F (x, t) - (1 + T) / 2 * G (x, t)) ^ 2 := by positivity
        have h10 : η * (ft F (x, t) - (1 + T) / 2 * G (x, t)) ^ 2 = η * ft F (x, t) ^ 2 - η * (1 + T) * (ft F (x, t) * G (x, t)) + η * (1 + T) * ((1 + T) / 4 * G (x, t) ^ 2) := by ring
        rw [h10, h8] at h9
        have : 0 ≤ (1 + T) * G (x, t) ^ 2 := by positivity
        linarith
      have h11 := mul_le_mul_of_nonneg_left h6 hE0
      have e1 : 2 * ft F (x, t) * mx F (x, t) = ft F (x, t) * G (x, t) + -(potential m n 0 0 (x, t) * (ft F (x, t) * F (x, t))) := by
        rw [show 2 * ft F (x, t) * mx F (x, t) = ft F (x, t) * (2 * mx F (x, t)) by ring, h4]; ring
      rw [e1]; linarith
    have j1 := (c1.intervalIntegrable (μ := volume) 0 Real.pi).const_mul (η + E / 2)
    have j2 := ig.const_mul (1 + T)
    have b2 := intervalIntegral.integral_mono_on (by linarith) (c2.intervalIntegrable _ _) ((j1.add j2).add intervalIntegrable_const) b1
    refine b2.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_add (j1.add j2) intervalIntegrable_const, intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    change (η + E / 2) * u + (1 + T) * nsq G x + Real.pi * (E / 2 * (Real.pi * u)) = _
    rw [hE, hD']; ring
  have h1 := gron (a := 2) (b := T) (z := nsq (ft F)) (g := fun x => (1 + T) * nsq G x) (K := fun x => η * x + D' * (-Real.exp (-x)))
    (k := fun x => η + D' * Real.exp (-x)) hT (hasDerivAt_nsq_ft hF.1) (fun x => by
      have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := by simpa using (hasDerivAt_neg x).exp
      exact (((hasDerivAt_id x).const_mul η).add (h2.neg.const_mul D')).congr_deriv (by simp))
    (fun x hx => by
      have h2 := mul_le_mul_of_nonneg_left hx.1 hη0.le
      have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hx.1)) hD'0
      linarith)
    (fun x => mul_nonneg hT1.le (nsq_nonneg G x)) (Integrable.const_mul i1 (1 + T)) key
  rw [intervalIntegral.integral_const_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (add_nonneg (nsq_nonneg _ _) (mul_nonneg hT1.le
    (intervalIntegral.integral_nonneg hT fun x _ => nsq_nonneg G x))))
  have h2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have h3 := Real.exp_pos (-T)
  have h4 : η * T ≤ 1 := by rw [hη, div_mul_eq_mul_div, div_le_one hT1]; linarith
  have h5 : D' * Real.exp (-2) ≤ D' := mul_le_of_le_one_right hD'0 h2
  have h6 : 0 ≤ D' * Real.exp (-T) := by positivity
  linarith

/-- **The estimate at the left end.** -/
theorem left_estimate (m dn : ℕ) : ∃ C : ℝ, ∀ F, IsCore (Even dn) F → ∀ s, 0 ≤ s →
    ∫ t in (0 : ℝ)..Real.pi, deriv (fun x => F (s, x)) t ^ 2 ≤
      C * ((1 + s) * (∫ p in Ioo 0 (max s 2) ×ˢ Ioo 0 Real.pi, stripL m (dn / 2) 0 0 F p ^ 2) +
        ∫ p in Ioo 1 2 ×ˢ Ioo 0 Real.pi, F p ^ 2) := by
  obtain ⟨C₁, h10, hC₁⟩ := near_final m dn
  obtain ⟨C₂, h20, hC₂⟩ := far m (dn / 2)
  refine ⟨C₁ + C₂ * (C₁ + 1), fun F hF s hs => ?_⟩
  change nsq (ft F) s ≤ _
  have hG := stripL_cont hF m (dn / 2) 0 0
  set G := stripL m (dn / 2) 0 0 F with hGd
  have hpi := Real.pi_pos
  have ae1 : ∀ a b : ℝ, (Ioo a b ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) =ᵐ[volume] Ioc a b ×ˢ Ioc 0 Real.pi := fun a b =>
    Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc
  have ae2 : (Icc 0 2 ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) =ᵐ[volume] Ioc 0 2 ×ˢ Ioc 0 Real.pi := Measure.set_prod_ae_eq Ioc_ae_eq_Icc.symm Ioc_ae_eq_Icc.symm
  rw [setIntegral_congr_set (ae1 _ _), setIntegral_congr_set (ae1 _ _), ← (nsq_int hF.1.continuous.continuousOn zero_le_one one_le_two).2,
    ← (nsq_int hG le_rfl (by positivity : 0 ≤ max s 2)).2]
  set B := ∫ x in (1 : ℝ)..2, nsq F x with hB
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg (by norm_num) fun x _ => nsq_nonneg F x
  have h1 := hC₁ F hF
  rw [setIntegral_congr_set ae2, ← (nsq_int hG le_rfl zero_le_two).2, ← hB] at h1
  set I := ∫ x in (0 : ℝ)..2, nsq G x with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) fun x _ => nsq_nonneg G x
  rcases le_or_gt s 2 with h | h
  · rw [max_eq_right h, ← hI]
    have h2 := h1 s ⟨hs, h⟩
    have h3 : I + B ≤ (1 + s) * I + B := by nlinarith
    refine (h2.trans (mul_le_mul_of_nonneg_left h3 h10)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ C₂ * (C₁ + 1) := by positivity
    linarith
  · rw [max_eq_left h.le]
    have h2 := h1 2 ⟨zero_le_two, le_rfl⟩
    have h3 := hC₂ (Even dn) F hF s h.le
    have ii : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable (nsq G) volume a b := fun a b ha hab =>
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (nsq_int hG ha hab).1
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 2 le_rfl zero_le_two) (ii 2 s zero_le_two h.le), ← hI]
    set J := ∫ x in (2 : ℝ)..s, nsq G x with hJ
    have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg h.le fun x _ => nsq_nonneg G x
    set Q := (1 + s) * (I + J) + B with hQ
    have q1 : I + B ≤ Q := by rw [hQ]; nlinarith
    have q2 : (1 + s) * J ≤ Q := by rw [hQ]; nlinarith
    have q0 : 0 ≤ Q := by positivity
    have q3 : nsq (ft F) 2 + (1 + s) * J ≤ (C₁ + 1) * Q := by nlinarith [mul_le_mul_of_nonneg_left q1 h10]
    have q4 := h3.trans (mul_le_mul_of_nonneg_left q3 h20)
    have : 0 ≤ C₁ * Q := by positivity
    linarith

end FreeEnd.LeftEnd
