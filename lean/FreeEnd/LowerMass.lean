/-
The lower bound of `form_limit`, part 6: all but `O(1 + b)` of the squared mass lies between the two ends, and `F` changes little in `s`
between them.
-/
import FreeEnd.LowerEnergy

namespace FreeEnd.Lower.Mass

open MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Lower.Calc FreeEnd.Lower.Pot FreeEnd.Lower.Energy

variable {m dn : ℕ} {lam : ℤ} {X c : ℝ} {F : ℝ × ℝ → ℝ}

theorem _root_.FreeEnd.Lower.Energy.Good.mass_le (h : Good m dn lam X c F) {C : ℝ} (hC : ∀ s ∈ Icc 0 (len c + 4), z F s ≤ C) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ len c + 4) : ∫ p in Ioc a b ×ˢ Ioo 0 Real.pi, F p ^ 2 ≤ 10 * C * (b - a) := by
  rw [← h.int_q ha hab]
  calc _ ≤ ∫ s in a..b, 10 * C := intervalIntegral.integral_mono_on hab ((continuous_q h.two).intervalIntegrable _ _) intervalIntegrable_const
          fun s hs => (q_le h.two s).trans (mul_le_mul_of_nonneg_left (hC s ⟨ha.trans hs.1, hs.2.trans hb⟩) (by norm_num))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- The mass outside `b < s < T`. -/
theorem mass_out (hpar : (lam - dn) % 2 = 0) (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ c₀ > 0, ∀ c F, Good m dn lam X c F → c < c₀ → ∀ b T, 0 ≤ b → b ≤ T →
    T ≤ len c → ∫ p in strip, F p ^ 2 ≤ (∫ p in Ioc b T ×ˢ Ioo 0 Real.pi, F p ^ 2) + C * (1 + b + (len c - T)) := by
  obtain ⟨C, hC0, hC⟩ := energy m dn lam X
  obtain ⟨c₀, hc₀, D, hD⟩ := right_mass (m := m) hpar
  refine ⟨50 * C + |D| * (X ^ 2 + 44 * C), by positivity, c₀, hc₀, fun c F h hc b T hb hbT hT => ?_⟩
  have hL := h.len_pos
  have hz := hC c F h
  have hpi := Real.pi_pos
  have m1 := h.mass_le hz le_rfl hb (by linarith)
  have m2 := h.mass_le hz (hb.trans hbT) (show T ≤ len c + 4 by linarith) le_rfl
  have hcL : c ^ 2 * Real.exp (len c) = 1 := by rw [sq_mul_exp h.pos, sub_self, Real.exp_zero]
  have hcL4 : c ^ 2 * Real.exp (len c + 4) = Real.exp 4 := by rw [Real.exp_add, ← mul_assoc, hcL, one_mul]
  have e4 : 16 ≤ Real.exp 4 := by
    have := Real.exp_one_gt_d9
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hc2 : 0 < c ^ 2 := by have := h.pos; positivity
  -- the band
  have hF := h.core.1.continuous
  have hFt := continuous_Ft h.two
  have m3 : ∫ p in strip ∩ {p | c ^ 2 * Real.cosh p.1 ∈ Icc 5 6}, (F p ^ 2 + deriv (fun x => F (p.1, x)) p.2 ^ 2) ≤ 44 * C := by
    have e1 : ∀ p : ℝ × ℝ, deriv (fun x => F (p.1, x)) p.2 = Ft F p := fun p => (hasDerivAt_snd h.two p.1 p.2).deriv
    simp_rw [e1]
    have hi : IntegrableOn (fun p => F p ^ 2 + Ft F p ^ 2) (Ioc (len c) (len c + 4) ×ˢ Ioo 0 Real.pi) :=
      ((by fun_prop : Continuous fun p => F p ^ 2 + Ft F p ^ 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    have hsub : strip ∩ {p | c ^ 2 * Real.cosh p.1 ∈ Icc 5 6} ⊆ Ioc (len c) (len c + 4) ×ˢ Ioo 0 Real.pi := by
      rintro p ⟨⟨h1, h2⟩, h3, h4⟩
      have h1' : 0 < p.1 := h1
      refine ⟨⟨?_, ?_⟩, h2⟩
      · by_contra h5
        have h6 : Real.cosh p.1 ≤ Real.exp p.1 := by
          rw [Real.cosh_eq]; linarith [Real.exp_le_exp.2 (by linarith : -p.1 ≤ p.1)]
        have h7 := Real.exp_le_exp.2 (not_lt.1 h5)
        have := mul_le_mul_of_nonneg_left (h6.trans h7) hc2.le
        linarith
      · by_contra h5
        have h6 : Real.exp p.1 / 2 ≤ Real.cosh p.1 := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-p.1)]
        have h7 := Real.exp_le_exp.2 (not_le.1 h5).le
        have := mul_le_mul_of_nonneg_left (h7.trans (by linarith : Real.exp p.1 ≤ 2 * Real.cosh p.1)) hc2.le
        linarith
    refine (setIntegral_mono_set hi (.of_forall fun p => by positivity) hsub.eventuallyLE).trans ?_
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [setIntegral_prod _ hi]
    have h5 : ∀ s ∈ Ioc (len c) (len c + 4), ∫ t in Ioo 0 Real.pi, (F (s, t) ^ 2 + Ft F (s, t) ^ 2) ≤ 11 * C := fun s hs => by
      have hs0 : 0 ≤ s := by linarith [hs.1]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le,
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have e2 : ∫ t in (0 : ℝ)..Real.pi, F (s, t) ^ 2 = q F s := intervalIntegral.integral_congr fun t _ => by simp only [h.P_eq hs0]
      have h6 := q_le h.two s
      have h7 := hz s ⟨hs0, hs.2⟩
      rw [e2]
      change q F s + z F s ≤ _
      linarith
    have h6 : IntegrableOn (fun s => ∫ t in Ioo 0 Real.pi, (F (s, t) ^ 2 + Ft F (s, t) ^ 2)) (Ioc (len c) (len c + 4)) := by
      rw [IntegrableOn, ← Measure.prod_restrict] at hi
      exact hi.integral_prod_left
    refine (setIntegral_mono_on h6 (integrableOn_const (by simp)) measurableSet_Ioc h5).trans ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
    linarith
  have m4 := hD c ⟨h.pos, hc⟩ F h.core
  have m5 : ∫ p in Ioi (len c + 4) ×ˢ Ioo 0 Real.pi, F p ^ 2 ≤ |D| * (X ^ 2 + 44 * C) := by
    have h1 : Ioi (len c + 4) ×ˢ Ioo 0 Real.pi ⊆ strip ∩ {p | 6 ≤ c ^ 2 * Real.cosh p.1} := by
      rintro p ⟨h1, h2⟩
      have h1' : len c + 4 < p.1 := h1
      refine ⟨⟨by change 0 < p.1; linarith, h2⟩, ?_⟩
      have h6 : Real.exp p.1 / 2 ≤ Real.cosh p.1 := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-p.1)]
      have h7 := Real.exp_le_exp.2 h1'.le
      have := mul_le_mul_of_nonneg_left (h7.trans (by linarith : Real.exp p.1 ≤ 2 * Real.cosh p.1)) hc2.le
      simp only [mem_ofPred_eq]; linarith
    refine (setIntegral_mono_set (h.int_F.mono_set inter_subset_left) (.of_forall fun _ => sq_nonneg _) h1.eventuallyLE).trans (m4.trans ?_)
    have h2 : 0 ≤ (∫ p in strip, stripL m (dn / 2) lam c F p ^ 2) +
        ∫ p in strip ∩ {p | c ^ 2 * Real.cosh p.1 ∈ Icc 5 6}, (F p ^ 2 + deriv (fun x => F (p.1, x)) p.2 ^ 2) :=
      add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => by positivity)
    refine (mul_le_mul_of_nonneg_right (le_abs_self D) h2).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ m3) (abs_nonneg _))
    exact h.img.trans (div_le_self (sq_nonneg _) hL.le)
  -- the four parts
  have hu : strip = (Ioc 0 b ×ˢ Ioo 0 Real.pi ∪ Ioc b T ×ˢ Ioo 0 Real.pi) ∪
      (Ioc T (len c + 4) ×ˢ Ioo 0 Real.pi ∪ Ioi (len c + 4) ×ˢ Ioo 0 Real.pi) := by
    rw [← union_prod, ← union_prod, ← union_prod, Ioc_union_Ioc_eq_Ioc hb hbT, Ioc_union_Ioi_eq_Ioi (by linarith),
      Ioc_union_Ioi_eq_Ioi (hb.trans hbT)]
    rfl
  have hi : ∀ S : Set ℝ, S ⊆ Ioi 0 → IntegrableOn (fun p => F p ^ 2) (S ×ˢ Ioo 0 Real.pi) := fun S hS => h.int_F.mono_set (prod_mono hS subset_rfl)
  have i1 := hi (Ioc 0 b) fun x hx => hx.1
  have i2 := hi (Ioc b T) fun x hx => hb.trans_lt hx.1
  have i3 := hi (Ioc T (len c + 4)) fun x hx => (hb.trans hbT).trans_lt hx.1
  have i4 := hi (Ioi (len c + 4)) fun x hx => lt_trans (by linarith) (mem_Ioi.1 hx)
  have tot : ∫ p in strip, F p ^ 2 ≤ ((∫ p in Ioc 0 b ×ˢ Ioo 0 Real.pi, F p ^ 2) + ∫ p in Ioc b T ×ˢ Ioo 0 Real.pi, F p ^ 2) +
      ((∫ p in Ioc T (len c + 4) ×ˢ Ioo 0 Real.pi, F p ^ 2) + ∫ p in Ioi (len c + 4) ×ˢ Ioo 0 Real.pi, F p ^ 2) := by
    have nn : ∀ S : Set (ℝ × ℝ), 0 ≤ᵐ[volume.restrict S] fun p => F p ^ 2 := fun S => .of_forall fun _ => sq_nonneg _
    have un : ∀ A B : Set (ℝ × ℝ), IntegrableOn (fun p => F p ^ 2) A → IntegrableOn (fun p => F p ^ 2) B → 
        ∫ p in A ∪ B, F p ^ 2 ≤ (∫ p in A, F p ^ 2) + ∫ p in B, F p ^ 2 := fun A B hA hB => by
      rw [← integral_add_measure hA hB]
      exact integral_mono_measure (Measure.restrict_union_le _ _) (.of_forall fun _ => sq_nonneg _) (Integrable.add_measure hA hB)
    rw [hu]
    exact (un _ _ (i1.union i2) (i3.union i4)).trans (add_le_add (un _ _ i1 i2) (un _ _ i3 i4))
  have hbL : 0 ≤ len c - T := by linarith
  have k1 := mul_nonneg hC0 hb
  have k2 := mul_nonneg hC0 hbL
  have k3 : 0 ≤ |D| * (X ^ 2 + 44 * C) := by positivity
  have k4 := mul_nonneg k3 hb
  have k5 := mul_nonneg k3 hbL
  linarith

/-- **Small change in `s`** between the ends. -/
theorem increment (m dn : ℕ) (lam : ℤ) (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, Good m dn lam X c F → ∀ s s', 1 ≤ s → s ≤ s' → s' ≤ len c + 4 →
    ∀ t ∈ Icc 0 Real.pi, |F (s', t) - F (s, t)| ≤ C * (√((s' - s) / len c) + (Real.exp (-s) + c ^ 2 * Real.exp s')) := by
  obtain ⟨C, hC0, hC⟩ := energy m dn lam X
  set M := √(Real.pi * C) with hM
  set B := cP m (dn / 2) lam with hB
  have hpi := Real.pi_pos
  have hB0 : 0 ≤ B := cP_nonneg _ _ _
  refine ⟨√Real.pi * |X| + Real.pi * B * M, by positivity, fun c F h s s' hs hss hs' t ht => ?_⟩
  have hL := h.len_pos
  have hz := hC c F h
  have hcm := mixed_continuous h.two
  have hsub : Ioc s s' ×ˢ Ioo 0 t ⊆ strip := prod_mono (fun x hx => (by linarith [hx.1] : (0 : ℝ) < x)) (Ioo_subset_Ioo_right ht.2)
  have hBm : MeasurableSet (Ioc s s' ×ˢ Ioo 0 t) := measurableSet_Ioc.prod measurableSet_Ioo
  have hvol : volume (Ioc s s' ×ˢ Ioo 0 t) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]; exact ENNReal.mul_lt_top (by simp) (by simp)
  have hvr : volume.real (Ioc s s' ×ˢ Ioo 0 t) = (s' - s) * t := by
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le hss, Real.volume_real_Ioo_of_le ht.1, sub_zero]
  have : IsFiniteMeasure (volume.restrict (Ioc s s' ×ˢ Ioo 0 t)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have im : IntegrableOn (mixed F) (Ioc s s' ×ˢ Ioo 0 t) :=
    (hcm.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have g2 : MemLp (stripL m (dn / 2) lam c F) 2 (volume.restrict (Ioc s s' ×ˢ Ioo 0 t)) :=
    (stripL_memLp h.core _ _ _ _).mono_measure (Measure.restrict_mono hsub le_rfl)
  have ig : IntegrableOn (stripL m (dn / 2) lam c F) (Ioc s s' ×ˢ Ioo 0 t) := g2.integrable (by norm_num)
  -- the double primitive
  have e1 : F (s', t) - F (s, t) = ∫ p in Ioc s s' ×ˢ Ioo 0 t, mixed F p := by
    rw [← h.P_eq (by linarith) t, ← h.P_eq (by linarith : 0 ≤ s) t]
    have hN : Continuous fun x => N F (x, t) := by have := continuous_N h.two; fun_prop
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_P h.two x t) (hN.intervalIntegrable _ _),
      intervalIntegral.integral_of_le hss]
    rw [Measure.volume_eq_prod] at im ⊢
    rw [setIntegral_prod _ im]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    simp only [N]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  have iVF : IntegrableOn (fun p => potential m (dn / 2) lam c p * F p) (Ioc s s' ×ˢ Ioo 0 t) := by
    refine (ig.sub (im.const_mul 2)).congr (.of_forall fun p => ?_)
    simp only [Pi.sub_apply, stripL, mixed]; ring
  have e2 : 2 * (F (s', t) - F (s, t)) = (∫ p in Ioc s s' ×ˢ Ioo 0 t, stripL m (dn / 2) lam c F p) -
      ∫ p in Ioc s s' ×ˢ Ioo 0 t, potential m (dn / 2) lam c p * F p := by
    rw [e1, ← integral_sub ig iVF, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [stripL, mixed]; ring
  have b1 : |∫ p in Ioc s s' ×ˢ Ioo 0 t, stripL m (dn / 2) lam c F p| ≤ √Real.pi * |X| * √((s' - s) / len c) := by
    have h1 := sq_setIntegral_le ig g2.integrable_sq
    rw [measureReal_restrict_apply_univ, hvr] at h1
    have h2 : ∫ p in Ioc s s' ×ˢ Ioo 0 t, stripL m (dn / 2) lam c F p ^ 2 ≤ X ^ 2 / len c :=
      (setIntegral_mono_set h.int_g (.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE).trans h.img
    refine abs_le_of_sq_le_sq (h1.trans ?_) (by positivity)
    have h3 : (√Real.pi * |X| * √((s' - s) / len c)) ^ 2 = (s' - s) * Real.pi * (X ^ 2 / len c) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hpi.le, sq_abs, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]; ring
    rw [h3]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (by linarith)) h2 (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg (by linarith) hpi.le)
  have b2 : |∫ p in Ioc s s' ×ˢ Ioo 0 t, potential m (dn / 2) lam c p * F p| ≤ Real.pi * B * M * (Real.exp (-s) + c ^ 2 * Real.exp s') := by
    have hw : Continuous fun x => Real.exp (-x) + c ^ 2 * Real.exp x := by fun_prop
    have iw : IntegrableOn (fun p : ℝ × ℝ => B * M * (Real.exp (-p.1) + c ^ 2 * Real.exp p.1)) (Ioc s s' ×ˢ Ioo 0 t) :=
      ((by fun_prop : Continuous fun p : ℝ × ℝ => B * M * (Real.exp (-p.1) + c ^ 2 * Real.exp p.1)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le iw ?_).trans ?_
    · filter_upwards [ae_restrict_mem hBm] with p hp
      have hp1 : p.1 ∈ Icc 1 (len c + 4) := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have hp2 : p.2 ∈ Icc 0 Real.pi := ⟨hp.2.1.le, by linarith [hp.2.2, ht.2]⟩
      have h1 := h.pot_le hp1 p.2
      have h2 : |F p| ≤ M := by
        refine Real.abs_le_sqrt ?_
        have := P_sq h.two p.1 hp2
        rw [h.P_eq (by linarith [hp1.1])] at this
        exact this.trans (mul_le_mul hp2.2 (hz _ ⟨by linarith [hp1.1], hp1.2⟩) (z_nonneg _) hpi.le)
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ B * (Real.exp (-p.1) + c ^ 2 * Real.exp p.1) * M := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [Measure.volume_eq_prod] at iw ⊢
      rw [setIntegral_prod _ iw]
      simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.1, sub_zero]
      rw [integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le hss]
      have h3 : ∫ x in s..s', (Real.exp (-x) + c ^ 2 * Real.exp x) ≤ Real.exp (-s) + c ^ 2 * Real.exp s' := by
        have h4 : ∀ x, HasDerivAt (fun x => -Real.exp (-x) + c ^ 2 * Real.exp x) (Real.exp (-x) + c ^ 2 * Real.exp x) x := fun x => by
          have h5 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-x) * -1) x := (hasDerivAt_neg x).exp
          exact (h5.neg.add ((Real.hasDerivAt_exp x).const_mul (c ^ 2))).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h4 x) (hw.intervalIntegrable _ _)]
        have := Real.exp_pos (-s')
        have : 0 ≤ c ^ 2 * Real.exp s := by positivity
        linarith
      have h5 : 0 ≤ ∫ x in s..s', (Real.exp (-x) + c ^ 2 * Real.exp x) := intervalIntegral.integral_nonneg hss fun x _ => by positivity
      calc _ ≤ Real.pi * (B * M * (Real.exp (-s) + c ^ 2 * Real.exp s')) :=
            mul_le_mul ht.2 (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) hpi.le
        _ = _ := by ring
  have h9 : 2 * |F (s', t) - F (s, t)| ≤ √Real.pi * |X| * √((s' - s) / len c) +
      Real.pi * B * M * (Real.exp (-s) + c ^ 2 * Real.exp s') := by
    rw [← abs_two, ← abs_mul, e2]
    exact (abs_sub _ _).trans (add_le_add b1 b2)
  have n1 : 0 ≤ √Real.pi * |X| * (Real.exp (-s) + c ^ 2 * Real.exp s') := by positivity
  have n2 : 0 ≤ Real.pi * B * M * √((s' - s) / len c) := by positivity
  nlinarith [abs_nonneg (F (s', t) - F (s, t))]

end FreeEnd.Lower.Mass
