/-
The left end, part 5: for `s ≤ 2` the slices of `F_t` on `(0, π)` are bounded by `‖H F‖` and by the supremum of `|F|`.
-/
import FreeEnd.LeftEndFree

namespace FreeEnd.LeftEnd

open MeasureTheory Set HalfStrip HalfStrip.Corner HalfStrip.FreeCorner
open scoped ENNReal ContDiff

theorem box_fst {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 1)) (T : ℝ) (hT : 0 ≤ T) :
    IntegrableOn (fun q : ℝ × ℝ => f q.1) (box 1 T) ∧ ∫ q in box 1 T, f q.1 = T * ∫ s in Ioc 0 1, f s := by
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 T) := integrableOn_const (by simp)
  have h2 := hf.integrable.mul_prod h1.integrable
  rw [← restrict_box_eq] at h2
  refine ⟨h2.congr (.of_forall fun q => mul_one _), ?_⟩
  have h3 := integral_prod_mul (μ := volume.restrict (Ioc (0 : ℝ) 1)) (ν := volume.restrict (Ioc 0 T)) f fun _ => (1 : ℝ)
  rw [← restrict_box_eq] at h3
  simp only [mul_one] at h3
  rw [h3, setIntegral_const, Real.volume_real_Ioc_of_le hT]; simp; ring

theorem box_sub_two : box 1 Real.pi ⊆ Icc 0 2 ×ˢ Icc 0 Real.pi := prod_mono (fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩) Ioc_subset_Icc_self

/-- The slices at the second corner, the wall `t = π` free. -/
theorem free_corner (m h : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (closed : Prop) (F : ℝ × ℝ → ℝ) (M N : ℝ), Bd m (h + 1 / 2) closed F M N →
    ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (Real.pi - 1)..Real.pi, ft F (s, t) ^ 2 ≤ C * (N + M) ^ 2 := by
  obtain ⟨C₀, h00, hC₀⟩ := free_slice h
  obtain ⟨C₁, h10, hC₁⟩ := first_corner m (h + 1 / 2)
  obtain ⟨K₁, hK10, hK₁⟩ := exists_rest_bound h m 0 0 1 one_pos
  obtain ⟨K₂, hK20, hK₂⟩ := exists_pot_bound m (h + 1 / 2) one_pos
  obtain ⟨D, hD0, hD⟩ := exists_dcu_bound
  have hpi := Real.pi_gt_three
  refine ⟨C₀ * (1 + Real.pi * (4 * K₁ ^ 2) + Real.pi * (4 * D ^ 2 * (C₁ + (1 + K₂ ^ 2)))), by positivity, fun closed F M N hB s hs => ?_⟩
  have hM := hB.hM; have hN := hB.hN
  have hmc : Continuous (mx F) := (mx_smooth hB.core.1).continuous
  have hmi : IntegrableOn (mx F) (box 1 Real.pi) := (hmc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  set a : ℝ → ℝ := fun s => ∫ b in (0 : ℝ)..1, mx F (s, b) with ha
  set b : ℝ → ℝ := fun s => ∫ y in Ioc (1 : ℝ) 2, mx F (s, y) ^ 2 with hb
  have hac : Continuous a := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have hbc : Continuous b := by
    have : Continuous fun s => ∫ y in (1 : ℝ)..2, mx F (s, y) ^ 2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 1 2
    refine this.congr fun s => intervalIntegral.integral_of_le (by norm_num)
  have hb0 : ∀ s, 0 ≤ b s := fun s => integral_nonneg fun _ => sq_nonneg _
  set w : ℝ → ℝ := fun s => 4 * D ^ 2 * (a s ^ 2 + b s) with hw
  have hwc : Continuous w := by fun_prop
  have hwi : IntegrableOn w (Ioc 0 1) := hwc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hw1 : ∫ s in Ioc 0 1, w s ≤ 4 * D ^ 2 * (C₁ + (1 + K₂ ^ 2)) * (N + M) ^ 2 := by
    have i1 : IntegrableOn (fun s => a s ^ 2) (Ioc 0 1) := (hac.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have i2 : IntegrableOn b (Ioc 0 1) := hbc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have b1 : ∫ s in Ioc 0 1, a s ^ 2 ≤ C₁ * (N + M) ^ 2 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]; exact (hC₁ closed F M N hB).2
    have b2 : ∫ s in Ioc 0 1, b s ≤ N ^ 2 + (K₂ * M) ^ 2 := by
      have h1 := mx_sq_le hB.core m (h + 1 / 2) (a := 0) (b := 1) (c := 1) (d := 2) (K := K₂) (M := M) le_rfl (by norm_num) zero_le_one (by linarith)
        zero_le_one (by norm_num) (fun p hp => hK₂ p ⟨⟨hp.1.1.le, by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
          (.inr ⟨hp.2.1.le, by linarith [hp.2.2]⟩)) hB.sup
      have h2 : IntegrableOn (fun p => mx F p ^ 2) (Ioc 0 1 ×ˢ Ioc 1 2) := ((hmc.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have e : volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (1 : ℝ) 2) = (volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 1 2)) := by rw [Measure.prod_restrict]; rfl
      rw [IntegrableOn, e] at h2
      rw [e, integral_prod _ h2] at h1
      refine h1.trans ?_
      have := hB.sq
      have h9 : (1 - 0) * (2 - 1) * (K₂ * M) ^ 2 = (K₂ * M) ^ 2 := by ring
      rw [h9]; linarith
    simp only [hw]
    rw [integral_const_mul, integral_add i1 i2]
    have h3 : N ^ 2 ≤ (N + M) ^ 2 := by nlinarith
    have h4 : M ^ 2 ≤ (N + M) ^ 2 := by nlinarith
    have h5 : (K₂ * M) ^ 2 ≤ K₂ ^ 2 * (N + M) ^ 2 := by rw [mul_pow]; gcongr
    have h6 : (∫ s in Ioc 0 1, a s ^ 2) + ∫ s in Ioc 0 1, b s ≤ (C₁ + (1 + K₂ ^ 2)) * (N + M) ^ 2 := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 4 * D ^ 2)
    linarith
  set u : ℝ × ℝ → ℝ := fun q => cu q.2 * mx F q + deriv cu q.2 * tprimC (mx F) q + fw h q * (cu q.2 * F q) with hu
  have hcu : Continuous cu := cu_smooth.continuous
  have hdcu : Continuous (deriv cu) := cu_smooth.continuous_deriv (by simp)
  have um : AEStronglyMeasurable u (volume.restrict (box 1 Real.pi)) := by
    have h1 := (integrableOn_tprimC hmi).aestronglyMeasurable
    have h2 : Continuous fun q : ℝ × ℝ => cu q.2 * F q := by have := hB.core.1.continuous; fun_prop
    have h3 : Continuous fun q : ℝ × ℝ => cu q.2 * mx F q := by fun_prop
    have h4 : Continuous fun q : ℝ × ℝ => deriv cu q.2 := by fun_prop
    exact (h3.aestronglyMeasurable.add (h4.aestronglyMeasurable.mul h1)).add ((measurable_fw h).aestronglyMeasurable.mul h2.aestronglyMeasurable)
  have hpt : ∀ q ∈ box 1 Real.pi, u q ^ 2 ≤ stripL m (h + 1 / 2) 0 0 F q ^ 2 + 4 * (K₁ * M) ^ 2 + w q.1 := fun q hq => by
    have hw0 : 0 ≤ w q.1 := by have := hb0 q.1; simp only [hw]; positivity
    rcases lt_or_ge q.2 1 with h1 | h1
    · have : u q = 0 := by simp only [hu, cu_zero h1.le, dcu_zero (.inl h1)]; ring
      rw [this]
      nlinarith [sq_nonneg (stripL m (h + 1 / 2) 0 0 F q), sq_nonneg (K₁ * M)]
    · have c1 : 0 ≤ cu q.2 := Real.smoothTransition.nonneg _
      have c2 : cu q.2 ≤ 1 := Real.smoothTransition.le_one _
      set x := stripL m (h + 1 / 2) 0 0 F q with hx
      set y := (potential m (h + 1 / 2) 0 0 q / 2 - fw h q) * F q with hy
      set z := deriv cu q.2 * tprimC (mx F) q with hz
      have e : u q = cu q.2 * (x / 2 - y) + z := by simp only [hu, hx, hy, hz, stripL_eq]; ring
      have b1 : y ^ 2 ≤ (K₁ * M) ^ 2 := by
        rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [hy, abs_mul]; exact mul_le_mul (hK₁ q hq h1) (hB.sup q (box_sub_two hq)) (abs_nonneg _) hK10
      have b2 : 2 * z ^ 2 ≤ w q.1 := by
        rcases le_or_gt q.2 2 with h2 | h2
        · have i1 : ∀ c d, IntegrableOn (fun y => mx F (q.1, y)) (Ioc c d) := fun c d =>
            (Continuous.integrableOn_Icc (by fun_prop : Continuous fun y => mx F (q.1, y))).mono_set Ioc_subset_Icc_self
          have i2 : ∀ c d, IntegrableOn (fun y => mx F (q.1, y) ^ 2) (Ioc c d) := fun c d =>
            (Continuous.integrableOn_Icc (by fun_prop : Continuous fun y => mx F (q.1, y) ^ 2)).mono_set Ioc_subset_Icc_self
          have e1 : tprimC (mx F) q = a q.1 + ∫ y in Ioc 1 q.2, mx F (q.1, y) := by
            rw [tprimC_eq, ha]; simp only
            rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (i1 _ _) (i1 _ _),
              Ioc_union_Ioc_eq_Ioc zero_le_one h1]
          have d1 := sq_integral_le h1 (i1 1 q.2) (i2 1 q.2)
          have d2 : ∫ y in Ioc 1 q.2, mx F (q.1, y) ^ 2 ≤ b q.1 :=
            setIntegral_mono_set (i2 1 2) (.of_forall fun _ => sq_nonneg _) (Ioc_subset_Ioc_right h2).eventuallyLE
          have d0 : 0 ≤ ∫ y in Ioc 1 q.2, mx F (q.1, y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
          have d3 : (∫ y in Ioc 1 q.2, mx F (q.1, y)) ^ 2 ≤ b q.1 := by nlinarith
          have d4 : tprimC (mx F) q ^ 2 ≤ 2 * (a q.1 ^ 2 + b q.1) := by
            rw [e1]; nlinarith [sq_nonneg (a q.1 - ∫ y in Ioc 1 q.2, mx F (q.1, y))]
          have d5 : deriv cu q.2 ^ 2 ≤ D ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hD q.2 ⟨hq.2.1.le, hq.2.2⟩) 2
          have d6 := mul_le_mul d5 d4 (sq_nonneg _) (sq_nonneg _)
          rw [hz, mul_pow]; simp only [hw]; linarith
        · rw [hz, dcu_zero (.inr h2)]; simpa using hw0
      have b3 : (cu q.2 * (x / 2 - y)) ^ 2 ≤ (x / 2 - y) ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ c1 c2)
      rw [e]
      nlinarith [sq_nonneg (cu q.2 * (x / 2 - y) - z), sq_nonneg (x / 2 + y)]
  obtain ⟨j1, j2⟩ := box_fst hwi Real.pi (by linarith)
  have j3 := hB.intG.mono_set box_sub_two
  have j4 : IntegrableOn (fun _ : ℝ × ℝ => 4 * (K₁ * M) ^ 2) (box 1 Real.pi) := integrableOn_const (volume_box_lt_top 1 Real.pi).ne
  have j34 : IntegrableOn (fun q => stripL m (h + 1 / 2) 0 0 F q ^ 2 + 4 * (K₁ * M) ^ 2) (box 1 Real.pi) := j3.add j4
  have hv : volume.real (box 1 Real.pi) = Real.pi := by
    rw [measureReal_def, box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by linarith)]; ring
  have ui : IntegrableOn (fun q => u q ^ 2) (box 1 Real.pi) := (j34.add j1).mono' (um.pow 2) ((ae_restrict_mem (measurableSet_box _ _)).mono fun q hq => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt q hq)
  have hA : ∫ q in box 1 Real.pi, u q ^ 2 ≤ (1 + Real.pi * (4 * K₁ ^ 2) + Real.pi * (4 * D ^ 2 * (C₁ + (1 + K₂ ^ 2)))) * (N + M) ^ 2 := by
    calc _ ≤ ∫ q in box 1 Real.pi, ((stripL m (h + 1 / 2) 0 0 F q ^ 2 + 4 * (K₁ * M) ^ 2) + w q.1) :=
          setIntegral_mono_on ui (j34.add j1) (measurableSet_box _ _) hpt
      _ = (∫ q in box 1 Real.pi, stripL m (h + 1 / 2) 0 0 F q ^ 2) + Real.pi * (4 * (K₁ * M) ^ 2) + Real.pi * ∫ s in Ioc 0 1, w s := by
          rw [integral_add j34 j1, integral_add j3 j4, setIntegral_const, hv, smul_eq_mul, j2]
      _ ≤ N ^ 2 + Real.pi * (4 * (K₁ * M) ^ 2) + Real.pi * (4 * D ^ 2 * (C₁ + (1 + K₂ ^ 2)) * (N + M) ^ 2) := by
          have j5 := (setIntegral_mono_set hB.intG (.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall box_sub_two)).trans hB.sq
          exact add_le_add (add_le_add j5 le_rfl) (mul_le_mul_of_nonneg_left hw1 (by linarith))
      _ ≤ (N + M) ^ 2 + Real.pi * (4 * (K₁ ^ 2 * (N + M) ^ 2)) + Real.pi * (4 * D ^ 2 * (C₁ + (1 + K₂ ^ 2)) * (N + M) ^ 2) := by
          have h3 : N ^ 2 ≤ (N + M) ^ 2 := by nlinarith
          have h4 : M ^ 2 ≤ (N + M) ^ 2 := by nlinarith
          rw [mul_pow]
          gcongr
      _ = _ := by ring
  refine (hC₀ closed m (h + 1 / 2) F M N hB u _ (fun q _ => rfl) um ui hA s hs).trans_eq ?_
  ring

/-- **The slices for `s ≤ 2`**, with the supremum. -/
theorem near_sup (m dn : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (F : ℝ × ℝ → ℝ) (M N : ℝ), Bd m (dn / 2) (Even dn) F M N →
    ∀ s ∈ Icc (0 : ℝ) 2, ∫ t in (0 : ℝ)..Real.pi, ft F (s, t) ^ 2 ≤ C * (N + M) ^ 2 := by
  have hpi := Real.pi_gt_three
  obtain ⟨C₁, h10, hC₁⟩ := first_corner m (dn / 2)
  obtain ⟨C₂, h20, hC₂⟩ : ∃ C, 0 ≤ C ∧ ∀ (F : ℝ × ℝ → ℝ) (M N : ℝ), Bd m (dn / 2) (Even dn) F M N →
      ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (Real.pi - 1)..Real.pi, ft F (s, t) ^ 2 ≤ C * (N + M) ^ 2 := by
    rcases Nat.even_or_odd' dn with ⟨k, hk | hk⟩
    · obtain ⟨C, h0, hC⟩ := second_corner m k
      have e : (dn : ℝ) / 2 = k := by rw [hk]; push_cast; ring
      exact ⟨C, h0, fun F M N hB => hC (Even dn) F M N ⟨k, by omega⟩ (by rwa [e] at hB)⟩
    · obtain ⟨C, h0, hC⟩ := free_corner m k
      have e : (dn : ℝ) / 2 = k + 1 / 2 := by rw [hk]; push_cast; ring
      exact ⟨C, h0, fun F M N hB => hC (Even dn) F M N (by rwa [e] at hB)⟩
  obtain ⟨K, hK0, hK⟩ := exists_pot_bound m (dn / 2) one_pos
  set B := 1 + Real.pi * K ^ 2 with hBd
  have hB0 : 0 ≤ B := by positivity
  -- the increment of a slice over a rectangle where the potential is bounded
  have inc : ∀ (F : ℝ × ℝ → ℝ) (M N : ℝ), Bd m (dn / 2) (Even dn) F M N → ∀ a b c d : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 → b - a ≤ 1 → 0 ≤ c → c ≤ d → d ≤ Real.pi →
      (1 ≤ a ∨ 1 ≤ c ∧ d ≤ Real.pi - 1) → ∫ t in c..d, (ft F (b, t) - ft F (a, t)) ^ 2 ≤ B * (N + M) ^ 2 := by
    intro F M N hB a b c d h1 h2 h3 h4 h5 h6 h7 h8
    have hM := hB.hM; have hN := hB.hN
    have hmc : Continuous (mx F) := (mx_smooth hB.core.1).continuous
    have i1 : ∀ k : ℝ × ℝ → ℝ, Continuous k → IntegrableOn k (Ioc a b ×ˢ Ioc c d) := fun k hk =>
      (hk.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have g1 := slice_sq h2 (i1 _ hmc) (i1 _ (hmc.pow 2))
    have g2 := mx_sq_le hB.core m (dn / 2) (K := K) (M := M) h1 h3 h5 h7 h2 h6 (fun p hp => hK p
      ⟨⟨h1.trans hp.1.1.le, hp.1.2.trans h3⟩, h5.trans hp.2.1.le, hp.2.2.trans h7⟩ (h8.imp (fun h => h.trans hp.1.1.le)
        fun h => ⟨h.1.trans hp.2.1.le, hp.2.2.trans h.2⟩)) hB.sup
    have g3 := hB.sq
    have g0 : 0 ≤ ∫ p in Ioc a b ×ˢ Ioc c d, mx F p ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [intervalIntegral.integral_of_le h6]
    have e : ∀ t, ft F (b, t) - ft F (a, t) = ∫ x in Ioc a b, mx F (x, t) := fun t => by
      rw [← intervalIntegral.integral_of_le h2, ft_sub hB.core.1]
    simp_rw [e]
    have g4 : (b - a) * (d - c) * (K * M) ^ 2 ≤ Real.pi * (K ^ 2 * (N + M) ^ 2) := by
      have : M ^ 2 ≤ (N + M) ^ 2 := by nlinarith
      have h9 : (b - a) * (d - c) ≤ 1 * Real.pi := mul_le_mul h4 (by linarith) (by linarith) zero_le_one
      rw [mul_pow, ← one_mul Real.pi]
      gcongr
    have g5 : N ^ 2 ≤ (N + M) ^ 2 := by nlinarith
    calc _ ≤ _ := g1
      _ ≤ 1 * ∫ p in Ioc a b ×ˢ Ioc c d, mx F p ^ 2 := mul_le_mul_of_nonneg_right h4 g0
      _ ≤ _ := by rw [hBd]; linarith
  have one : ∀ (F : ℝ × ℝ → ℝ) (M N : ℝ), Bd m (dn / 2) (Even dn) F M N → ∀ s ∈ Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..Real.pi, ft F (s, t) ^ 2 ≤ (C₁ + B + C₂) * (N + M) ^ 2 := by
    intro F M N hB s hs
    have hc : Continuous fun t => ft F (s, t) ^ 2 := by have := (ft_smooth hB.core.1).continuous; fun_prop
    have h1 := (hC₁ (Even dn) F M N hB).1 s hs
    have h2 := hC₂ F M N hB s hs
    have h3 := inc F M N hB 0 s 1 (Real.pi - 1) le_rfl hs.1 (by linarith [hs.2]) (by linarith [hs.2]) zero_le_one (by linarith) (by linarith) (.inr ⟨le_rfl, le_rfl⟩)
    have h4 : ∫ t in (1 : ℝ)..(Real.pi - 1), (ft F (s, t) - ft F (0, t)) ^ 2 = ∫ t in (1 : ℝ)..(Real.pi - 1), ft F (s, t) ^ 2 :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        rw [ft_zero hB.core.1 hB.core.2.2.2.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩, sub_zero]
    rw [h4] at h3
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 1 (Real.pi - 1)) (hc.intervalIntegrable (Real.pi - 1) Real.pi)]
    linarith
  refine ⟨2 * (C₁ + B + C₂) + 2 * B, by positivity, fun F M N hB s hs => ?_⟩
  have hsq : 0 ≤ (N + M) ^ 2 := sq_nonneg _
  rcases le_or_gt s 1 with h | h
  · have := one F M N hB s ⟨hs.1, h⟩
    have : 0 ≤ (C₁ + B + C₂) * (N + M) ^ 2 := by positivity
    have : 0 ≤ B * (N + M) ^ 2 := by positivity
    linarith
  · have hfc := (ft_smooth hB.core.1).continuous
    have h1 := one F M N hB 1 ⟨zero_le_one, le_rfl⟩
    have h2 := inc F M N hB 1 s 0 Real.pi zero_le_one h.le hs.2 (by linarith [hs.2]) le_rfl (by linarith) le_rfl (.inl le_rfl)
    have c1 : Continuous fun t => ft F (s, t) ^ 2 := by fun_prop
    have c2 : Continuous fun t => 2 * ft F (1, t) ^ 2 := by fun_prop
    have c3 : Continuous fun t => 2 * (ft F (s, t) - ft F (1, t)) ^ 2 := by fun_prop
    calc _ ≤ ∫ t in (0 : ℝ)..Real.pi, (2 * ft F (1, t) ^ 2 + 2 * (ft F (s, t) - ft F (1, t)) ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith) (c1.intervalIntegrable _ _) ((c2.add c3).intervalIntegrable _ _) fun t _ => by
            nlinarith [sq_nonneg (ft F (s, t) - 2 * ft F (1, t))]
      _ = 2 * (∫ t in (0 : ℝ)..Real.pi, ft F (1, t) ^ 2) + 2 * ∫ t in (0 : ℝ)..Real.pi, (ft F (s, t) - ft F (1, t)) ^ 2 := by
          rw [intervalIntegral.integral_add (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
      _ ≤ _ := by linarith

end FreeEnd.LeftEnd
