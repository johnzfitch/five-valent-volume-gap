/-
The left end, part 41: the mean of an image on a short interval, and the upper bound of the cost there.
-/
import PrescribedMean.LeftSharpMean
import PrescribedMean.LeftWhole

namespace PrescribedMean.LeftSmall

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner LeftDom LeftRange LeftSol LeftApri LeftSeq LeftNorm LeftFlip LeftSharp LeftSharpMean LeftCost
open FreeEnd.Lower.Corner (cn kS cn_nonneg pot_corner kS_nonneg)
open scoped ENNReal

variable {m n : ℕ}

theorem cn_part {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 Real.pi)) {R s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hR : ∀ t ∈ Icc 0 Real.pi, |f t| ≤ R) :
    IntegrableOn (fun t => cn s t * |f t|) (Ioo 0 Real.pi) ∧ ∫ t in Ioo 0 Real.pi, cn s t * |f t| ≤ (∫ t in Ioc (0 : ℝ) 1, cw (s, t) * |f t|) + 4 * R := by
  have hpi := Real.pi_gt_three
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0 ⟨le_rfl, by linarith⟩)
  have hc : ContinuousOn (fun t => cn s t * |f t|) (Icc 0 Real.pi) := by
    refine ContinuousOn.mul ?_ hf.abs
    unfold cn; exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ => (by positivity : 0 < (s ^ 2 + t ^ 2) ^ 2).ne'
  have hi : IntegrableOn (fun t => cn s t * |f t|) (Icc 0 Real.pi) := hc.integrableOn_Icc
  refine ⟨hi.mono_set Ioo_subset_Icc_self, ?_⟩
  have e : Ioc (0 : ℝ) Real.pi = Ioc 0 1 ∪ Ioc 1 Real.pi := (Ioc_union_Ioc_eq_Ioc zero_le_one (by linarith)).symm
  have hi2 := hi.mono_set Ioc_subset_Icc_self
  rw [← integral_Ioc_eq_integral_Ioo, e, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi2.mono_set (Ioc_subset_Ioc_right (by linarith)))
    (hi2.mono_set (Ioc_subset_Ioc_left zero_le_one))]
  refine add_le_add le_rfl ?_
  have h1 : ∫ t in Ioc 1 Real.pi, cn s t * |f t| ≤ ∫ t in Ioc 1 Real.pi, R := by
    refine setIntegral_mono_on (hi2.mono_set (Ioc_subset_Ioc_left zero_le_one)) (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have h2 : cn s t ≤ 1 := by
      rw [cn, div_le_one (by positivity)]
      have h3 : s * t ≤ s ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (s - t)]
      have h4 : 1 ≤ s ^ 2 + t ^ 2 := by nlinarith [ht.1, sq_nonneg s]
      nlinarith
    calc _ ≤ 1 * R := mul_le_mul h2 (hR t ⟨ht0.le, ht.2⟩) (abs_nonneg _) zero_le_one
      _ = R := one_mul R
  refine h1.trans ?_
  rw [setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) hR0

theorem eg_flip {F G : ℝ × ℝ → ℝ} : eg (fun p => F (Corner.flip p)) (fun p => -G (Corner.flip p)) = eg F G := by
  have h1 : ∀ f : ℝ × ℝ → ℝ, ∫ p in strip, f (Corner.flip p) = ∫ p in strip, f p := fun f =>
    measurePreserving_flip.integral_comp (MeasurableEquiv.ofInvolutive Corner.flip (fun p => Corner.flip_flip p) measurePreserving_flip.measurable).measurableEmbedding f
  have hb : MeasurableSet (Ioo (1 : ℝ) 2 ×ˢ Ioo 0 Real.pi) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : Ioo (1 : ℝ) 2 ×ˢ Ioo 0 Real.pi ⊆ strip := fun p hp => ⟨zero_lt_one.trans hp.1.1, hp.2⟩
  have h2 : ∀ f : ℝ × ℝ → ℝ, ∫ p in Ioo 1 2 ×ˢ Ioo 0 Real.pi, f p = ∫ p in strip, (Ioo (1 : ℝ) 2 ×ˢ Ioo 0 Real.pi).indicator f p := fun f => by
    rw [setIntegral_indicator hb, inter_eq_right.2 hsub]
  unfold eg
  congr 1
  · rw [← h1 fun p => G p ^ 2]; simp only [neg_sq]
  · rw [h2, h2, ← h1 (Set.indicator _ fun p => F p ^ 2)]
    refine setIntegral_congr_fun measurableSet_strip fun p hp => ?_
    have h3 : p ∈ Ioo (1 : ℝ) 2 ×ˢ Ioo 0 Real.pi ↔ Corner.flip p ∈ Ioo (1 : ℝ) 2 ×ˢ Ioo 0 Real.pi :=
      ⟨fun h => ⟨h.1, sub_pos.2 h.2.2, sub_lt_self _ h.2.1⟩, fun h => ⟨h.1, hp.2⟩⟩
    by_cases h : p ∈ Ioo (1 : ℝ) 2 ×ˢ Ioo 0 Real.pi
    · simp only [indicator_of_mem h, indicator_of_mem (h3.1 h)]
    · simp only [indicator_of_notMem h, indicator_of_notMem fun h' => h (h3.2 h')]

theorem mean_small (hmn : m ≤ n) : ∃ C, 0 ≤ C ∧ ∀ L δ, Par L δ → ∀ G : H, G ∈ rng m (2 * n) →
    ∫⁻ s in Ioo 0 (Real.exp (-L)), ENNReal.ofReal (mn G s ^ 2) ≤ ENNReal.ofReal (C * (sC m δ + sC n δ + 1) * Real.exp (-L) * ‖G‖ ^ 2) := by
  have hpi := Real.pi_pos
  have hmn' : Even (2 * n) → 2 * m ≤ 2 * n := fun _ => by omega
  obtain ⟨C₁, hC₁, hno⟩ := exists_norm (Or.inl (ev2 n)) hmn'
  obtain ⟨C₂, hC₂, hc2⟩ := corner_sol m n
  obtain ⟨C₃, hC₃, hc3⟩ := corner_sol n m
  obtain ⟨K, hK, hptw⟩ := ptw m (2 * n) (Or.inl (ev2 n))
  set k := kS m n 1 with hk
  have hk0 : 0 ≤ k := kS_nonneg _ _ _
  refine ⟨3 * k ^ 2 * (C₂ * C₁ + C₃ * C₁ + 256 * K ^ 2 * C₁), by positivity, fun L δ hL G hG => ?_⟩
  obtain ⟨F₀, hF₀⟩ := (mem_rng_iff (Or.inl (ev2 n)) hmn').1 hG
  obtain ⟨F, -, hS, hE, -, -⟩ := hno _ _ hF₀
  have hGn : ∫ p in strip, G p ^ 2 = ‖G‖ ^ 2 := by rw [← LeftHom.norm_toLp_sq (Lp.memLp G), Lp.toLp_coeFn]
  rw [hGn] at hE
  set M := C₁ * ‖G‖ ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hSf := sol_flip hS
  have hEf : eg (fun p => F (Corner.flip p)) (fun p => -G (Corner.flip p)) ≤ M := by
    rw [eg_flip]; exact hE
  have b1 := hc2 L δ hL _ _ _ hS hE
  have b2 := hc3 L δ hL _ _ _ hSf hEf
  have hFc := hS.1.cont
  have hFf := hSf.1.cont
  have h1 : Real.exp (-L) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith [hL.L0])
  have s1 := corner_slice hFc hL.L0 b1
  have s2 := corner_slice hFf hL.L0 b2
  set a : ℝ → ℝ := fun s => ∫ t in Ioc (0 : ℝ) 1, cw (s, t) * |F (s, t)| with ha
  set b : ℝ → ℝ := fun s => ∫ t in Ioc (0 : ℝ) 1, cw (s, t) * |F (Corner.flip (s, t))| with hb
  set R : ℝ := K * √M * 2 with hR
  have hR0 : 0 ≤ R := by positivity
  have hsub : Ioo 0 (Real.exp (-L)) ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
  have pt : ∀ᵐ s ∂volume.restrict (Ioo 0 (Real.exp (-L))), mn G s ^ 2 ≤ 3 * k ^ 2 * a s ^ 2 + (3 * k ^ 2 * b s ^ 2 + 3 * k ^ 2 * (8 * R) ^ 2) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (mn_img (ev2 n) hS), ae_restrict_mem measurableSet_Ioo] with s e1 hs
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ 1 := hs.2.le.trans h1
    have cF : ContinuousOn (fun t => F (s, t)) (Icc 0 Real.pi) := hFc.comp (by fun_prop) fun t ht => ⟨hs0.le, ht⟩
    have hFR : ∀ t ∈ Icc 0 Real.pi, |F (s, t)| ≤ R := fun t ht => by
      refine ((hptw _ _ _ hS hE).2 (s, t) ⟨hs0.le, ht⟩).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (Real.sqrt_le_sqrt (show 1 + (s, t).1 ≤ 2 ^ 2 by simp only; linarith)).trans ?_
      rw [Real.sqrt_sq (by norm_num)]
    have cFf : ContinuousOn (fun t => F (s, Real.pi - t)) (Icc 0 Real.pi) := cF.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨i1, p1⟩ := cn_part cF hs0 hs1 hFR
    obtain ⟨i2, p2⟩ := cn_part cFf hs0 hs1 fun t ht => hFR _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hrefl : ∀ u : ℝ → ℝ, ∫ t in Ioo 0 Real.pi, u (Real.pi - t) = ∫ t in Ioo 0 Real.pi, u t := fun u => by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le, ← intervalIntegral.integral_of_le hpi.le,
        intervalIntegral.integral_comp_sub_left]; simp
    have i2' : IntegrableOn (fun t => cn s (Real.pi - t) * |F (s, t)|) (Ioo 0 Real.pi) := by
      have hc : ContinuousOn (fun t => cn s (Real.pi - t) * |F (s, t)|) (Icc 0 Real.pi) := by
        refine ContinuousOn.mul ?_ cF.abs
        unfold cn; exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ => (by positivity : 0 < (s ^ 2 + (Real.pi - t) ^ 2) ^ 2).ne'
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have p2' : ∫ t in Ioo 0 Real.pi, cn s (Real.pi - t) * |F (s, t)| ≤ b s + 4 * R := by
      rw [← hrefl]; simp only [sub_sub_cancel]; exact p2
    have q : |mn G s| ≤ k * (a s + b s + 8 * R) := by
      rw [e1, hf2, mn, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (g := fun t => k * (cn s t * |F (s, t)|) + k * (cn s (Real.pi - t) * |F (s, t)|)) ((i1.const_mul k).add (i2'.const_mul k)) ?_).trans ?_
      · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have := mul_le_mul_of_nonneg_right (pot_corner m n (S := 1) (p := (s, t)) ⟨hs0, ht⟩ hs1) (abs_nonneg (F (s, t)))
        refine this.trans (le_of_eq ?_)
        simp only [hk]; ring
      · rw [integral_add (i1.const_mul k) (i2'.const_mul k), integral_const_mul, integral_const_mul]
        have := mul_le_mul_of_nonneg_left p1 hk0
        have := mul_le_mul_of_nonneg_left p2' hk0
        change k * _ + k * _ ≤ k * (a s + b s + 8 * R)
        linarith
    have q2 := pow_le_pow_left₀ (abs_nonneg _) q 2
    rw [sq_abs] at q2
    refine q2.trans ?_
    rw [mul_pow]
    have : (a s + b s + 8 * R) ^ 2 ≤ 3 * a s ^ 2 + (3 * b s ^ 2 + 3 * (8 * R) ^ 2) := by
      nlinarith [sq_nonneg (a s - b s), sq_nonneg (a s - 8 * R), sq_nonneg (b s - 8 * R)]
    calc _ ≤ k ^ 2 * (3 * a s ^ 2 + (3 * b s ^ 2 + 3 * (8 * R) ^ 2)) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring
  have ms : ∀ f : ℝ × ℝ → ℝ, ContinuousOn f closedStrip → AEMeasurable (fun s => ∫ t in Ioc (0 : ℝ) 1, cw (s, t) * |f (s, t)|) (volume.restrict (Ioo 0 (Real.exp (-L)))) := fun f hf => by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => cw p * |f p|) ((volume.restrict (Ioo 0 (Real.exp (-L)))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine measurable_cw.aestronglyMeasurable.mul ?_
      have : AEStronglyMeasurable f (volume.restrict (Ioo 0 (Real.exp (-L)) ×ˢ Ioc (0 : ℝ) 1)) := (hf.mono fun p hp => ⟨hp.1.1.le, hp.2.1.le, by
        linarith [hp.2.2, Real.pi_gt_three]⟩).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioc)
      exact this.norm
    exact hm.integral_prod_right'.aemeasurable
  have m1 : AEMeasurable a (volume.restrict (Ioo 0 (Real.exp (-L)))) := ms _ hFc
  have m2 : AEMeasurable b (volume.restrict (Ioo 0 (Real.exp (-L)))) := ms _ hFf
  have c0 : 0 ≤ 3 * k ^ 2 := by positivity
  have hR2 : (8 * R) ^ 2 = 256 * K ^ 2 * M := by rw [hR, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM0]; ring
  have he := Real.exp_pos (-L)
  have q1 := sC_nonneg (m := m) hL.d0
  have q2 := sC_nonneg (m := n) hL.d0
  calc _ ≤ ∫⁻ s in Ioo 0 (Real.exp (-L)), ENNReal.ofReal (3 * k ^ 2 * a s ^ 2 + (3 * k ^ 2 * b s ^ 2 + 3 * k ^ 2 * (8 * R) ^ 2)) :=
        lintegral_mono_ae (pt.mono fun s hs => ENNReal.ofReal_le_ofReal hs)
    _ = ENNReal.ofReal (3 * k ^ 2) * (∫⁻ s in Ioo 0 (Real.exp (-L)), ENNReal.ofReal (a s ^ 2)) + (ENNReal.ofReal (3 * k ^ 2) * (∫⁻ s in Ioo 0 (Real.exp (-L)), ENNReal.ofReal (b s ^ 2)) +
        ENNReal.ofReal (3 * k ^ 2 * (8 * R) ^ 2) * ENNReal.ofReal (Real.exp (-L))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have e4 : ENNReal.ofReal (3 * k ^ 2 * (8 * R) ^ 2) * ENNReal.ofReal (Real.exp (-L)) = ∫⁻ _ in Ioo 0 (Real.exp (-L)), ENNReal.ofReal (3 * k ^ 2 * (8 * R) ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      rw [e4, ← lintegral_add_right _ measurable_const, ← lintegral_add_left' ((m1.pow_const 2).ennreal_ofReal.const_mul _)]
      refine lintegral_congr fun s => ?_
      rw [← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (3 * k ^ 2) * ENNReal.ofReal (sC m δ * Real.exp (-L) * (C₂ * M)) + (ENNReal.ofReal (3 * k ^ 2) * ENNReal.ofReal (sC n δ * Real.exp (-L) * (C₃ * M)) +
        ENNReal.ofReal (3 * k ^ 2 * (8 * R) ^ 2) * ENNReal.ofReal (Real.exp (-L))) := by gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hR2]
      have w : 0 ≤ 3 * k ^ 2 * Real.exp (-L) * M := by positivity
      have w1 : 3 * k ^ 2 * (sC m δ * Real.exp (-L) * (C₂ * M)) + (3 * k ^ 2 * (sC n δ * Real.exp (-L) * (C₃ * M)) + 3 * k ^ 2 * (256 * K ^ 2 * M) * Real.exp (-L)) =
        3 * k ^ 2 * Real.exp (-L) * M * (sC m δ * C₂ + sC n δ * C₃ + 256 * K ^ 2) := by ring
      have w2 : 3 * k ^ 2 * (C₂ * C₁ + C₃ * C₁ + 256 * K ^ 2 * C₁) * (sC m δ + sC n δ + 1) * Real.exp (-L) * ‖G‖ ^ 2 =
        3 * k ^ 2 * Real.exp (-L) * M * ((C₂ + C₃ + 256 * K ^ 2) * (sC m δ + sC n δ + 1)) := by rw [hM]; ring
      rw [w1, w2]
      refine mul_le_mul_of_nonneg_left ?_ w
      have := mul_nonneg hC₃ q1; have := mul_nonneg hC₂ q2; have := mul_nonneg (sq_nonneg K) q1; have := mul_nonneg (sq_nonneg K) q2
      nlinarith

end PrescribedMean.LeftSmall
