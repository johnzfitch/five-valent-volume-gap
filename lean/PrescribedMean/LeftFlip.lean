/-
The left end, part 19: the reflection `t ↦ π - t` of the pairs for a closed wall, and the data of a pair on the lower half of the strip.
-/
import PrescribedMean.LeftExt
import HalfStrip.RegularFlip

namespace PrescribedMean.LeftFlip

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit LeftHom LeftNorm LeftSeq LeftExt

theorem hf2 (n : ℕ) : ((2 * n : ℕ) : ℝ) / 2 = n := by push_cast; ring

theorem ev2 (n : ℕ) : Even (2 * n) := ⟨n, by ring⟩

/-- The reflected pair. -/
theorem sol_flip {m n : ℕ} {F G : ℝ × ℝ → ℝ} (h : Sol m (2 * n) F G) : Sol n (2 * m) (fun p => F (flip p)) (fun p => -G (flip p)) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, E, h2⟩ := h
  have zp := h1.zp (ev2 n)
  rw [hf2] at h1
  have e : mix n m (fun p => F (flip p)) (fun p => -G (flip p)) = fun p => -mix m n F G (flip p) := by
    funext p; simp only [mix]; rw [pot_flip m n p, Corner.flip]; ring
  have fl : ∀ {t : ℝ}, t ∈ Icc 0 Real.pi → Real.pi - t ∈ Icc 0 Real.pi := fun ht => ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  refine ⟨?_, E, fun S hS => ?_⟩
  · rw [hf2]
    refine ⟨(h1.img.comp_measurePreserving measurePreserving_flip).neg, h1.cont.comp contDiff_flip.continuous.continuousOn fun p hp => flip_mem hp,
      fun t ht => h1.z0 _ (fl ht), fun s hs => ?_, fun _ s hs => ?_, ?_, fun s t hs ht => ?_, fun s t hs ht => ?_⟩
    · simp only [Corner.flip, sub_zero]; exact zp s hs
    · simp only [Corner.flip, sub_self]; exact h1.zt s hs
    · obtain ⟨α, hα, C, a6⟩ := h1.cor
      refine ⟨α, hα, C, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [← dist_flip_pi] at h ⊢; exact (a6 _ (flip_mem hp)).2 h
      · rw [← dist_flip_zero] at h ⊢; exact (a6 _ (flip_mem hp)).1 h
    · rw [e]; exact (flip_box ht (h1.int s _ hs pi_mem)).1.neg
    · rw [e, dprim, integral_neg, (flip_box ht (h1.int s _ hs pi_mem)).2]
      have a1 := h1.eq s Real.pi hs pi_mem
      have a2 := h1.eq s _ hs (fl ht)
      rw [zp s hs] at a1
      rw [dprim] at a1 a2
      simp only [Corner.flip] at a1 a2 ⊢
      rw [← a1, a2]; ring
  · have h3 := h2 S hS
    refine ⟨h3.nn, fun s hs => ?_, fun s hs t ht t' ht' => ?_, fun p hp => h3.c1 (ev2 n) p hp, fun _ p hp => ?_⟩
    · simp only [Corner.flip, sub_zero]; exact zp s hs.1
    · have := h3.hol s hs _ (fl ht) _ (fl ht')
      rwa [show Real.pi - t - (Real.pi - t') = -(t - t') by ring, abs_neg] at this
    · have := h3.c0 p hp
      simpa only [Corner.flip, sub_sub_cancel] using this

/-- The bound by `√s`. -/
theorem sol_sqrt {m dn : ℕ} (hd : Even dn ∨ dn = 1) {F G : ℝ × ℝ → ℝ} (h : Sol m dn F G) : ∃ B, 0 ≤ B ∧ ∀ p ∈ closedStrip, |F p| ≤ B * √p.1 := by
  obtain ⟨C, hC, hin⟩ := incr m dn hd
  obtain ⟨K, hK, hp⟩ := ptw m dn hd
  obtain ⟨h1, E, h2⟩ := id h
  have hG0 : 0 ≤ ∫ p in strip, G p ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hE := (h2 2 le_rfl).nn
  set E' := E + ∫ p in strip, G p ^ 2
  refine ⟨C * √E' * 4 + K * √(eg F G) * 2, by positivity, fun p hp' => ?_⟩
  have hs : 0 ≤ p.1 := hp'.1
  rcases le_total p.1 1 with h3 | h3
  · have h4 := hin F G E' h1.cont h1.img (fun q hq => Dom.two_eq h1 hq) (fun S hS => Est.mono (h2 S hS) (by linarith)) (by linarith) 0 p.1 le_rfl hs p.2 hp'.2
    have h0 : om 0 = 0 := intervalIntegral.integral_same
    rw [h1.z0 p.2 hp'.2, sub_zero, sub_zero, h0, sub_zero] at h4
    have h5 := om_near ⟨hs, h3⟩
    calc _ ≤ _ := h4
      _ ≤ C * √E' * (4 * √p.1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by have : 0 ≤ K * √(eg F G) * 2 * √p.1 := by positivity
                  linarith
  · have h4 := (hp F G _ h le_rfl).2 p hp'
    have h5 : √(1 + p.1) ≤ 2 * √p.1 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp, ← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    calc _ ≤ _ := h4
      _ ≤ K * √(eg F G) * (2 * √p.1) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ _ := by have : 0 ≤ C * √E' * 4 * √p.1 := by positivity
                  linarith

theorem fst_strip {k : ℝ → ℝ} (hk : MemLp k 2 (volume.restrict (Ioi 0))) : MemLp (fun p : ℝ × ℝ => k p.1) 2 (volume.restrict strip) := by
  have h0 : AEStronglyMeasurable (fun p : ℝ × ℝ => k p.1) (volume.restrict strip) := by
    rw [LeftMean.strip_prod]; exact hk.aestronglyMeasurable.comp_fst
  refine (memLp_two_iff_integrable_sq h0).2 ?_
  have h1 := prod_int (f := fun s => k s ^ 2) (g := fun _ => 1) hk.integrable_sq (integrableOn_const (by simp))
  refine Integrable.congr h1 (.of_forall fun p => ?_)
  simp only [mul_one]

/-- The primitive of a function of `s`. -/
noncomputable def pr (k : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x in Ioc 0 s, k x

theorem dprim_fst {k : ℝ → ℝ} (hk : MemLp k 2 (volume.restrict (Ioi 0))) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    dprim (fun q => k q.1) p = pr k p.1 * p.2 := by
  have h := (((fst_strip hk).mono_measure (restrict_box_le p.1)).integrable one_le_two).mono_measure (Measure.restrict_mono (box_mono (le_refl p.1) hp.2.2) le_rfl)
  rw [dprim, box, Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact h), pr, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  simp only
  rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hp.2.1, smul_eq_mul, mul_comm]

/-- The product of the potential and `c(s) t` for a primitive `c` that vanishes near `s = 0`. -/
theorem psi_memLp (m n : ℝ) {k : ℝ → ℝ} (hk : MemLp k 2 (volume.restrict (Ioi 0))) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ s ≤ δ, k s = 0) {b : ℝ → ℝ} (hb : Measurable b)
    (hb1 : ∀ t ∈ Ioo 0 Real.pi, |b t| ≤ Real.pi) :
    MemLp (fun p => V m n p * (pr k p.1 * b p.2)) 2 (volume.restrict strip) := by
  obtain ⟨C, hC, hp⟩ := LeftDense.pot_far m n hδ
  obtain ⟨D, hD, hd⟩ := dprim_le (fst_strip hk)
  have hpi := Real.pi_pos
  have hc : ∀ s, 0 ≤ s → |pr k s| ≤ D * √s := fun s hs => by
    have h1 := hd (s, 1) ⟨mem_Ici.2 hs, zero_le_one, by linarith [Real.pi_gt_three]⟩
    rwa [dprim_fst hk ⟨mem_Ici.2 hs, zero_le_one, by linarith [Real.pi_gt_three]⟩, mul_one] at h1
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => pr k p.1) (volume.restrict strip) := by
    have h1 : ContinuousOn (dprim fun q => k q.1) closedStrip := dprim_cont fun S _ => ((fst_strip hk).mono_measure (restrict_box_le S)).integrable one_le_two
    refine (cont_aesm (h1.comp (f := fun p : ℝ × ℝ => (p.1, (1 : ℝ))) (by fun_prop) fun p hp => ⟨hp.1, zero_le_one, by linarith [Real.pi_gt_three]⟩)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
    rw [Function.comp_apply, dprim_fst hk (p := (p.1, 1)) ⟨le_of_lt (show 0 < p.1 from hp.1), zero_le_one, by linarith [Real.pi_gt_three]⟩, mul_one]
  refine memLp_exp (c := C * D * Real.pi) ((measurable_potential _ _ _ _).aestronglyMeasurable.mul (hm.mul (hb.comp measurable_snd).aestronglyMeasurable)) (by positivity) ?_
  filter_upwards [ae_restrict_mem measurableSet_strip] with p hp'
  have hs : 0 < p.1 := hp'.1
  rcases le_total p.1 δ with h | h
  · have : pr k p.1 = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx => h0 x (hx.2.trans h)
    rw [this, zero_mul, mul_zero, abs_zero]; positivity
  · have h2 : √p.1 ≤ 1 + p.1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    rw [abs_mul, abs_mul]
    calc _ ≤ (C * Real.exp (-p.1)) * ((D * (1 + p.1)) * Real.pi) :=
          mul_le_mul (hp p (strip_subset_closedStrip hp') h) (mul_le_mul ((hc _ hs.le).trans (mul_le_mul_of_nonneg_left h2 hD)) (hb1 _ hp'.2) (abs_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = _ := by ring

/-- **The data on the lower half.** -/
theorem half {m n : ℕ} {F G : ℝ × ℝ → ℝ} (h : Sol m (2 * n) F G) {k : ℝ → ℝ} (hk : MemLp k 2 (volume.restrict (Ioi 0))) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ s ≤ δ, k s = 0) : ∃ F', Sol m 1 F' (lo.indicator fun p => G p + V m n p * (pr k p.1 * p.2) + 2 * k p.1 -
        (V m n p - V m (1 / 2) p) * (F p + pr k p.1 * p.2)) ∧ ∀ p ∈ closedStrip, p.2 ≤ Real.pi / 2 → F' p = F p + pr k p.1 * p.2 := by
  have hpi := Real.pi_pos
  obtain ⟨B, hB, hb⟩ := sol_sqrt (Or.inl (ev2 n)) h
  obtain ⟨D, hD, hd⟩ := dprim_le (fst_strip hk)
  have hki : ∀ S, 0 ≤ S → IntegrableOn (fun p : ℝ × ℝ => k p.1) (box S Real.pi) := fun S _ => ((fst_strip hk).mono_measure (restrict_box_le S)).integrable one_le_two
  set P : ℝ × ℝ → ℝ := fun p => F p + pr k p.1 * p.2 with hP
  have hPe : ∀ p ∈ closedStrip, P p = F p + dprim (fun q => k q.1) p := fun p hp => by rw [dprim_fst hk hp]
  have hPc : ContinuousOn P closedStrip := (h.1.cont.add (dprim_cont hki)).congr hPe
  have hPb : ∀ p ∈ closedStrip, |P p| ≤ (B + D) * √p.1 := fun p hp => by
    rw [hPe p hp, add_mul]; exact (abs_add_le _ _).trans (add_le_add (hb p hp) (hd p hp))
  set G₁ : ℝ × ℝ → ℝ := fun p => G p + V m n p * (pr k p.1 * p.2) + 2 * k p.1 - lo.indicator (fun p => (V m n p - V m (1 / 2) p) * P p) p with hG1
  have hW : MemLp (lo.indicator fun p => (V m n p - V m (1 / 2) p) * P p) 2 (volume.restrict strip) := by
    refine memLp_exp (c := |4 * (n : ℝ) ^ 2 - 1| * (B + D)) ((((measurable_potential _ _ _ _).sub (measurable_potential _ _ _ _)).aestronglyMeasurable.mul
      (cont_aesm hPc)).indicator lo_meas) (by positivity) ?_
    filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
    have hs : 0 < p.1 := hp.1
    have h2 : √p.1 ≤ 1 + p.1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    by_cases hl : p ∈ lo
    · rw [indicator_of_mem hl, abs_mul]
      calc _ ≤ (|4 * (n : ℝ) ^ 2 - 1| * Real.exp (-p.1)) * ((B + D) * (1 + p.1)) :=
            mul_le_mul (pot_low _ _ (strip_subset_closedStrip hp) hl) ((hPb p (strip_subset_closedStrip hp)).trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
              (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [indicator_of_notMem hl, abs_zero]; positivity
  have hG1m : MemLp G₁ 2 (volume.restrict strip) :=
    ((h.1.img.add (psi_memLp m n hk hδ h0 measurable_id fun t ht => by rw [id, abs_of_pos ht.1]; exact ht.2.le)).add ((fst_strip hk).const_mul 2)).sub hW
  have hmx : lo.indicator (mix m (1 / 2) P G₁) = lo.indicator fun p => mix m n F G p + k p.1 := by
    funext p
    by_cases hl : p ∈ lo
    · rw [indicator_of_mem hl, indicator_of_mem hl, mix, mix, hG1]; simp only; rw [indicator_of_mem hl, hP]; ring
    · rw [indicator_of_notMem hl, indicator_of_notMem hl]
  have hF1 := h.1
  rw [hf2] at hF1
  have hii : ∀ S, 0 ≤ S → IntegrableOn (fun p => mix m n F G p + k p.1) (box S Real.pi) := fun S hS => (hF1.int S _ hS pi_mem).add (hki S hS)
  have q1 : ∀ s t, 0 ≤ s → t ∈ Icc 0 (Real.pi / 2) → P (s, t) = dprim (mix m (1 / 2) P G₁) (s, t) := fun s t hs ht => by
    have ht' : t ∈ Icc 0 Real.pi := ⟨ht.1, by linarith [ht.2]⟩
    rw [hPe (s, t) ⟨hs, ht'⟩, hF1.eq s t hs ht', ← dprim_add (hF1.int s _ hs pi_mem) (hki s hs) le_rfl ht'.2, dprim, dprim]
    refine setIntegral_congr_fun (measurableSet_box _ _) fun q hq => ?_
    have hl : q ∈ lo := hq.2.2.trans ht.2
    have := congrFun hmx q
    rw [indicator_of_mem hl, indicator_of_mem hl] at this
    exact this.symm
  have q2 : Gr (lo.indicator (mix m (1 / 2) P G₁)) := by
    rw [hmx]
    obtain ⟨K, hK, hmaj⟩ := maj m (2 * n) (Or.inl (ev2 n))
    obtain ⟨-, E, hE⟩ := id h
    have hEn := (hE 2 le_rfl).nn
    have g1 : MemLp (lo.indicator fun p => 1 / 2 * G p + k p.1) 2 (volume.restrict strip) :=
      ((h.1.img.const_mul (1 / 2)).add (fst_strip hk)).indicator lo_meas.nullMeasurableSet
    have hVm : AEStronglyMeasurable (lo.indicator fun p => -(1 / 2) * (V m n p * F p)) (volume.restrict strip) :=
      (((measurable_potential _ _ _ _).aestronglyMeasurable.mul (cont_aesm h.1.cont)).const_mul _).indicator lo_meas
    have g2 : Gr (lo.indicator fun p => -(1 / 2) * (V m n p * F p)) := by
      refine gr_of_maj hVm (c := K * √E) (by positivity) ?_
      filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
      have h3 := hmaj _ E F (by linarith [le_max_right p.1 2]) (hE _ (le_max_right _ _)) (7 / 8) (by norm_num) le_rfl p hp (le_max_left _ _)
      rw [show (5 / 4 - 7 / 8 : ℝ) = 3 / 8 by norm_num, hf2] at h3
      by_cases hl : p ∈ lo
      · rw [indicator_of_mem hl, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [abs_nonneg (V m n p * F p)]
      · rw [indicator_of_notMem hl, abs_zero]; exact (abs_nonneg _).trans h3
    have hi1 : ∀ S, 0 ≤ S → IntegrableOn (lo.indicator fun p => 1 / 2 * G p + k p.1) (box S Real.pi) := fun S _ => (g1.mono_measure (restrict_box_le S)).integrable one_le_two
    have e : (lo.indicator fun p => mix m n F G p + k p.1) =
        fun p => lo.indicator (fun p => 1 / 2 * G p + k p.1) p + lo.indicator (fun p => -(1 / 2) * (V m n p * F p)) p := by
      funext p
      by_cases hl : p ∈ lo
      · rw [indicator_of_mem hl, indicator_of_mem hl, indicator_of_mem hl, mix]; ring
      · rw [indicator_of_notMem hl, indicator_of_notMem hl, indicator_of_notMem hl, add_zero]
    rw [e]
    refine LeftSol.Gr.add hi1 (fun S hS => ?_) (LeftDense.gr_of_memLp g1 .rfl) g2
    have h4 := ((hii S hS).indicator lo_meas).sub (hi1 S hS)
    rw [e] at h4
    exact h4.congr (.of_forall fun p => by simp)
  obtain ⟨F', h1, h2⟩ := ext m (P := P) (G := G₁) hG1m hPc (fun s hs => by simp only [hP, mul_zero, add_zero]; exact hF1.zt s hs) (add_nonneg hB hD) hPb
    (fun S hS => by rw [hmx]; exact (hii S hS).indicator lo_meas) q1 q2
  refine ⟨F', LeftHom.Sol.congr h1 (.of_forall fun p => ?_), h2⟩
  by_cases hl : p ∈ lo
  · rw [indicator_of_mem hl, indicator_of_mem hl, hG1]; simp only; rw [indicator_of_mem hl]
  · rw [indicator_of_notMem hl, indicator_of_notMem hl]

end PrescribedMean.LeftFlip
