/-
The left end, part 24: an element of the kernel of the glued problem is a pair for `(m, n)` whose image is a function of `s`; the range is dense.
-/
import PrescribedMean.LeftBack

namespace PrescribedMean.LeftKer

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit LeftHom LeftNorm LeftSeq LeftExt LeftFred LeftPhi LeftGlue
open LeftFlip LeftGlueOp LeftBack

/-- The bounds of a glued function. -/
theorem est_gl {n : ℕ} {S E : ℝ} {F₁ F₂ : ℝ × ℝ → ℝ} (h1 : Est 1 S E F₁) (h2 : Est 1 S E F₂) (hm : ∀ s ∈ Icc 0 S, F₁ (s, Real.pi / 2) = F₂ (s, Real.pi / 2)) :
    Est (2 * n) S (2 * E) (gl F₁ F₂) := by
  have hpi := Real.pi_gt_three
  have hE := h1.nn
  have hsq : √E ≤ √(2 * E) := Real.sqrt_le_sqrt (by linarith)
  have hm0 : Real.pi / 2 ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have fl : ∀ {t : ℝ}, t ∈ Icc 0 Real.pi → Real.pi - t ∈ Icc 0 Real.pi := fun ht => ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have mixed : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 Real.pi, ∀ t' ∈ Icc 0 Real.pi, t ≤ Real.pi / 2 → Real.pi / 2 < t' →
      (F₁ (s, t) - F₂ (s, Real.pi - t')) ^ 2 ≤ (1 + s) * (2 * E) * |t - t'| := fun s hs t ht t' ht' h3 h4 => by
    have a1 := h1.hol s hs t ht _ hm0
    have a2 := h2.hol s hs _ hm0 _ (fl ht')
    rw [← hm s hs] at a2
    have a3 := sq_add_le (F₁ (s, t) - F₁ (s, Real.pi / 2)) (F₁ (s, Real.pi / 2) - F₂ (s, Real.pi - t'))
    rw [sub_add_sub_cancel] at a3
    have e1 : |t - t'| = |t - Real.pi / 2| + |Real.pi / 2 - (Real.pi - t')| := by
      rw [abs_of_nonpos (by linarith : t - t' ≤ 0), abs_of_nonpos (by linarith : t - Real.pi / 2 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ Real.pi / 2 - (Real.pi - t'))]; ring
    rw [e1]; linarith
  refine ⟨by linarith, fun s hs => ?_, fun s hs t ht t' ht' => ?_, fun p hp => ?_, fun _ p hp => ?_⟩
  · rw [gl_lo (show ((s, 0) : ℝ × ℝ) ∈ lo from by change (0 : ℝ) ≤ Real.pi / 2; linarith)]; exact h1.z s hs
  · have b0 : 0 ≤ (1 + s) * E * |t - t'| := mul_nonneg (mul_nonneg (by linarith [hs.1]) hE) (abs_nonneg _)
    by_cases h3 : t ≤ Real.pi / 2 <;> by_cases h4 : t' ≤ Real.pi / 2
    · rw [gl_lo (show ((s, t) : ℝ × ℝ) ∈ lo from h3), gl_lo (show ((s, t') : ℝ × ℝ) ∈ lo from h4)]
      exact (h1.hol s hs t ht t' ht').trans (by linarith)
    · rw [gl_lo (show ((s, t) : ℝ × ℝ) ∈ lo from h3), gl_hi (show ((s, t') : ℝ × ℝ) ∉ lo from h4)]
      exact mixed s hs t ht t' ht' h3 (not_le.1 h4)
    · rw [gl_hi (show ((s, t) : ℝ × ℝ) ∉ lo from h3), gl_lo (show ((s, t') : ℝ × ℝ) ∈ lo from h4), ← neg_sub, neg_sq, abs_sub_comm]
      exact mixed s hs t' ht' t ht h4 (not_le.1 h3)
    · rw [gl_hi (show ((s, t) : ℝ × ℝ) ∉ lo from h3), gl_hi (show ((s, t') : ℝ × ℝ) ∉ lo from h4)]
      have := h2.hol s hs _ (fl ht) _ (fl ht')
      rw [show Real.pi - t - (Real.pi - t') = -(t - t') by ring, abs_neg] at this
      exact this.trans (by linarith)
  · rw [gl_lo (show p ∈ lo from by change p.2 ≤ Real.pi / 2; linarith [hp.2.2])]
    exact (h1.c0 p hp).trans (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (mul_nonneg hp.1.1.le hp.2.1.le) _))
  · rw [gl_hi (show ((p.1, Real.pi - p.2) : ℝ × ℝ) ∉ lo from not_le.2 (show Real.pi / 2 < Real.pi - p.2 by linarith [hp.2.2])), Corner.flip, sub_sub_cancel]
    exact (h2.c0 p hp).trans (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (mul_nonneg hp.1.1.le hp.2.1.le) _))

theorem slice_int {u : ℝ × ℝ → ℝ} (hu : MemLp u 2 (volume.restrict strip)) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), IntegrableOn (fun t => u (s, t)) (Ioo 0 Real.pi) := by
  rw [LeftMean.strip_prod] at hu
  filter_upwards [hu.integrable_sq.prod_right_ae, hu.aestronglyMeasurable.prodMk_left] with s a1 a2
  exact ((memLp_two_iff_integrable_sq a2).2 a1).integrable one_le_two

variable {m n : ℕ}

/-- **From the kernel to the pairs.** -/
theorem to_sol (x : Xs m n) (hx : x.snd + kq x = 0) : Sol m (2 * n) (gl (p1 x) (p2 x)) (LeftMean.jm (hq x)) := by
  have hpi := Real.pi_pos
  set P := gl (p1 x) (p2 x) with hP
  set g : H := LeftMean.jm (hq x) with hg
  set k := mix m n P g with hk
  have hf : ∀ᵐ p ∂volume.restrict strip, x.snd p = g p - dq x p := by
    rw [kq] at hx
    have h1 : x.snd = g - (dq_memLp x).toLp _ := by rw [← sub_eq_zero, ← hx]; abel
    filter_upwards [Lp.coeFn_sub g ((dq_memLp x).toLp _), (dq_memLp x).coeFn_toLp] with p a1 a2
    rw [h1, a1, Pi.sub_apply, a2]
  have hvi : IntegrableOn (vq x) strip := by
    obtain ⟨c, hc⟩ := vq_ae x
    exact Integrable.mono' ((prod_int (af_int (θ := 3 / 8) (by norm_num)) (bf_int (θ := 7 / 8) (by norm_num))).const_mul c) (vq_aesm x) hc
  have hki : ∀ S, 0 ≤ S → IntegrableOn k (box S Real.pi) := fun S _ => by
    have h1 := ((Lp.memLp g).mono_measure (restrict_box_le S)).integrable one_le_two
    exact ((h1.sub (Integrable.mono_measure hvi (restrict_box_le S))).div_const 2).congr (.of_forall fun p => rfl)
  -- the mean of `k` vanishes
  have hmean : ∀ s, 0 ≤ s → ∫ p in box s Real.pi, k p = 0 := fun s hs => by
    have h1 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), mn k s = 0 := by
      filter_upwards [slice_int (Lp.memLp g), vq_slice x, hq_ae x, mn_congr (LeftMean.jm_ae (hq x))] with s a1 a2 a3 a4
      have h9 : mn k s = 1 / 2 * (mn g s - mn (vq x) s) := by
        rw [mn, mn, mn, ← integral_sub a1 a2, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [hk, mix, vq]; ring
      rw [h9, hg, a4, mn_fst fun s => hq x s / √Real.pi, a3]
      have : √Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
      field_simp; rw [Real.sq_sqrt hpi.le]; ring
    rw [box, Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hki s hs)]
    refine (setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioi).1 h1 |>.mono fun x hx hx' => ?_)).trans (integral_zero _ _)
    rw [integral_Ioc_eq_integral_Ioo]; exact hx hx'.1
  have hlow : ∀ p ∈ closedStrip, p.2 ≤ Real.pi / 2 → p1 x p = dprim k p := fun p hp hl => by
    have h1 := (p1_sol x).1.eq p.1 p.2 hp.1 hp.2
    rw [hf1] at h1
    refine h1.trans (integral_congr_ae ?_)
    filter_upwards [ae_box hf (s := p.1) hp.2.2, ae_box (ri_ae x.snd) (s := p.1) hp.2.2, ae_restrict_mem (measurableSet_box _ _)] with q a1 a2 a3
    have hq : q ∈ lo := a3.2.2.trans hl
    rw [mix, a2, indicator_of_mem hq, a1, dq, gd_lo hq, hk, mix, hP, gl_lo hq]; ring
  have hupp : ∀ p ∈ closedStrip, p.2 ≤ Real.pi / 2 → p2 x p = dprim k (Corner.flip p) := fun p hp hl => by
    have h1 := (p2_sol x).1.eq p.1 p.2 hp.1 hp.2
    rw [hf1] at h1
    have h2 : p2 x p = ∫ q in box p.1 p.2, -k (Corner.flip q) := by
      refine h1.trans (integral_congr_ae ?_)
      filter_upwards [ae_box (measurePreserving_flip.quasiMeasurePreserving.ae hf) (s := p.1) hp.2.2, ae_box (rj_ae x.snd) (s := p.1) hp.2.2,
        ae_box ae_lt (s := p.1) hp.2.2, ae_restrict_mem (measurableSet_box _ _)] with q a1 a2 a3 a4
      have hq : q ∈ lo := a4.2.2.trans hl
      have hq' : Corner.flip q ∉ lo := fun h => a3 (le_antisymm hq (by have : Real.pi - q.2 ≤ Real.pi / 2 := h; linarith))
      rw [mix, a2, indicator_of_mem hq, a1, dq, gd_hi hq', hk, mix, hP, gl_hi hq', Corner.flip_flip, pot_flip n m (Corner.flip q)]
      simp only [Corner.flip, sub_sub_cancel]; ring
    rw [h2, integral_neg, (flip_box hp.2 (hki p.1 hp.1)).2, hmean p.1 hp.1, dprim, Corner.flip]; ring
  have hall : ∀ p ∈ closedStrip, P p = dprim k p := fun p hp => by
    by_cases hl : p ∈ lo
    · rw [hP, gl_lo hl]; exact hlow p hp hl
    · rw [hP, gl_hi hl, hupp _ (flip_mem hp) (flip_lo hl), Corner.flip_flip]
  obtain ⟨B₁, hB1, b1⟩ := sol_sqrt (Or.inr rfl) (p1_sol x)
  obtain ⟨B₂, hB2, b2⟩ := sol_sqrt (Or.inr rfl) (p2_sol x)
  have hb : ∀ p ∈ closedStrip, |P p| ≤ (B₁ + B₂) * √p.1 := fun p hp => by
    have := Real.sqrt_nonneg p.1
    by_cases hl : p ∈ lo
    · rw [hP, gl_lo hl]; exact (b1 p hp).trans (by nlinarith)
    · rw [hP, gl_hi hl]; exact (b2 _ (flip_mem hp)).trans (by simp only [Corner.flip]; nlinarith)
  obtain ⟨-, E₁, he1⟩ := p1_sol x
  obtain ⟨-, E₂, he2⟩ := p2_sol x
  have n1 := (he1 2 le_rfl).nn
  have n2 := (he2 2 le_rfl).nn
  refine ⟨?_, 2 * (E₁ + E₂), fun S hS => est_gl (Est.mono (he1 S hS) (by linarith)) (Est.mono (he2 S hS) (by linarith)) fun s hs => ?_⟩
  · rw [hf2]
    refine ⟨Lp.memLp g, (dprim_cont hki).congr hall, fun t ht => ?_, fun s hs => ?_, fun _ s hs => ?_, cor_of (by positivity) fun p hp _ => hb p hp,
      fun s t hs ht => (hki s hs).mono_set (box_mono le_rfl ht.2), fun s t hs ht => hall (s, t) ⟨hs, ht⟩⟩
    · have := hb (0, t) ⟨mem_Ici.2 le_rfl, ht⟩
      simp only [Real.sqrt_zero, mul_zero] at this
      exact abs_nonpos_iff.1 this
    · rw [hall (s, 0) ⟨hs, le_rfl, hpi.le⟩]; simp [dprim, box]
    · rw [hall (s, Real.pi) ⟨hs, hpi.le, le_rfl⟩]; exact hmean s hs
  · have hm : ((s, Real.pi / 2) : ℝ × ℝ) ∈ closedStrip := ⟨hs.1, by positivity, by linarith⟩
    rw [hlow _ hm le_rfl, hupp _ hm le_rfl, Corner.flip, sub_half]

/-- **The range is dense.** -/
theorem dense (m n : ℕ) : DenseRange fun x : Xs m n => x.snd + kq x := by
  have hpi := Real.pi_pos
  -- functions that vanish near `s = 0` are in the range
  have key : ∀ (e : H) (δ : ℝ), 0 < δ → (∀ᵐ p ∂volume.restrict strip, p.1 ≤ δ → e p = 0) → ∃ x : Xs m n, x.snd + kq x = e := fun e δ hδ h0 => by
    set k : ℝ → ℝ := (Ioi δ).indicator fun s => (2 * √Real.pi)⁻¹ * LeftMean.tm e s with hk
    have hkm : MemLp k 2 (volume.restrict (Ioi 0)) := ((Lp.memLp _).const_mul _).indicator measurableSet_Ioi.nullMeasurableSet
    have hk0 : ∀ s ≤ δ, k s = 0 := fun s hs => indicator_of_notMem (not_lt.2 hs) _
    have hke : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 2 * Real.pi * k s = mn e s := by
      filter_upwards [LeftMean.tm_ae e, LeftMean.ae_slices h0] with s a1 a2
      by_cases hs : s ≤ δ
      · rw [hk0 s hs, mul_zero]
        exact (((a2.mono fun t ht => ht hs) : (fun t => e (s, t)) =ᵐ[volume.restrict (Ioo 0 Real.pi)] fun _ => 0) |> integral_congr_ae).trans (integral_zero _ _) |>.symm
      · rw [show k s = (2 * √Real.pi)⁻¹ * LeftMean.tm e s from indicator_of_mem (show s ∈ Ioi δ from not_le.1 hs) _, a1, mn]
        have : √Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
        field_simp; rw [Real.sq_sqrt hpi.le]
    have hG : MemLp (fun p => e p - V m n p * (pr k p.1 * th p.2)) 2 (volume.restrict strip) :=
      (Lp.memLp e).sub (psi_memLp m n hkm hδ hk0 th_meas fun t ht => th_bd ht)
    obtain ⟨F, h, hh, -, hD, hGr⟩ := LeftDense.solve_closed m n hδ hG (by
      filter_upwards [h0] with p a1 hp
      rw [a1 hp, show pr k p.1 = 0 from setIntegral_eq_zero_of_forall_eq_zero fun x hx => hk0 x (hx.2.trans hp)]; ring)
    have hS : Sol m (2 * n) F (fun p => e p - V m n p * (pr k p.1 * th p.2) - h p.1) := by
      refine sol_of_gr (Or.inl (ev2 n)) ?_ (by rw [hf2]; exact hGr)
      rw [hf2]
      exact ⟨hD.1, hD.2, hD.3, hD.4, fun _ => hD.5 trivial, hD.6, hD.7, hD.8⟩
    obtain ⟨x, h1, h2⟩ := back hS hkm hδ hk0
    refine ⟨x, ?_⟩
    have e1 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), mn (vq x) s = Real.pi * (2 * k s - h s) := by
      have hψ := psi_memLp m n hkm hδ hk0 th_meas fun t ht => th_bd ht
      have c1 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), mn (vq x) s = mn (fun p => V m ((2 * n : ℕ) / 2) p * F p + V m n p * (pr k p.1 * th p.2)) s :=
        mn_congr ((ae_restrict_mem measurableSet_strip).mono fun p hp => by rw [vq, h1 p (strip_subset_closedStrip hp), hf2]; ring)
      filter_upwards [c1, mn_img (ev2 n) hS, hke, slice_int (Lp.memLp e), slice_int hψ, slice_int (fst_strip hh), vq_slice x, ae_restrict_mem measurableSet_Ioi] with s a1 a2 a3 a4 a5 a6 a7 hs
      have i1 : IntegrableOn (fun t => V m ((2 * n : ℕ) / 2) (s, t) * F (s, t)) (Ioo 0 Real.pi) := by
        refine (a7.sub a5).congr ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
        simp only [Pi.sub_apply, vq]; rw [h1 (s, t) (strip_subset_closedStrip ⟨hs, ht⟩), hf2]; ring
      have c2 : mn (fun p => V m ((2 * n : ℕ) / 2) p * F p + V m n p * (pr k p.1 * th p.2)) s =
          mn (fun p => V m ((2 * n : ℕ) / 2) p * F p) s + mn (fun p => V m n p * (pr k p.1 * th p.2)) s := integral_add i1 a5
      have c3 : mn (fun p => e p - V m n p * (pr k p.1 * th p.2) - h p.1) s = mn e s - mn (fun p => V m n p * (pr k p.1 * th p.2)) s - Real.pi * h s := by
        rw [← mn_fst h]
        have q1 : mn e s - mn (fun p => V m n p * (pr k p.1 * th p.2)) s = mn (fun p => e p - V m n p * (pr k p.1 * th p.2)) s := (integral_sub a4 a5).symm
        rw [q1]; exact integral_sub (a4.sub a5) a6
      rw [a1, c2, ← a2, c3, ← a3]; ring
    refine Lp.ext ?_
    have e2 : ∀ᵐ p ∂volume.restrict strip, LeftMean.jm (hq x) p = 2 * k p.1 - h p.1 := by
      have e3 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), hq x s / √Real.pi = 2 * k s - h s := by
        filter_upwards [hq_ae x, e1] with s a1 a2
        rw [a1, a2]
        have : √Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
        field_simp; rw [Real.sq_sqrt hpi.le]
      have e4 : ∀ᵐ p ∂volume.restrict strip, hq x p.1 / √Real.pi = 2 * k p.1 - h p.1 := by
        rw [LeftMean.strip_prod]; exact Measure.quasiMeasurePreserving_fst.ae e3
      filter_upwards [LeftMean.jm_ae (hq x), e4] with p a1 a2
      rw [a1, a2]
    filter_upwards [h2, e2, Lp.coeFn_add x.snd (kq x), Lp.coeFn_sub ((dq_memLp x).toLp _) (LeftMean.jm (hq x)), (dq_memLp x).coeFn_toLp] with p a1 a2 a3 a4 a5
    rw [a3, Pi.add_apply, kq, a4, Pi.sub_apply, a5, a2]; linarith
  -- such functions are dense
  intro e
  rw [mem_closure_iff_seq_limit]
  have hm : ∀ k : ℕ, MemLp ({p : ℝ × ℝ | 1 / ((k : ℝ) + 1) < p.1}.indicator e) 2 (volume.restrict strip) := fun k =>
    (Lp.memLp e).indicator (measurableSet_lt measurable_const measurable_fst).nullMeasurableSet
  obtain ⟨h₀, hl⟩ := l2_dct (μ := volume.restrict strip) (f₀ := e) hm (Lp.memLp e).norm (fun k => .of_forall fun p => by rw [← Real.norm_eq_abs]; exact norm_indicator_le_norm_self _ _)
    ((ae_restrict_mem measurableSet_strip).mono fun p hp => by
      have : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < p.1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hp.1)
      exact tendsto_const_nhds.congr' (this.mono fun k hk => (indicator_of_mem (s := {p : ℝ × ℝ | 1 / ((k : ℝ) + 1) < p.1}) hk _).symm))
  rw [Lp.toLp_coeFn] at hl
  refine ⟨fun k => (hm k).toLp _, fun k => ?_, hl⟩
  obtain ⟨x, hx⟩ := key ((hm k).toLp _) (1 / ((k : ℝ) + 1)) (by positivity) (by
    filter_upwards [(hm k).coeFn_toLp] with p a1 hp
    rw [a1]; exact indicator_of_notMem (s := {p : ℝ × ℝ | 1 / ((k : ℝ) + 1) < p.1}) (not_lt.2 hp) _)
  exact ⟨x, hx⟩

end PrescribedMean.LeftKer
