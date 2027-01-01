/-
The left end, part 38: the estimate of part 37 on the quadrant, for all functions of the weighted space.
-/
import PrescribedMean.LeftSharp
import HalfStrip.CornerDense

namespace PrescribedMean.LeftSharpQuad

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner LeftSharp
open scoped ENNReal

variable {m : ℕ} {L δ : ℝ}

/-- The weight of the mean on the quadrant. -/
noncomputable def oq (L : ℝ) (p : ℝ × ℝ) : ℝ := if p.1 < Real.exp (-L) then cw p / p.1 else 0

theorem oq_meas (L : ℝ) : Measurable (oq L) :=
  Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (measurable_cw.div measurable_fst) measurable_const

theorem oq_nonneg {p : ℝ × ℝ} (hp : p ∈ quad) : 0 ≤ oq L p := by
  have h1 : 0 < p.1 := hp.1
  have h2 : 0 < p.2 := hp.2
  unfold oq; split_ifs
  · exact div_nonneg (cw_nonneg h1.le h2.le) h1.le
  · exact le_rfl

theorem oq_pt (L y x : ℝ) : Real.exp (-y) / 2 * oq L (pt y x) = om L y x / 8 := by
  have e : (pt y x).1 = Real.exp (-(y + x) / 2) := rfl
  have hiff : (pt y x).1 < Real.exp (-L) ↔ 2 * L < y + x := by rw [e, Real.exp_lt_exp]; constructor <;> intro h <;> linarith
  unfold oq om
  by_cases h : 2 * L < y + x
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    have h1 := pt_cw y x
    have h2 : (pt y x).1 * Real.exp ((y + x) / 2) = 1 := by rw [e, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h3 : (pt y x).1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h2; exact zero_ne_one h2
    have h4 : 1 / (pt y x).1 = Real.exp ((y + x) / 2) := by rw [eq_comm, eq_div_iff h3, mul_comm]; exact h2
    calc _ = Real.exp (-y) * cw (pt y x) * (1 / (pt y x).1) / 2 := by ring
      _ = _ := by rw [h1, h4]; ring
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]; ring

theorem par_lt (h : Par L δ) : (5 / 16 : ℝ) ≤ (1 - δ) / 2 ∧ (1 - δ) / 2 < 1 / 2 := ⟨by linarith [h.d1], by linarith [h.d0]⟩

/-- The weight in the variable `s t`. -/
noncomputable def ww (L δ : ℝ) : ℝ → ℝ := wt (ep L) (5 / 16) ((1 - δ) / 2)

theorem ww_isWt (h : Par L δ) : Wt2 (5 / 16) (ww L δ) := wt_isWt2 (ep_pos L).le (by norm_num) (par_lt h).1 (par_lt h).2

theorem smooth_est (h : Par L δ) {f G : ℝ × ℝ → ℝ} (H : IsW m f G) :
    ∫⁻ p in quad, ENNReal.ofReal (oq L p * G p ^ 2) ≤ ENNReal.ofReal (sC m δ * Real.exp (-L)) *
      ∫⁻ p in quad, ENNReal.ofReal (den (ww L δ) p * (f p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * G p)) ^ 2) := by
  obtain ⟨mh, mG, c, M, _, _, _, _, _, H⟩ := H
  obtain ⟨u, hu⟩ := exists_bound_data m
  obtain ⟨W', hW⟩ := isWeight_wt (ε := ep L) (ep_pos L) (by norm_num : (0 : ℝ) < 5 / 16) (par_lt h).1
  change IsWeight _ _ _ (Wt L δ) W' at hW
  obtain ⟨-, i2, -⟩ := H.apriori hu hW (par_lt h).2
  have md := (ww_isWt h).meas_den
  have mq := oq_meas L
  have hC := sC_nonneg (m := m) h.d0
  have key := wave_est h hu H
  set q : ℝ × ℝ → ℝ := fun p => f p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * G p) with hq
  have mqq : Measurable q := mh.sub ((measurable_cw.mul mG).const_mul _)
  have e1 : ∫⁻ p in quad, ENNReal.ofReal (oq L p * G p ^ 2) = ENNReal.ofReal (1 / 8) * ∫⁻ y, ∫⁻ x, ENNReal.ofReal (om L y x * G (pt y x) ^ 2) := by
    rw [lintegral_quad (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← mul_assoc, oq_pt]; ring
  have e2 : ∫⁻ p in quad, ENNReal.ofReal (den (ww L δ) p * q p ^ 2) =
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (∫ y, Wt L δ y * ∫ x, (Real.exp (-y) * q (pt y x)) * (Real.exp (-y) * q (pt y x))) := by
    rw [← lintegral_slice H.sk hW.pos i2, lintegral_quad (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [den, pt_mul, LeftSharp.Wt, ww]; ring
  rw [e1, e2]
  refine (mul_le_mul_of_nonneg_left key bot_le).trans ?_
  have hB0 : 0 ≤ ∫ y, Wt L δ y * ∫ x, (Real.exp (-y) * q (pt y x)) * (Real.exp (-y) * q (pt y x)) :=
    integral_nonneg fun y => mul_nonneg (hW.pos y).le (integral_nonneg fun x => mul_self_nonneg _)
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_nonneg (mul_nonneg hC (Real.exp_pos (-L)).le) hB0
  change 1 / 8 * (sC m δ * Real.exp (-L) * ∫ y, Wt L δ y * ∫ x, (Real.exp (-y) * q (pt y x)) * (Real.exp (-y) * q (pt y x))) ≤ _
  linarith

/-- **The estimate on the quadrant.** -/
theorem quad_est (hL : Par L δ) {h : ℝ × ℝ → ℝ} (hm : AEStronglyMeasurable h (volume.restrict quad))
    (hh : ∫⁻ p in quad, ENNReal.ofReal (den (ww L δ) p * h p ^ 2) < ⊤) :
    ∫⁻ p in quad, ENNReal.ofReal (oq L p * dprim h p ^ 2) ≤ ENNReal.ofReal (sC m δ * Real.exp (-L)) *
      ∫⁻ p in quad, ENNReal.ofReal (den (ww L δ) p * (h p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * dprim h p)) ^ 2) := by
  have hw := ww_isWt hL
  set w := ww L δ with hwd
  set κ : ℝ := 4 * (m : ℝ) ^ 2 - 1 with hκ
  set C := sC m δ * Real.exp (-L) with hCd
  have hC : 0 ≤ C := mul_nonneg (sC_nonneg hL.d0) (Real.exp_pos _).le
  obtain ⟨A, hA⟩ := hw.exists_op
  set P : Submodule ℝ (Lp ℝ 2 (nu w)) :=
    Submodule.span ℝ (range fun x : ℕ × ℝ × ℝ => (hw.memLp_bump x.1 x.2.1 x.2.2).toLp _) with hP
  have hrep : ∀ u : Lp ℝ 2 (nu w), (u - κ • A u : Lp ℝ 2 (nu w)) =ᵐ[nu w] fun p => u p - κ * (cw p * dprim u p) := fun u => by
    filter_upwards [Lp.coeFn_sub u (κ • A u), Lp.coeFn_smul κ (A u), hA u] with p a1 a2 a3
    rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, smul_eq_mul]
  have hio : ∀ (u : Lp ℝ 2 (nu w)) S T, IntegrableOn u (box S T) := fun u S T => hw.integrableOn (Lp.memLp u) S T
  have hspan : ∀ u ∈ P, ∃ h G, IsW m h G ∧ (∀ᵐ p ∂nu w, u p = h p) ∧ ∀ p ∈ quad, dprim u p = G p := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨k, s, t⟩, rfl⟩ := hu
      have h5 := (hw.memLp_bump k s t).coeFn_toLp
      exact ⟨_, _, isW_bump m k s t, h5, fun p hp => by rw [dprim_congr_quad (hw.ae_iff.1 h5) p, dprim_bump hp]⟩
    | zero =>
      have h5 : ∀ᵐ p ∂nu w, (0 : Lp ℝ 2 (nu w)) p = 0 * (bump 0 0 p.1 * bump 0 0 p.2) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (nu w)] with p hp
        rw [hp, zero_mul]; rfl
      exact ⟨_, _, (isW_bump m 0 0 0).smul 0, h5, fun p hp => by rw [dprim_congr_quad (hw.ae_iff.1 h5) p, dprim_const_mul, zero_mul, zero_mul]⟩
    | add u v _ _ ihu ihv =>
      obtain ⟨h, G, a1, a2, a3⟩ := ihu
      obtain ⟨h', G', b1, b2, b3⟩ := ihv
      refine ⟨_, _, a1.add b1, ?_, fun p hp => ?_⟩
      · filter_upwards [Lp.coeFn_add u v, a2, b2] with p c1 c2 c3
        rw [c1, Pi.add_apply, c2, c3]
      · rw [dprim_congr_quad (hw.ae_iff.1 (Lp.coeFn_add u v)) p, ← a3 p hp, ← b3 p hp]
        exact dprim_add (hio u p.1 p.2) (hio v p.1 p.2) le_rfl le_rfl
    | smul a u _ ihu =>
      obtain ⟨h, G, a1, a2, a3⟩ := ihu
      refine ⟨_, _, a1.smul a, ?_, fun p hp => ?_⟩
      · filter_upwards [Lp.coeFn_smul a u, a2] with p c1 c2
        rw [c1, Pi.smul_apply, c2, smul_eq_mul]
      · rw [dprim_congr_quad (hw.ae_iff.1 (Lp.coeFn_smul a u)) p, ← a3 p hp]
        exact dprim_const_mul a u p
  -- the right side as a norm
  have hR : ∀ u : Lp ℝ 2 (nu w), ∫⁻ p in quad, ENNReal.ofReal (den w p * (u p - κ * (cw p * dprim u p)) ^ 2) = ENNReal.ofReal (‖u - κ • A u‖ ^ 2) := fun u => by
    have m1 := hw.aesm (Lp.aestronglyMeasurable (u - κ • A u))
    have e1 : ∫⁻ p in quad, ENNReal.ofReal (den w p * (u - κ • A u : Lp ℝ 2 (nu w)) p ^ 2) =
        ∫⁻ p in quad, ENNReal.ofReal (den w p * (u p - κ * (cw p * dprim u p)) ^ 2) :=
      lintegral_congr_ae ((hw.ae_iff.1 (hrep u)).mono fun p hp => by simp only [hp])
    rw [← e1, ← hw.lintegral m1, ← eLpNorm_two_sq (Lp.aestronglyMeasurable _), ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hsm : ∀ u ∈ P, ∫⁻ p in quad, ENNReal.ofReal (oq L p * dprim u p ^ 2) ≤ ENNReal.ofReal C * ENNReal.ofReal (‖u - κ • A u‖ ^ 2) := fun u hu => by
    obtain ⟨f, G, a1, a2, a3⟩ := hspan u hu
    have a2 := hw.ae_iff.1 a2
    have e1 : ∫⁻ p in quad, ENNReal.ofReal (oq L p * dprim u p ^ 2) = ∫⁻ p in quad, ENNReal.ofReal (oq L p * G p ^ 2) :=
      setLIntegral_congr_fun measurableSet_quad fun p hp => by simp only [a3 p hp]
    have e2 : ∫⁻ p in quad, ENNReal.ofReal (den w p * (u p - κ * (cw p * dprim u p)) ^ 2) =
        ∫⁻ p in quad, ENNReal.ofReal (den w p * (f p - κ * (cw p * G p)) ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [a2, ae_restrict_mem measurableSet_quad] with p b1 b2
      rw [b1, a3 p b2]
    rw [← hR, e1, e2]
    exact smooth_est hL a1
  have htop : P.topologicalClosure = ⊤ := hw.top_of_bumps (Submodule.isClosed_topologicalClosure _) fun k s t =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(k, s, t), rfl⟩)
  have hall : ∀ u : Lp ℝ 2 (nu w), ∫⁻ p in quad, ENNReal.ofReal (oq L p * dprim u p ^ 2) ≤ ENNReal.ofReal C * ENNReal.ofReal (‖u - κ • A u‖ ^ 2) := fun u => by
    have hu : u ∈ closure (P : Set (Lp ℝ 2 (nu w))) := by
      rw [← Submodule.topologicalClosure_coe, htop]; exact mem_univ u
    obtain ⟨v, v1, v2⟩ := mem_closure_iff_seq_limit.1 hu
    have v3 : Tendsto (fun k => A (v k)) atTop (𝓝 (A u)) := (A.continuous.tendsto u).comp v2
    obtain ⟨ψ, hψ, v4⟩ := (tendstoInMeasure_of_tendsto_Lp v3).exists_seq_tendsto_ae
    have mdp : ∀ u : Lp ℝ 2 (nu w), AEStronglyMeasurable (dprim u) (volume.restrict quad) := fun u =>
      aesm_quad fun S T => aestronglyMeasurable_dprim (hio u S T)
    have v5 : ∀ᵐ p ∂volume.restrict quad, Tendsto (fun k => ENNReal.ofReal (oq L p * dprim (v (ψ k)) p ^ 2)) atTop (𝓝 (ENNReal.ofReal (oq L p * dprim u p ^ 2))) := by
      filter_upwards [hw.ae_iff.1 v4, hw.ae_iff.1 (hA u), ae_all_iff.2 fun k => hw.ae_iff.1 (hA (v (ψ k))), ae_restrict_mem measurableSet_quad] with p b1 b2 b3 b4
      have hc : 0 < cw p := by
        have h1 : 0 < p.1 := b4.1
        have h2 : 0 < p.2 := b4.2
        unfold cw; positivity
      have b5 : Tendsto (fun k => dprim (v (ψ k)) p) atTop (𝓝 (dprim u p)) := by
        have := b1.const_mul (cw p)⁻¹
        simp only [b2, b3, inv_mul_cancel_left₀ hc.ne'] at this
        exact this
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((b5.pow 2).const_mul _)
    have v6 : Tendsto (fun k => ENNReal.ofReal C * ENNReal.ofReal (‖v (ψ k) - κ • A (v (ψ k))‖ ^ 2)) atTop (𝓝 (ENNReal.ofReal C * ENNReal.ofReal (‖u - κ • A u‖ ^ 2))) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
      refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.pow (Tendsto.norm ?_) 2)
      exact (v2.comp hψ.tendsto_atTop).sub ((v3.comp hψ.tendsto_atTop).const_smul κ)
    have hae : ∀ k, AEMeasurable (fun p => ENNReal.ofReal (oq L p * dprim (v (ψ k)) p ^ 2)) (volume.restrict quad) := fun k =>
      ((oq_meas L).aemeasurable.mul ((mdp _).aemeasurable.pow_const 2)).ennreal_ofReal
    calc _ = ∫⁻ p in quad, liminf (fun k => ENNReal.ofReal (oq L p * dprim (v (ψ k)) p ^ 2)) atTop :=
          lintegral_congr_ae (v5.mono fun p hp => hp.liminf_eq.symm)
      _ ≤ liminf (fun k => ∫⁻ p in quad, ENNReal.ofReal (oq L p * dprim (v (ψ k)) p ^ 2)) atTop := lintegral_liminf_le' hae
      _ ≤ liminf (fun k => ENNReal.ofReal C * ENNReal.ofReal (‖v (ψ k) - κ • A (v (ψ k))‖ ^ 2)) atTop :=
          liminf_le_liminf (.of_forall fun k => hsm _ (v1 _))
      _ = _ := v6.liminf_eq
  have hLp : MemLp h 2 (nu w) := (hw.memLp_iff hm).2 hh
  have h5 := hw.ae_iff.1 hLp.coeFn_toLp
  have h6 := hall (hLp.toLp h)
  rw [← hR] at h6
  have e1 : ∫⁻ p in quad, ENNReal.ofReal (oq L p * dprim (hLp.toLp h) p ^ 2) = ∫⁻ p in quad, ENNReal.ofReal (oq L p * dprim h p ^ 2) :=
    lintegral_congr fun p => by simp only [dprim_congr_quad h5 p]
  have e2 : ∫⁻ p in quad, ENNReal.ofReal (den w p * (hLp.toLp h p - κ * (cw p * dprim (hLp.toLp h) p)) ^ 2) =
      ∫⁻ p in quad, ENNReal.ofReal (den w p * (h p - κ * (cw p * dprim h p)) ^ 2) :=
    lintegral_congr_ae (h5.mono fun p hp => by simp only [hp, dprim_congr_quad h5 p])
  rwa [e1, e2] at h6

end PrescribedMean.LeftSharpQuad
