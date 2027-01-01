/-
The left end, part 18: a solution on the lower half `t ≤ π/2` of the strip extends to a pair for a free wall with an image that vanishes above `π/2`.
-/
import PrescribedMean.LeftSeq

namespace PrescribedMean.LeftExt

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit LeftHom LeftNorm LeftSeq

/-- The lower half. -/
def lo : Set (ℝ × ℝ) := {p | p.2 ≤ Real.pi / 2}

theorem lo_meas : MeasurableSet lo := measurableSet_le measurable_snd measurable_const

theorem pot_flip (m n : ℝ) (p : ℝ × ℝ) : V n m p = -V m n (p.1, Real.pi - p.2) := FreeEnd.LeftEnd.potential_flip m n p

/-- The difference of two potentials in the lower half. -/
theorem pot_low (m n : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) (h : p.2 ≤ Real.pi / 2) : |V m n p - V m (1 / 2) p| ≤ |4 * n ^ 2 - 1| * Real.exp (-p.1) := by
  have hs : 0 ≤ p.1 := hp.1
  have hY : 0 ≤ Real.cos p.2 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hp.2.1, Real.pi_pos], h⟩
  have hX := Real.cosh_pos p.1
  have hS : 0 ≤ Real.sinh p.1 := Real.sinh_nonneg_iff.2 hs
  have hSX : Real.sinh p.1 ≤ Real.cosh p.1 := (Real.sinh_lt_cosh _).le
  have ht0 := Real.sin_nonneg_of_mem_Icc hp.2
  have ht1 := Real.sin_le_one p.2
  have e : V m n p - V m (1 / 2) p = (4 * n ^ 2 - 1) * (Real.sinh p.1 * Real.sin p.2 / 2 / (Real.cosh p.1 + Real.cos p.2) ^ 2) := by
    simp only [V, potential]; ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h1 : Real.exp (-p.1) * (2 * Real.cosh p.1) = 1 + Real.exp (-p.1) ^ 2 := by
    rw [Real.cosh_eq, pow_two]; have : Real.exp (-p.1) * Real.exp p.1 = 1 := by rw [← Real.exp_add]; simp
    linear_combination this
  have h2 : 1 ≤ 2 * (Real.exp (-p.1) * Real.cosh p.1) := by nlinarith [sq_nonneg (Real.exp (-p.1))]
  have h3 : Real.sinh p.1 * Real.sin p.2 ≤ Real.cosh p.1 := (mul_le_of_le_one_right hS ht1).trans hSX
  have h4 : Real.cosh p.1 ^ 2 ≤ (Real.cosh p.1 + Real.cos p.2) ^ 2 := pow_le_pow_left₀ hX.le (by linarith) 2
  calc _ ≤ Real.cosh p.1 / 2 := by linarith
    _ ≤ Real.exp (-p.1) * Real.cosh p.1 ^ 2 := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

theorem pot_free (m : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) (h : Real.pi / 2 ≤ p.2) : |V m (1 / 2) p| ≤ |4 * m ^ 2 - 1| * Real.exp (-p.1) := by
  have h1 := pot_low (1 / 2) m (p := (p.1, Real.pi - p.2)) ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩ (by simp only; linarith)
  have h2 : V (1 / 2) (1 / 2) (p.1, Real.pi - p.2) = 0 := by simp only [V, potential]; ring
  rw [h2, sub_zero] at h1
  rw [pot_flip (1 / 2) m p, abs_neg]; exact h1

theorem af_strip {θ : ℝ} (h : θ < 1 / 2) : MemLp (fun p : ℝ × ℝ => af θ p.1) 2 (volume.restrict strip) := by
  refine (memLp_two_iff_integrable_sq ((af_meas θ).comp measurable_fst).aestronglyMeasurable).2 ?_
  have h1 := prod_int (f := fun s => af θ s ^ 2) (g := fun _ => 1) (af_sq h).integrable_sq (integrableOn_const (by simp))
  refine Integrable.congr h1 (.of_forall fun p => ?_)
  simp only [mul_one, Function.comp_apply]

theorem exp_growth {s : ℝ} (_ : 0 ≤ s) : Real.exp (-s) * (1 + s) ≤ 2 * af (3 / 8) s := by
  have h1 := af_far (3 / 8) s
  have h2 : Real.exp (-s) = Real.exp (-(1 / 2) * s) * Real.exp (-(1 / 2) * s) := by rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.add_one_le_exp (1 / 2 * s)
  have h4 : Real.exp (-(1 / 2) * s) * Real.exp (1 / 2 * s) = 1 := by rw [← Real.exp_add]; simp
  have h5 := Real.exp_pos (-(1 / 2) * s)
  have h6 : Real.exp (-(1 / 2) * s) * (1 + s) ≤ 2 := by nlinarith
  rw [h2, mul_assoc]; nlinarith

/-- Functions with exponential decay are in `L²`. -/
theorem memLp_exp {u : ℝ × ℝ → ℝ} (hu : AEStronglyMeasurable u (volume.restrict strip)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ p ∂volume.restrict strip, |u p| ≤ c * (Real.exp (-p.1) * (1 + p.1))) : MemLp u 2 (volume.restrict strip) := by
  refine ((af_strip (θ := 3 / 8) (by norm_num)).const_mul (c * 2)).mono hu ?_
  filter_upwards [hb, ae_restrict_mem measurableSet_strip] with p a1 a2
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine a1.trans (le_trans ?_ (le_abs_self _))
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (exp_growth (le_of_lt (show 0 < p.1 from a2.1))) hc

theorem dprim_le {u : ℝ × ℝ → ℝ} (hu : MemLp u 2 (volume.restrict strip)) : ∃ C, 0 ≤ C ∧ ∀ p ∈ closedStrip, |dprim u p| ≤ C * √p.1 := by
  refine ⟨√(Real.pi * ∫ p in strip, u p ^ 2), Real.sqrt_nonneg _, fun p hp => ?_⟩
  have hle : volume.restrict (box p.1 p.2) ≤ volume.restrict strip := (Measure.restrict_mono (box_mono le_rfl hp.2.2) le_rfl).trans (restrict_box_le p.1)
  have hfin : IsFiniteMeasure (volume.restrict (box p.1 p.2)) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_box_lt_top _ _⟩
  have hc := FreeEnd.Lower.Right.cs_mul (μ := volume.restrict (box p.1 p.2)) (memLp_const (1 : ℝ)) (hu.mono_measure hle)
  simp only [one_mul, one_pow] at hc
  have v1 : volume.real (box p.1 p.2) = p.1 * p.2 := by
    rw [box, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
      sub_zero, sub_zero, ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal hp.2.1]
  rw [integral_const, measureReal_restrict_apply_univ, v1, smul_eq_mul, mul_one] at hc
  have hi : 0 ≤ ∫ p in strip, u p ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hs : 0 ≤ p.1 := hp.1
  rw [← Real.sqrt_mul (mul_nonneg Real.pi_pos.le hi)]
  refine Real.abs_le_sqrt (hc.trans ?_)
  have h3 := integral_mono_measure hle (.of_forall fun p => sq_nonneg (u p)) hu.integrable_sq
  calc _ ≤ p.1 * p.2 * ∫ p in strip, u p ^ 2 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hs hp.2.1)
    _ ≤ p.1 * Real.pi * ∫ p in strip, u p ^ 2 := by have := hp.2.2; gcongr
    _ = _ := by ring

theorem gr_congr {k k' : ℝ × ℝ → ℝ} (hk : ∀ S, 0 ≤ S → IntegrableOn k (box S Real.pi)) (h : Gr k) (e : k =ᵐ[volume.restrict strip] k') : Gr k' := by
  have hk' : ∀ S, 0 ≤ S → IntegrableOn k' (box S Real.pi) := fun S hS => (hk S hS).congr (ae_box e le_rfl)
  have h1 : Gr fun p => k' p - k p := LeftDense.gr_of_memLp (u := fun _ => 0) MemLp.zero (e.mono fun p hp => by simp only [hp, sub_self])
  have h2 := LeftSol.Gr.add hk (fun S hS => (hk' S hS).sub (hk S hS)) h h1
  have e2 : (fun p => k p + (k' p - k p)) = k' := by funext p; ring
  rwa [← e2]

/-- **The extension.** -/
theorem ext (m : ℕ) {P G : ℝ × ℝ → ℝ} (hG : MemLp G 2 (volume.restrict strip)) (hc : ContinuousOn P closedStrip) (hz : ∀ s, 0 ≤ s → P (s, 0) = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p ∈ closedStrip, |P p| ≤ B * √p.1)
    (hi : ∀ S, 0 ≤ S → IntegrableOn (lo.indicator (mix m (1 / 2) P G)) (box S Real.pi))
    (he : ∀ s t, 0 ≤ s → t ∈ Icc 0 (Real.pi / 2) → P (s, t) = dprim (mix m (1 / 2) P G) (s, t)) (hg : Gr (lo.indicator (mix m (1 / 2) P G))) :
    ∃ F, Sol m 1 F (lo.indicator G) ∧ ∀ p ∈ closedStrip, p.2 ≤ Real.pi / 2 → F p = P p := by
  have hpi := Real.pi_pos
  have hcl : ∀ p ∈ closedStrip, (p.1, min p.2 (Real.pi / 2)) ∈ closedStrip := fun p hp => ⟨hp.1, le_min hp.2.1 (by positivity), (min_le_left _ _).trans hp.2.2⟩
  set A : ℝ × ℝ → ℝ := loᶜ.indicator fun p => V m (1 / 2) p / 2 with hA
  have hAm : Measurable A := ((measurable_potential _ _ _ _).div_const 2).indicator lo_meas.compl
  have hAb : ∀ p ∈ strip, |A p| ≤ |4 * (m : ℝ) ^ 2 - 1| * Real.exp (-p.1) := fun p hp => by
    by_cases h : p ∈ lo
    · rw [hA, indicator_of_notMem (by simpa using h), abs_zero]; positivity
    · rw [hA, indicator_of_mem (by simpa using h), abs_div, abs_two]
      have := pot_free (m : ℝ) (strip_subset_closedStrip hp) (not_le.1 h).le
      have := abs_nonneg (V m (1 / 2) p)
      linarith
  have hPm : AEStronglyMeasurable (fun p : ℝ × ℝ => P (p.1, Real.pi / 2)) (volume.restrict strip) :=
    cont_aesm (hc.comp (by fun_prop) fun p hp => ⟨hp.1, by positivity, by linarith⟩)
  obtain ⟨u, hu, hue⟩ := LeftVolt.volt_free (g := fun p => -(A p * P (p.1, Real.pi / 2))) hAm (abs_nonneg _) hAb (by
    refine memLp_exp (c := |4 * (m : ℝ) ^ 2 - 1| * B) (hAm.aestronglyMeasurable.mul hPm).neg (by positivity) ?_
    filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
    have h1 := hb (p.1, Real.pi / 2) ⟨le_of_lt (show 0 < p.1 from hp.1), by positivity, by linarith⟩
    have hs : 0 < p.1 := hp.1
    have h2 : √p.1 ≤ 1 + p.1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    rw [abs_neg, abs_mul]
    calc _ ≤ (|4 * (m : ℝ) ^ 2 - 1| * Real.exp (-p.1)) * (B * (1 + p.1)) :=
          mul_le_mul (hAb p hp) (h1.trans (mul_le_mul_of_nonneg_left h2 hB)) (abs_nonneg _) (by positivity)
      _ = _ := by ring)
  have hu0 : ∀ᵐ p ∂volume.restrict strip, p ∈ lo → u p = 0 := by
    filter_upwards [hue] with p a1 a2
    rw [a1, hA, indicator_of_notMem (by simpa using a2)]; ring
  have hd0 : ∀ p ∈ closedStrip, p.2 ≤ Real.pi / 2 → dprim u p = 0 := fun p hp h => by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_box hu0 (s := p.1) hp.2.2, ae_restrict_mem (measurableSet_box _ _)] with q a1 a2 using a1 (a2.2.2.trans h)
  have hui : ∀ S, 0 ≤ S → IntegrableOn u (box S Real.pi) := fun S _ => (hu.mono_measure (restrict_box_le S)).integrable one_le_two
  set κ : ℝ × ℝ → ℝ := fun p => lo.indicator (mix m (1 / 2) P G) p + u p with hκ
  have hκi : ∀ S, 0 ≤ S → IntegrableOn κ (box S Real.pi) := fun S hS => (hi S hS).add (hui S hS)
  set F : ℝ × ℝ → ℝ := fun p => P (p.1, min p.2 (Real.pi / 2)) + dprim u p with hF
  have hFκ : ∀ p ∈ closedStrip, F p = dprim κ p := fun p hp => by
    rw [hκ, dprim_add (hi p.1 hp.1) (hui p.1 hp.1) le_rfl hp.2.2, hF]
    simp only
    rw [he p.1 _ hp.1 ⟨le_min hp.2.1 (by positivity), min_le_right _ _⟩, show dprim (lo.indicator (mix m (1 / 2) P G)) p = ∫ q in box p.1 p.2, lo.indicator (mix m (1 / 2) P G) q from rfl,
      setIntegral_indicator lo_meas, dprim]
    congr 3
    ext q
    simp only [box, lo, mem_inter_iff, mem_prod, mem_Ioc, mem_ofPred_eq, le_min_iff]; tauto
  have hFl : ∀ p ∈ closedStrip, p.2 ≤ Real.pi / 2 → F p = P p := fun p hp h => by
    rw [hF]; simp only; rw [min_eq_left h, hd0 p hp h, add_zero]
  have hmx : κ =ᵐ[volume.restrict strip] mix m (1 / 2) F (lo.indicator G) := by
    filter_upwards [hue, hu0, ae_restrict_mem measurableSet_strip] with p a1 a2 a3
    by_cases h : p ∈ lo
    · rw [hκ]; simp only; rw [a2 h, indicator_of_mem h, mix, mix, indicator_of_mem h, hFl p (strip_subset_closedStrip a3) h, add_zero]
    · have h' : Real.pi / 2 ≤ p.2 := (not_le.1 h).le
      rw [hκ]; simp only; rw [indicator_of_notMem h, mix, indicator_of_notMem h, a1, hA, indicator_of_mem (by simpa using h), hF]
      simp only; rw [min_eq_right h']; ring
  have hG' : MemLp (lo.indicator G) 2 (volume.restrict strip) := hG.indicator lo_meas.nullMeasurableSet
  obtain ⟨C, hC, hdb⟩ := dprim_le hu
  have hcor : Cor F := cor_of (B := B + C) (by positivity) fun p hp _ => by
    rw [hF, add_mul]; exact (abs_add_le _ _).trans (add_le_add (hb _ (hcl p hp)) (hdb p hp))
  have hD : Dom m (1 / 2) False F (lo.indicator G) := by
    refine ⟨hG', ?_, fun t ht => ?_, fun s hs => ?_, fun h => h.elim, hcor, fun s t hs ht => ?_, fun s t hs ht => ?_⟩
    · exact (hc.comp (by fun_prop) hcl).add (dprim_cont hui)
    · have := hb _ (hcl (0, t) ⟨mem_Ici.2 le_rfl, ht⟩)
      simp only [Real.sqrt_zero, mul_zero] at this
      rw [hF]; simp only; rw [abs_nonpos_iff.1 this, zero_add]; simp [dprim, box]
    · rw [hFl (s, 0) ⟨hs, le_rfl, hpi.le⟩ (by positivity)]; exact hz s hs
    · exact ((hκi s hs).mono_set (box_mono le_rfl ht.2)).congr (ae_box hmx ht.2)
    · rw [hFκ (s, t) ⟨hs, ht⟩]; exact dprim_congr (ae_box hmx ht.2) le_rfl le_rfl
  have hGr := gr_congr hκi (LeftSol.Gr.add hi hui hg (LeftDense.gr_of_memLp hu .rfl)) hmx
  have e1 : (((1 : ℕ) : ℝ) / 2) = 1 / 2 := by norm_num
  have e2 : Even 1 ↔ False := by decide
  refine ⟨F, sol_of_gr (Or.inr rfl) ?_ (by rw [e1]; exact hGr), hFl⟩
  rw [e1]
  exact ⟨hD.1, hD.2, hD.3, hD.4, fun h => (e2.1 h).elim, hD.6, hD.7, hD.8⟩

end PrescribedMean.LeftExt
