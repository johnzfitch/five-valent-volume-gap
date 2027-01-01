/-
The left end, part 9: the class `Sol` of the pairs with the bounds `Est`. The slices of `F_t` of such a pair grow at most linearly in `s`, in the
sense of `Gr`; and `V F` is integrable up to the corners, with limits under the integral.
-/
import PrescribedMean.LeftEst
import PrescribedMean.LeftDense

namespace PrescribedMean.LeftSol

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst

theorem band_sub_box {R : ℝ} (hR : 0 < R) : band R ⊆ box (2 * R) Real.pi := fun _ hp => ⟨⟨hR.trans_le hp.1.1, hp.1.2⟩, hp.2.1, hp.2.2.le⟩

theorem Gr.add {k k' : ℝ × ℝ → ℝ} (hk : ∀ S, 0 ≤ S → IntegrableOn k (box S Real.pi)) (hk' : ∀ S, 0 ≤ S → IntegrableOn k' (box S Real.pi)) (h : Gr k)
    (h' : Gr k') : Gr fun p => k p + k' p := by
  obtain ⟨B, hB, h1⟩ := h
  obtain ⟨B', hB', h2⟩ := h'
  refine ⟨2 * (B + B'), by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have e : sprim (fun p => k p + k' p) =ᵐ[volume.restrict (band R)] fun p => sprim k p + sprim k' p :=
    ae_mono (Measure.restrict_mono (band_sub_box hR0) le_rfl) (sprim_add (hk _ (by linarith)) (hk' _ (by linarith)))
  have m1 := (h1 R hR).1
  have m2 := (h2 R hR).1
  refine ⟨(m1.add m2).ae_eq e.symm, ?_⟩
  calc ∫ p in band R, sprim (fun p => k p + k' p) p ^ 2 = ∫ p in band R, (sprim k p + sprim k' p) ^ 2 :=
        integral_congr_ae (e.mono fun p hp => by simp only [hp])
    _ ≤ ∫ p in band R, 2 * (sprim k p ^ 2 + sprim k' p ^ 2) :=
        integral_mono (m1.add m2).integrable_sq ((m1.integrable_sq.add m2.integrable_sq).const_mul 2) fun p => sq_add_le _ _
    _ = 2 * ((∫ p in band R, sprim k p ^ 2) + ∫ p in band R, sprim k' p ^ 2) := by
        rw [integral_const_mul, integral_add m1.integrable_sq m2.integrable_sq]
    _ ≤ 2 * (B * R ^ 2 + B' * R ^ 2) := by linarith [(h1 R hR).2, (h2 R hR).2]
    _ = _ := by ring

theorem gr_of_maj {k : ℝ × ℝ → ℝ} (hk : AEStronglyMeasurable k (volume.restrict strip)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ p ∂volume.restrict strip, |k p| ≤ c * (af (7 / 8) p.1 * bf (3 / 8) p.2)) : Gr k := by
  set A := ∫ s in Ioi (0 : ℝ), af (7 / 8) s with hA
  have hA0 : 0 ≤ A := integral_nonneg fun s => (af_pos _ _).le
  set B := ∫ t in Ioo 0 Real.pi, bf (3 / 8) t ^ 2
  have hB0 : 0 ≤ B := integral_nonneg fun s => sq_nonneg _
  refine ⟨(c * A) ^ 2 * B, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hsl : ∀ᵐ p ∂volume.restrict (band R), |sprim k p| ≤ c * A * bf (3 / 8) p.2 := by
    refine ae_mono (Measure.restrict_mono (band_sub_box hR0) le_rfl) ?_
    have h1 := ae_mono (restrict_box_le (2 * R)) h
    rw [restrict_box_eq] at h1
    have h2 := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
    filter_upwards [ae_snd (S := 2 * R) h2, ae_restrict_mem (measurableSet_box (2 * R) Real.pi)] with p a1 a2
    have a3 : ∀ᵐ x ∂volume.restrict (Ioc 0 p.1), ‖k (x, p.2)‖ ≤ c * (af (7 / 8) x * bf (3 / 8) p.2) :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right a2.1.2) le_rfl) a1
    have a4 : IntegrableOn (fun x => c * (af (7 / 8) x * bf (3 / 8) p.2)) (Ioi 0) := ((af_int (by norm_num)).mul_const _).const_mul _
    refine (norm_integral_le_of_norm_le (a4.mono_set Ioc_subset_Ioi_self) a3).trans ?_
    have hb0 : 0 ≤ bf (3 / 8) p.2 := add_nonneg (Real.rpow_nonneg a2.2.1.le _) (Real.rpow_nonneg (by linarith [a2.2.2]) _)
    calc _ ≤ ∫ x in Ioi (0 : ℝ), c * (af (7 / 8) x * bf (3 / 8) p.2) :=
          setIntegral_mono_set a4 (.of_forall fun x => mul_nonneg hc (mul_nonneg (af_pos _ _).le hb0)) Ioc_subset_Ioi_self.eventuallyLE
      _ = _ := by rw [integral_const_mul, integral_mul_const]; ring
  have e : volume.restrict (band R) = (volume.restrict (Icc R (2 * R))).prod (volume.restrict (Ioo 0 Real.pi)) := by rw [Measure.prod_restrict]; rfl
  have hbm : MemLp (fun p : ℝ × ℝ => bf (3 / 8) p.2) 2 (volume.restrict (band R)) := by
    rw [e]; exact (bf_sq (by norm_num)).comp_snd _
  have hm : MemLp (sprim k) 2 (volume.restrict (band R)) := by
    refine (hbm.const_mul (c * A)).of_le ?_ (hsl.mono fun p hp => ?_)
    · exact (aestronglyMeasurable_sprim (hk.mono_measure (restrict_box_le (2 * R)))).mono_measure (Measure.restrict_mono (band_sub_box hR0) le_rfl)
    · exact hp.trans (le_abs_self _)
  refine ⟨hm, ?_⟩
  calc _ ≤ ∫ p in band R, (c * A * bf (3 / 8) p.2) ^ 2 := by
        refine integral_mono_ae hm.integrable_sq (hbm.const_mul (c * A)).integrable_sq (hsl.mono fun p hp => ?_)
        simp only
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
    _ = (c * A) ^ 2 * ∫ p in band R, (1 : ℝ) * bf (3 / 8) p.2 ^ 2 := by
        rw [← integral_const_mul (μ := volume.restrict (band R))]; congr 1; funext p; ring
    _ = (c * A) ^ 2 * (R * B) := by
        rw [band, Measure.volume_eq_prod, setIntegral_prod_mul (fun _ => (1 : ℝ)) (fun t => bf (3 / 8) t ^ 2), setIntegral_const,
          Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring
    _ ≤ (c * A) ^ 2 * (R ^ 2 * B) := by gcongr; nlinarith
    _ = _ := by ring

/-- `V F` is integrable up to the corners. -/
theorem pot_int {m dn : ℕ} (hd : Even dn ∨ dn = 1) {S E : ℝ} {F : ℝ × ℝ → ℝ} (hS : 1 ≤ S) (h : Est dn S E F)
    (hF : AEStronglyMeasurable F (volume.restrict strip)) {s t : ℝ} (hs : s ≤ S) (ht : t ≤ Real.pi) :
    IntegrableOn (fun p => V m (dn / 2) p * F p) (box s t) := by
  obtain ⟨K, hK, hmaj⟩ := maj m dn hd
  have h1 : IntegrableOn (fun p : ℝ × ℝ => K * √E * (af (3 / 8) p.1 * bf (7 / 8) p.2)) strip :=
    (prod_int (af_int (by norm_num)) (bf_int (by norm_num))).const_mul _
  have hle := (Measure.restrict_mono (μ := volume) (box_mono (le_refl s) ht) le_rfl).trans (restrict_box_le s)
  refine Integrable.mono' (Integrable.mono_measure h1 hle) (((measurable_potential _ _ _ _).aestronglyMeasurable.mul hF).mono_measure hle) ?_
  filter_upwards [ae_mono hle (ae_restrict_mem measurableSet_strip), ae_restrict_mem (measurableSet_box _ _)] with p hp hp2
  have := hmaj S E F hS h (3 / 8) le_rfl (by norm_num) p hp (hp2.1.2.trans hs)
  norm_num at this ⊢
  exact this

/-- Limits under the integral. -/
theorem pot_lim {m dn : ℕ} (hd : Even dn ∨ dn = 1) {S E : ℝ} {F : ℕ → ℝ × ℝ → ℝ} {P : ℝ × ℝ → ℝ} (hS : 1 ≤ S) (h : ∀ k, Est dn S E (F k))
    (hF : ∀ k, AEStronglyMeasurable (F k) (volume.restrict strip))
    (hP : ∀ᵐ p ∂volume.restrict strip, p.1 ≤ S → Tendsto (fun k => F k p) atTop (𝓝 (P p))) {s t : ℝ} (hs : s ≤ S) (ht : t ≤ Real.pi) :
    Tendsto (fun k => dprim (fun p => V m (dn / 2) p * F k p) (s, t)) atTop (𝓝 (dprim (fun p => V m (dn / 2) p * P p) (s, t))) := by
  obtain ⟨K, hK, hmaj⟩ := maj m dn hd
  have h1 : IntegrableOn (fun p : ℝ × ℝ => K * √E * (af (3 / 8) p.1 * bf (7 / 8) p.2)) strip :=
    (prod_int (af_int (by norm_num)) (bf_int (by norm_num))).const_mul _
  have hle := (Measure.restrict_mono (μ := volume) (box_mono (le_refl s) ht) le_rfl).trans (restrict_box_le s)
  refine tendsto_integral_of_dominated_convergence _
    (fun k => ((measurable_potential _ _ _ _).aestronglyMeasurable.mul (hF k)).mono_measure hle) (Integrable.mono_measure h1 hle) (fun k => ?_) ?_
  · filter_upwards [ae_mono hle (ae_restrict_mem measurableSet_strip), ae_restrict_mem (measurableSet_box _ _)] with p hp hp2
    have := hmaj S E (F k) hS (h k) (3 / 8) le_rfl (by norm_num) p hp (hp2.1.2.trans hs)
    norm_num at this ⊢
    exact this
  · filter_upwards [ae_mono hle hP, ae_restrict_mem (measurableSet_box _ _)] with p hp hp2
    exact (hp (hp2.1.2.trans hs)).const_mul _

/-- A pair with bounds for all `s`. -/
def Sol (m dn : ℕ) (F G : ℝ × ℝ → ℝ) : Prop := Dom m (dn / 2) (Even dn) F G ∧ ∃ E, ∀ S, 2 ≤ S → Est dn S E F

theorem cont_aesm {F : ℝ × ℝ → ℝ} (h : ContinuousOn F closedStrip) : AEStronglyMeasurable F (volume.restrict strip) :=
  (h.mono strip_subset_closedStrip).aestronglyMeasurable measurableSet_strip

theorem Sol.gr {m dn : ℕ} (hd : Even dn ∨ dn = 1) {F G : ℝ × ℝ → ℝ} (h : Sol m dn F G) : Gr (mix m (dn / 2) F G) := by
  obtain ⟨h1, E, hE⟩ := h
  obtain ⟨K, hK, hmaj⟩ := maj m dn hd
  have hm := (measurable_potential (m : ℝ) ((dn : ℝ) / 2) 0 0).aestronglyMeasurable (μ := volume.restrict strip) |>.mul (cont_aesm h1.cont)
  have g1 : Gr fun p => 1 / 2 * G p := LeftDense.gr_of_memLp (h1.img.const_mul (1 / 2)) .rfl
  have g2 : Gr fun p => -(1 / 2) * (V m (dn / 2) p * F p) := by
    refine gr_of_maj (hm.const_mul _) (c := K * √E) (by positivity) ?_
    filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
    have := hmaj (max p.1 2) E F (by linarith [le_max_right p.1 2]) (hE _ (le_max_right _ _)) (7 / 8) (by norm_num) le_rfl p hp (le_max_left _ _)
    rw [show (5 / 4 - 7 / 8 : ℝ) = 3 / 8 by norm_num] at this
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (V m (dn / 2) p * F p)]
  have e : mix m (dn / 2) F G = fun p => 1 / 2 * G p + -(1 / 2) * (V m (dn / 2) p * F p) := by funext p; rw [mix]; ring
  rw [e]
  refine Gr.add (fun S _ => ?_) (fun S hS => ?_) g1 g2
  · exact ((h1.img.const_mul (1 / 2)).mono_measure (restrict_box_le S)).integrable one_le_two
  · exact (pot_int hd (S := max S 2) (by linarith [le_max_right S 2]) (hE _ (le_max_right _ _)) (cont_aesm h1.cont) (le_max_left _ _) le_rfl).const_mul _

end PrescribedMean.LeftSol
