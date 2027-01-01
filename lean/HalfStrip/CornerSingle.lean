/-
The corner with two zero traces, part 7: weighted bounds on the quadrant for the two single primitives.
-/
import HalfStrip.CornerSchur

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The primitive in the second variable. -/
noncomputable def tprimC (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := sprim (fun q => h q.swap) p.swap

theorem tprimC_eq (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : tprimC h p = ∫ y in Ioc 0 p.2, h (p.1, y) := rfl

theorem quad_eq : quad = ⋃ n : ℕ, box n n := by
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max p.1 p.2)
    exact ⟨n, ⟨h1, (le_max_left _ _).trans hn⟩, h2, (le_max_right _ _).trans hn⟩
  · rintro ⟨n, h1, h2⟩; exact ⟨h1.1, h2.1⟩

theorem box_subset_quad (S T : ℝ) : box S T ⊆ quad := fun _ hp => ⟨hp.1.1, hp.2.1⟩

theorem aesm_quad {f : ℝ × ℝ → ℝ} (h : ∀ S T, AEStronglyMeasurable f (volume.restrict (box S T))) : AEStronglyMeasurable f (volume.restrict quad) := by
  rw [quad_eq]; exact AEStronglyMeasurable.iUnion fun n => h n n

theorem ae_quad {P : ℝ × ℝ → Prop} (h : ∀ S T, ∀ᵐ p ∂volume.restrict (box S T), P p) : ∀ᵐ p ∂volume.restrict quad, P p := by
  rw [quad_eq, ae_restrict_iUnion_iff]; exact fun n => h n n

theorem ae_box {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂volume.restrict quad, P p) (S T : ℝ) : ∀ᵐ p ∂volume.restrict (box S T), P p :=
  ae_mono (Measure.restrict_mono (box_subset_quad S T) le_rfl) h

theorem aesm_box {f : ℝ × ℝ → ℝ} (h : AEStronglyMeasurable f (volume.restrict quad)) (S T : ℝ) : AEStronglyMeasurable f (volume.restrict (box S T)) :=
  h.mono_measure (Measure.restrict_mono (box_subset_quad S T) le_rfl)

theorem mp_swap_quad : MeasurePreserving Prod.swap (volume.restrict quad) (volume.restrict quad) := by
  rw [quad, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact Measure.measurePreserving_swap

theorem mp_swap_box (S T : ℝ) : MeasurePreserving Prod.swap (volume.restrict (box S T)) (volume.restrict (box T S)) := by
  rw [restrict_box_eq, restrict_box_eq]; exact Measure.measurePreserving_swap

theorem lintegral_swap_quad (f : ℝ × ℝ → ℝ≥0∞) : ∫⁻ p in quad, f p.swap = ∫⁻ p in quad, f p :=
  mp_swap_quad.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding f

theorem aesm_sprim {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict quad)) : AEStronglyMeasurable (sprim h) (volume.restrict quad) :=
  aesm_quad fun S T => aestronglyMeasurable_sprim (aesm_box hh S T)

theorem aesm_swap {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict quad)) :
    AEStronglyMeasurable (fun p => h p.swap) (volume.restrict quad) := hh.comp_measurePreserving mp_swap_quad

theorem aesm_tprimC {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict quad)) : AEStronglyMeasurable (tprimC h) (volume.restrict quad) :=
  aesm_swap (h := sprim fun q => h q.swap) (aesm_sprim (aesm_swap hh))

/-- The bound on a line. -/
theorem lintegral_line {γ : ℝ} {w : ℝ → ℝ} (hw : Wt γ w) {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ s in Ioi 0, ENNReal.ofReal (w (s * t) * (t / s) * (∫ x in Ioc 0 s, f x) ^ 2) ≤
      ENNReal.ofReal (1 / γ ^ 2) * ∫⁻ s in Ioi 0, ENNReal.ofReal (w (s * t) * (s * t) * f s ^ 2) := by
  have hγ := hw.pos
  have hm := hw.meas
  have hR : MeasurableSet {x : ℝ × ℝ | x.2 ≤ x.1} := measurableSet_le measurable_snd measurable_fst
  have hr : ∀ s : ℝ, (volume.restrict (Ioi 0)).restrict {x | x ≤ s} = volume.restrict (Ioc 0 s) := fun s => by
    rw [Measure.restrict_restrict (show MeasurableSet {x : ℝ | x ≤ s} from measurableSet_Iic), inter_comm]; rfl
  have key := schur_rel (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioi (0 : ℝ))) (f := fun q => ENNReal.ofReal |f q|) hR
    (A := fun s => ENNReal.ofReal (w (s * t) * (t / s))) (ω := fun x => ENNReal.ofReal (x ^ (γ - 1)))
    (Ω := fun s => ENNReal.ofReal (s ^ γ / γ)) (B := fun x => ENNReal.ofReal (1 / γ ^ 2) * ENNReal.ofReal (w (x * t) * (x * t)))
    (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ ?_ (by have := hf.aemeasurable; fun_prop)
  · simp only [mem_ofPred_eq] at key
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioi fun s hs => ?_).trans (key.trans_eq (setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_))
    · have hs : 0 < s := hs
      have := hw.nonneg _ (mul_pos hs ht)
      rw [hr, ENNReal.ofReal_mul (by positivity), ← sq_abs (∫ x in Ioc 0 s, f x), ENNReal.ofReal_pow (abs_nonneg _)]
      gcongr
      have := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc 0 s)) f
      simp only [Real.enorm_eq_ofReal_abs] at this
      exact this
    · have hx : 0 < x := hx
      have := hw.nonneg _ (mul_pos hx ht)
      rw [mul_assoc, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← ENNReal.ofReal_mul (by positivity)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : (0 : ℝ) < x := hx
    exact ⟨by simpa using by positivity, ENNReal.ofReal_ne_top⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs : (0 : ℝ) < s := hs
    rw [hr, lintegral_Ioc_rpow hγ hs.le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha : (0 : ℝ) < a := ha
    have hat := mul_pos ha ht
    have hw0 := hw.nonneg _ hat
    have hset : (volume.restrict (Ioi 0)).restrict {s | a ≤ s} = volume.restrict (Ici a) := by
      rw [Measure.restrict_restrict (show MeasurableSet {s : ℝ | a ≤ s} from measurableSet_Ici)]
      congr 1
      exact inter_eq_self_of_subset_left fun s (hs : a ≤ s) => ha.trans_le hs
    have hCp : 0 ≤ w (a * t) * a ^ (2 * γ) * t / γ := by positivity
    calc _ ≤ ∫⁻ s in Ici a, ENNReal.ofReal (w (a * t) * a ^ (2 * γ) * t / γ) * ENNReal.ofReal (s ^ (-γ - 1)) := by
          rw [hset]
          refine setLIntegral_mono' measurableSet_Ici fun s hs => ?_
          have hs0 : 0 < s := ha.trans_le hs
          have hle := hw.le hat (mul_le_mul_of_nonneg_right hs ht.le)
          rw [← ENNReal.ofReal_mul (by have := hw.nonneg _ (mul_pos hs0 ht); positivity), ← ENNReal.ofReal_mul hCp]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : (a * t) ^ (2 * γ) * (s * t) ^ (-(2 * γ)) = a ^ (2 * γ) * s ^ (-(2 * γ)) := by
            rw [Real.mul_rpow ha.le ht.le, Real.mul_rpow hs0.le ht.le, Real.rpow_neg ht.le]; field_simp
          have e2 : s ^ (-γ - 1) = s ^ (-(2 * γ)) * s ^ γ / s := by rw [← Real.rpow_add hs0, ← Real.rpow_sub_one hs0.ne']; ring_nf
          rw [mul_assoc, e1] at hle
          rw [e2]
          calc _ ≤ w (a * t) * (a ^ (2 * γ) * s ^ (-(2 * γ))) * (t / s) * (s ^ γ / γ) := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (w (a * t) * a ^ (2 * γ) * t / γ) * ENNReal.ofReal (a ^ (-γ) / γ) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_Ici_rpow hγ ha]
      _ = _ := by
          rw [← ENNReal.ofReal_mul hCp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e3 : a ^ (2 * γ) * a ^ (-γ) = a * a ^ (γ - 1) := by
            rw [← Real.rpow_add ha]
            nth_rw 2 [← Real.rpow_one a]
            rw [← Real.rpow_add ha]; ring_nf
          linear_combination (w (a * t) * t / γ ^ 2) * e3

/-- **The primitive in the first variable.** -/
theorem lintegral_sprim_wt {γ : ℝ} {w : ℝ → ℝ} (hw : Wt γ w) {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict quad)) :
    ∫⁻ p in quad, ENNReal.ofReal (w (p.1 * p.2) * (p.2 / p.1) * sprim h p ^ 2) ≤
      ENNReal.ofReal (1 / γ ^ 2) * ∫⁻ p in quad, ENNReal.ofReal (w (p.1 * p.2) * (p.1 * p.2) * h p ^ 2) := by
  have hm := hw.meas
  have hq : volume.restrict quad = (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) := by rw [Measure.prod_restrict]; rfl
  have m0 := hh.aemeasurable
  have m1 := (aesm_sprim hh).aemeasurable
  have m2 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (w (p.1 * p.2) * (p.2 / p.1) * sprim h p ^ 2)) (volume.restrict quad) := by fun_prop
  have m3 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (w (p.1 * p.2) * (p.1 * p.2) * h p ^ 2)) (volume.restrict quad) := by fun_prop
  have hsl : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), AEStronglyMeasurable (fun s => h (s, t)) (volume.restrict (Ioi 0)) := by
    rw [hq] at hh; exact hh.prod_swap.prodMk_left
  rw [hq] at m2 m3 ⊢
  rw [lintegral_prod_symm _ m2, lintegral_prod_symm _ m3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hsl, ae_restrict_mem measurableSet_Ioi] with t h1 h2
  exact lintegral_line hw h2 h1

/-- **The primitive in the second variable.** -/
theorem lintegral_tprimC_wt {γ : ℝ} {w : ℝ → ℝ} (hw : Wt γ w) {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict quad)) :
    ∫⁻ p in quad, ENNReal.ofReal (w (p.1 * p.2) * (p.1 / p.2) * tprimC h p ^ 2) ≤
      ENNReal.ofReal (1 / γ ^ 2) * ∫⁻ p in quad, ENNReal.ofReal (w (p.1 * p.2) * (p.1 * p.2) * h p ^ 2) := by
  have key := lintegral_sprim_wt hw (aesm_swap hh)
  rw [← lintegral_swap_quad fun p => ENNReal.ofReal (w (p.1 * p.2) * (p.2 / p.1) * sprim (fun q => h q.swap) p ^ 2),
    ← lintegral_swap_quad fun p => ENNReal.ofReal (w (p.1 * p.2) * (p.1 * p.2) * h p.swap ^ 2)] at key
  simpa only [tprimC, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap, mul_comm] using key

end HalfStrip.Corner
