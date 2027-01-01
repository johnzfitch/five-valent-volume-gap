/-
The double primitive `I h (s, t) = ∫₀ˢ ∫₀ᵗ h` on the quadrant: general facts, for the local part of the density of the test functions
(Lemma 3.1 of `strip.tex`, Lemma 4.1 of `patterns.tex`). Nothing here depends on the parameters of the strip.
-/
import HalfStrip.DomainDefs

namespace HalfStrip.Corner

open MeasureTheory Set

/-- The box `(0, s] × (0, t]`: the past of the point `(s, t)`. -/
def box (s t : ℝ) : Set (ℝ × ℝ) := Ioc 0 s ×ˢ Ioc 0 t

/-- The double primitive. -/
noncomputable def dprim (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ q in box p.1 p.2, h q

theorem measurableSet_box (s t : ℝ) : MeasurableSet (box s t) := measurableSet_Ioc.prod measurableSet_Ioc

theorem box_mono {s t S T : ℝ} (hs : s ≤ S) (ht : t ≤ T) : box s t ⊆ box S T :=
  prod_mono (Ioc_subset_Ioc_right hs) (Ioc_subset_Ioc_right ht)

theorem box_subset {S T : ℝ} {p : ℝ × ℝ} (hp : p ∈ box S T) : box p.1 p.2 ⊆ box S T := box_mono hp.1.2 hp.2.2

theorem volume_box_lt_top (s t : ℝ) : volume (box s t) < ⊤ := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top

instance (s t : ℝ) : IsFiniteMeasure (volume.restrict (box s t)) := ⟨by simpa using volume_box_lt_top s t⟩

theorem ae_fst_ne (a : ℝ) : ∀ᵐ p : ℝ × ℝ, p.1 ≠ a := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume a)

theorem ae_snd_ne (a : ℝ) : ∀ᵐ p : ℝ × ℝ, p.2 ≠ a := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume a)

theorem dprim_congr {S T : ℝ} {h h' : ℝ × ℝ → ℝ} (hh : h =ᵐ[volume.restrict (box S T)] h') {p : ℝ × ℝ} (h1 : p.1 ≤ S) (h2 : p.2 ≤ T) :
    dprim h p = dprim h' p :=
  integral_congr_ae (ae_mono (Measure.restrict_mono (box_mono h1 h2) le_rfl) hh)

theorem dprim_add {S T : ℝ} {h h' : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T)) (hh' : IntegrableOn h' (box S T)) {p : ℝ × ℝ}
    (h1 : p.1 ≤ S) (h2 : p.2 ≤ T) : dprim (fun q => h q + h' q) p = dprim h p + dprim h' p :=
  integral_add (hh.mono_set (box_mono h1 h2)) (hh'.mono_set (box_mono h1 h2))

theorem dprim_sub {S T : ℝ} {h h' : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T)) (hh' : IntegrableOn h' (box S T)) {p : ℝ × ℝ}
    (h1 : p.1 ≤ S) (h2 : p.2 ≤ T) : dprim (fun q => h q - h' q) p = dprim h p - dprim h' p :=
  integral_sub (hh.mono_set (box_mono h1 h2)) (hh'.mono_set (box_mono h1 h2))

theorem dprim_const_mul (a : ℝ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : dprim (fun q => a * h q) p = a * dprim h p :=
  integral_const_mul _ _

/-- The double primitive as the integral over a fixed box of a function on the product. -/
theorem dprim_eq_indicator {S T : ℝ} (h : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (h1 : p.1 ≤ S) (h2 : p.2 ≤ T) :
    dprim h p = ∫ q in box S T, (box p.1 p.2).indicator h q := by
  rw [setIntegral_indicator (measurableSet_box _ _), inter_eq_self_of_subset_right (box_mono h1 h2), dprim]

theorem measurableSet_past : MeasurableSet {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ∈ box x.1.1 x.1.2} := by
  have : {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ∈ box x.1.1 x.1.2} =
      {x | 0 < x.2.1} ∩ {x | x.2.1 ≤ x.1.1} ∩ ({x | 0 < x.2.2} ∩ {x | x.2.2 ≤ x.1.2}) := by
    ext x; simp [box, and_assoc]
  rw [this]
  exact ((measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop)))

theorem aestronglyMeasurable_dprim {S T : ℝ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T)) :
    AEStronglyMeasurable (dprim h) (volume.restrict (box S T)) := by
  have h1 : AEStronglyMeasurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (box x.1.1 x.1.2).indicator h x.2)
      ((volume.restrict (box S T)).prod (volume.restrict (box S T))) :=
    (hh.aestronglyMeasurable.comp_snd).indicator measurableSet_past
  refine h1.integral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_box S T)] with p hp
  exact (dprim_eq_indicator h hp.1.2 hp.2.2).symm

/-- The double primitive determines an integrable function on a box. -/
theorem ae_eq_zero_of_dprim {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T))
    (h0 : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, dprim h (s, t) = 0) : h =ᵐ[volume.restrict (box S T)] 0 := by
  have hspan : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) :=
    ⟨fun n => Iic (n : ℝ), fun n => ⟨_, rfl⟩, iUnion_eq_univ_iff.2 fun x => exists_nat_ge x⟩
  have hgen : (Prod.instMeasurableSpace : MeasurableSpace (ℝ × ℝ)) =
      MeasurableSpace.generateFrom (image2 (· ×ˢ ·) (range Iic) (range Iic)) := by
    have := generateFrom_prod_eq hspan hspan
    rwa [← borel_eq_generateFrom_Iic, ← BorelSpace.measurable_eq] at this
  have hpi : IsPiSystem (image2 (· ×ˢ ·) (range (Iic : ℝ → Set ℝ)) (range (Iic : ℝ → Set ℝ))) :=
    (isPiSystem_Iic (α := ℝ)).prod isPiSystem_Iic
  have htot : ∫ q in box S T, h q = 0 := h0 S ⟨hS, le_rfl⟩ T ⟨hT, le_rfl⟩
  have key : ∀ A, MeasurableSet A → ∫ q in A, h q ∂volume.restrict (box S T) = 0 := by
    intro A hA
    induction A, hA using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic A hA =>
      obtain ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩ := hA
      rw [Measure.restrict_restrict (measurableSet_Iic.prod measurableSet_Iic)]
      have e : Iic s ×ˢ Iic t ∩ box S T = box (min S s) (min T t) := by
        ext q; simp only [box, mem_inter_iff, mem_prod, mem_Iic, mem_Ioc, le_min_iff]; tauto
      rw [e]
      rcases lt_or_ge s 0 with hs | hs
      · rw [box, Ioc_eq_empty_of_le (min_le_of_right_le hs.le), empty_prod, setIntegral_empty]
      rcases lt_or_ge t 0 with ht | ht
      · rw [box, Ioc_eq_empty_of_le (min_le_of_right_le ht.le), prod_empty, setIntegral_empty]
      exact h0 _ ⟨le_min hS hs, min_le_left _ _⟩ _ ⟨le_min hT ht, min_le_left _ _⟩
    | compl A hA ih =>
      have := integral_add_compl hA hh
      rw [ih, zero_add] at this
      exact this.trans htot
    | iUnion f hd hm ih =>
      rw [integral_iUnion hm hd hh.integrableOn]
      simp [ih]
  exact Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hh fun A hA _ => key A hA

theorem ae_eq_of_dprim {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) {h h' : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T))
    (hh' : IntegrableOn h' (box S T)) (h0 : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, dprim h (s, t) = dprim h' (s, t)) :
    h =ᵐ[volume.restrict (box S T)] h' := by
  have := ae_eq_zero_of_dprim hS hT (hh.sub hh') fun s hs t ht => by
    have := dprim_sub hh hh' (p := (s, t)) hs.2 ht.2
    rw [h0 s hs t ht, sub_self] at this
    exact this
  filter_upwards [this] with q hq
  exact sub_eq_zero.1 hq

end HalfStrip.Corner
