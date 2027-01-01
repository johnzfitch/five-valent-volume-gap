/-
"Which Wave at Zero?" (`masses.tex`), Theorem 1.2, for every wave family.
-/
import ZeroWaves.WaveOverlap
import ZeroWaves.WaveModeB
import ZeroWaves.WaveDeficit

namespace ZeroWaves.Zero

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Ser ZeroWaves.OvB ZeroWaves.OvC

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ}

/-- The mass of the free wave. -/
theorem free_mass {R : ℕ} (hR : 0 < R) (a : ℝ) {Y : ℝ} (hY : 0 ≤ Y) : ∫ p in cyl (Ioo 0 Y), fd R R 0 0 a a p = Y := by
  have h := strip (φ := fun _ => 1) continuous_const (fd_cont R R 0 0 a a) hY
  simp only [fd_int hR Iff.rfl, one_mul, ite_true, sub_self, zero_div, zero_mul, add_zero, Real.cos_zero] at h
  rw [h]; simp

theorem mass (hE : E.Adm) (hU : IsWaveFamily E U θ) {R : ℕ} (hR : E.Freq R) :
    Tendsto (fun Y => Y - ∫ p in cyl (E.rad ∩ Iio Y), ((U R 0).1 p ^ 2 + (U R 0).2 p ^ 2)) atTop (𝓝 (E.deficit (R / 2))) := by
  have an := hU.phase_analytic R hR
  rw [Deficit.deficit_eq hR (fun s => (an s trivial).differentiableAt) (an 0 trivial).deriv.continuousAt (hU.phase R hR)]
  have h := (Overlap.overlaps hE hU hR hR 0 0).2
  simp only [ite_true] at h
  refine h.neg.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with Y hY
  have e := free_mass hR.1 (θ R 0) hY
  simp only [fd] at e
  rw [e]; simp only [← pow_two]; ring

theorem wave_at_zero (hE : E.Adm) (hU : IsWaveFamily E U θ) {R : ℕ} (hR : E.Freq R) :
    (E.Free R → ∀ p ∈ cyl E.rad, (U R 0).2 p = 0) ∧ (¬ E.Free R → ∀ p ∈ cyl E.rad, (U R 0).1 p = 0) ∧
      Tendsto (fun Y => Y - ∫ p in cyl (E.rad ∩ Iio Y), ((U R 0).1 p ^ 2 + (U R 0).2 p ^ 2)) atTop (𝓝 (E.deficit (R / 2))) ∧
      ∀ Z ∈ zeroModes E.graph, ¬ E.Free R →
        Tendsto (fun Y => (∫ p in cyl (E.rad ∩ Iio Y), ((U R 0).2 p + (Z : ℝ × ℝ → ℝ) p) ^ 2) - Y) atTop (𝓝 (‖Z‖ ^ 2 - E.deficit (R / 2))) := by
  obtain ⟨Θ, k, c, h⟩ := Overlap.compare hE hU
  obtain ⟨P, -, -, -, -, u⟩ := h R hR
  have hs : ∀ p ∈ cyl E.rad, p ∈ E.rad ×ˢ Icc 0 Real.pi := fun p hp => ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  have p2 : ¬E.Free R → ∀ p ∈ cyl E.rad, (U R 0).1 p = 0 := fun hf p hp => by rw [(u 0 p (hs p hp)).1, (P.pure hp.1 p.2).2 hf, mul_zero]
  have hm := mass hE hU hR
  refine ⟨fun hf p hp => by rw [(u 0 p (hs p hp)).2, (P.pure hp.1 p.2).1 hf, mul_zero], p2, hm, fun Z hZ hf => ?_⟩
  obtain ⟨i, l⟩ := ModeB.cross P hR hf hZ
  have mJ : ∀ Y, MeasurableSet (cyl (E.rad ∩ Iio Y)) := fun Y => ((rad_meas E).inter measurableSet_Iio).prod measurableSet_Ioo
  have hl := ((l.const_mul (2 * k R)).add (ModeA.below Z)).sub hm
  rw [mul_zero, zero_add] at hl
  refine hl.congr fun Y => ?_
  have hsub : cyl (E.rad ∩ Iio Y) ⊆ cyl E.rad := prod_mono inter_subset_left le_rfl
  have i1 : IntegrableOn (fun p => (U R 0).1 p ^ 2 + (U R 0).2 p ^ 2) (cyl (E.rad ∩ Iio Y)) := by simpa only [← pow_two] using (Overlap.overlaps hE hU hR hR 0 0).1 Y
  have i2 : IntegrableOn (fun p => 2 * k R * (Gs (pa E) R (Θ R) l0 0 p * Z p)) (cyl (E.rad ∩ Iio Y)) := (i Y).const_mul _
  have i3 : IntegrableOn (fun p => Z p ^ 2) (cyl (E.rad ∩ Iio Y)) := IntegrableOn.mono_set (ModeA.sq_int Z) hsub
  have e : ∫ p in cyl (E.rad ∩ Iio Y), ((U R 0).2 p + Z p) ^ 2 =
      ∫ p in cyl (E.rad ∩ Iio Y), ((U R 0).1 p ^ 2 + (U R 0).2 p ^ 2 + 2 * k R * (Gs (pa E) R (Θ R) l0 0 p * Z p) + Z p ^ 2) :=
    setIntegral_congr_fun (mJ Y) fun p hp => by
      rw [p2 hf p (hsub hp), (u 0 p (hs p (hsub hp))).2]; ring
  have e2 := (integral_add (i1.add i2) i3).trans (congrArg (· + _) (integral_add i1 i2))
  rw [e]
  refine Eq.trans ?_ (congrArg (· - Y) e2.symm)
  rw [integral_const_mul]; ring

end ZeroWaves.Zero
