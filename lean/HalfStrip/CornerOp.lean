/-
The corner with two zero traces, part 16: operators `h ↦ g₁ h + g₂ ∫₀ˢ h + g₃ ∫₀ᵗ h + g₄ I h` from the weighted space on the quadrant to `L²` of the
strip, and weak limits in a closed subspace of `H × H`.
-/
import HalfStrip.CornerSplit
import Mathlib.Analysis.InnerProductSpace.Dual

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

theorem strip_subset_quad : strip ⊆ quad := fun _ hp => ⟨hp.1, hp.2.1⟩

theorem strip_le_quad : volume.restrict strip ≤ volume.restrict quad := Measure.restrict_mono strip_subset_quad le_rfl

/-- The combination of `h` and its primitives. -/
noncomputable def lin4 (g₁ g₂ g₃ g₄ : ℝ × ℝ → ℝ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  g₁ p * h p + g₂ p * sprim h p + g₃ p * tprimC h p + g₄ p * dprim h p

/-- Bounds of the coefficients with respect to the weight. -/
structure Co (w : ℝ → ℝ) (A : ℝ) (g₁ g₂ g₃ g₄ : ℝ × ℝ → ℝ) : Prop where
  m1 : Measurable g₁
  m2 : Measurable g₂
  m3 : Measurable g₃
  m4 : Measurable g₄
  b1 : ∀ p ∈ strip, g₁ p ^ 2 ≤ A * den w p
  b2 : ∀ p ∈ strip, g₂ p ^ 2 ≤ A * (w (p.1 * p.2) * (p.2 / p.1))
  b3 : ∀ p ∈ strip, g₃ p ^ 2 ≤ A * (w (p.1 * p.2) * (p.1 / p.2))
  b4 : ∀ p ∈ strip, g₄ p ^ 2 ≤ A * (w (p.1 * p.2) / (p.1 * p.2))

variable {γ : ℝ} {w : ℝ → ℝ} {A : ℝ} {g₁ g₂ g₃ g₄ : ℝ × ℝ → ℝ}

theorem aesm_dprim (hw : Wt2 γ w) {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (nu w)) : AEStronglyMeasurable (dprim h) (volume.restrict quad) :=
  aesm_quad fun S T => aestronglyMeasurable_dprim (hw.integrableOn hh S T)

theorem Co.aesm (hc : Co w A g₁ g₂ g₃ g₄) (hw : Wt2 γ w) {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (nu w)) :
    AEStronglyMeasurable (lin4 g₁ g₂ g₃ g₄ h) (volume.restrict strip) := by
  have m := hw.aesm hh.aestronglyMeasurable
  exact ((((hc.m1.aestronglyMeasurable.mul m).add (hc.m2.aestronglyMeasurable.mul (aesm_sprim m))).add
    (hc.m3.aestronglyMeasurable.mul (aesm_tprimC m))).add (hc.m4.aestronglyMeasurable.mul (aesm_dprim hw hh))).mono_measure strip_le_quad

/-- The bound of the combination. -/
theorem Co.bound (hc : Co w A g₁ g₂ g₃ g₄) (hw : Wt2 γ w) (hA : 0 ≤ A) {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (nu w)) :
    ∫⁻ p in strip, ENNReal.ofReal (lin4 g₁ g₂ g₃ g₄ h p ^ 2) ≤
      ENNReal.ofReal (4 * A * (1 + 1 / γ ^ 2 + 1 / γ ^ 2 + 1 / γ ^ 4)) * ∫⁻ p in quad, ENNReal.ofReal (den w p * h p ^ 2) := by
  have hγ := hw.pos
  have m := hw.aesm hh.aestronglyMeasurable
  have hm := hw.meas
  have hd := hw.meas_den
  have a0 := m.aemeasurable
  have a1 := (aesm_sprim m).aemeasurable
  have a2 := (aesm_tprimC m).aemeasurable
  have a3 := (aesm_dprim hw hh).aemeasurable
  have p1 : ∀ p ∈ strip, ENNReal.ofReal (lin4 g₁ g₂ g₃ g₄ h p ^ 2) ≤ ENNReal.ofReal (4 * A) *
      (((ENNReal.ofReal (den w p * h p ^ 2) + ENNReal.ofReal (w (p.1 * p.2) * (p.2 / p.1) * sprim h p ^ 2)) +
        ENNReal.ofReal (w (p.1 * p.2) * (p.1 / p.2) * tprimC h p ^ 2)) + ENNReal.ofReal (w (p.1 * p.2) / (p.1 * p.2) * dprim h p ^ 2)) := by
    intro p hp
    have h1 : (0 : ℝ) < p.1 := hp.1
    have h2 : (0 : ℝ) < p.2 := hp.2.1
    have hw0 := (hw.pos' _ (mul_pos h1 h2)).le
    have hd0 := (hw.den_pos (strip_subset_quad hp)).le
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 := mul_le_mul_of_nonneg_right (hc.b1 p hp) (sq_nonneg (h p))
    have b2 := mul_le_mul_of_nonneg_right (hc.b2 p hp) (sq_nonneg (sprim h p))
    have b3 := mul_le_mul_of_nonneg_right (hc.b3 p hp) (sq_nonneg (tprimC h p))
    have b4 := mul_le_mul_of_nonneg_right (hc.b4 p hp) (sq_nonneg (dprim h p))
    have e : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    refine (e _ _ _ _).trans ?_
    simp only [mul_pow]
    linarith
  refine (setLIntegral_mono' measurableSet_strip p1).trans ((lintegral_mono' strip_le_quad le_rfl).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (by fun_prop), lintegral_add_left' (by fun_prop), lintegral_add_left' (by fun_prop)]
  set J := ∫⁻ p in quad, ENNReal.ofReal (den w p * h p ^ 2) with hJ
  have k1 := lintegral_sprim_wt hw.toWt m
  have k2 := lintegral_tprimC_wt hw.toWt m
  have k3 := lintegral_dprim_wt hw.toWt m
  calc _ ≤ ENNReal.ofReal (4 * A) * (((J + ENNReal.ofReal (1 / γ ^ 2) * J) + ENNReal.ofReal (1 / γ ^ 2) * J) + ENNReal.ofReal (1 / γ ^ 4) * J) := by
        gcongr <;> assumption
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * A), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one]
        ring

theorem lin4_congr (hw : Wt2 γ w) {h h' : ℝ × ℝ → ℝ} (hh : h =ᵐ[nu w] h') :
    lin4 g₁ g₂ g₃ g₄ h =ᵐ[volume.restrict strip] lin4 g₁ g₂ g₃ g₄ h' := by
  have h0 := hw.ae_iff.1 hh
  have h1 : ∀ᵐ p ∂volume.restrict quad, sprim h p = sprim h' p := ae_quad fun S T => sprim_congr (ae_box h0 S T)
  have h2 : ∀ᵐ p ∂volume.restrict quad, tprimC h p = tprimC h' p := ae_quad fun S T =>
    (mp_swap_box S T).quasiMeasurePreserving.ae (sprim_congr (h := fun q => h q.swap) (h' := fun q => h' q.swap)
      ((mp_swap_box T S).quasiMeasurePreserving.ae (ae_box h0 S T)))
  refine ae_mono strip_le_quad ?_
  filter_upwards [h0, h1, h2] with p a0 a1 a2
  rw [lin4, lin4, a0, a1, a2, dprim_congr_quad h0 p]

theorem Co.exists_clm (hc : Co w A g₁ g₂ g₃ g₄) (hw : Wt2 γ w) (hA : 0 ≤ A) :
    ∃ Ψ : Lp ℝ 2 (nu w) →L[ℝ] H, ∀ u : Lp ℝ 2 (nu w), Ψ u =ᵐ[volume.restrict strip] lin4 g₁ g₂ g₃ g₄ u := by
  have hγ := hw.pos
  obtain ⟨Ψ, h1, -⟩ := Corner.exists_clm (μ := nu w) (ν := volume.restrict strip) (lin4 g₁ g₂ g₃ g₄)
    (C := √(4 * A * (1 + 1 / γ ^ 2 + 1 / γ ^ 2 + 1 / γ ^ 4))) (Real.sqrt_nonneg _) (fun h hh => hc.aesm hw hh)
    (fun h h' hh hh' => by
      have i := fun S T => hw.integrableOn hh S T
      have i' := fun S T => hw.integrableOn hh' S T
      have h1 : ∀ᵐ p ∂volume.restrict quad, sprim (fun q => h q + h' q) p = sprim h p + sprim h' p := ae_quad fun S T => sprim_add (i S T) (i' S T)
      have h2 : ∀ᵐ p ∂volume.restrict quad, tprimC (fun q => h q + h' q) p = tprimC h p + tprimC h' p := ae_quad fun S T =>
        (mp_swap_box S T).quasiMeasurePreserving.ae (sprim_add (integrableOn_swap (i S T)) (integrableOn_swap (i' S T)))
      refine ae_mono strip_le_quad ?_
      filter_upwards [h1, h2] with p a1 a2
      simp only [lin4]
      rw [a1, a2, dprim_add (i p.1 p.2) (i' p.1 p.2) le_rfl le_rfl]; ring)
    (fun a h _ => .of_forall fun p => by
      have a1 : tprimC (fun q => a * h q) p = a * tprimC h p := sprim_const_mul a (fun q => h q.swap) p.swap
      simp only [lin4]
      rw [sprim_const_mul, a1, dprim_const_mul]; ring)
    (fun h h' hh => lin4_congr hw hh)
    (fun h hh => by
      rw [Real.sq_sqrt (by positivity), hw.lintegral (hw.aesm hh.aestronglyMeasurable)]
      exact hc.bound hw hA hh)
  exact ⟨Ψ, h1⟩

/-- A closed subspace contains the weak limits of its sequences. -/
theorem mem_of_weak_seq {K : Submodule ℝ (H × H)} (hK : IsClosed (K : Set (H × H))) {p : ℕ → H × H} {q : H × H}
    (hp : ∀ k, p k ∈ K) (h1 : ∀ u : H, Tendsto (fun k => inner ℝ u ((p k).1 - q.1)) atTop (𝓝 0))
    (h2 : ∀ u : H, Tendsto (fun k => inner ℝ u ((p k).2 - q.2)) atTop (𝓝 0)) : q ∈ K := by
  by_contra hq
  obtain ⟨f, a, hf, ha⟩ := geometric_hahn_banach_closed_point K.convex hK hq
  let f1 := (InnerProductSpace.toDual ℝ H).symm (f.comp (ContinuousLinearMap.inl ℝ H H))
  let f2 := (InnerProductSpace.toDual ℝ H).symm (f.comp (ContinuousLinearMap.inr ℝ H H))
  have e : ∀ x : H × H, f x = inner ℝ f1 x.1 + inner ℝ f2 x.2 := fun x => by
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    rw [← map_add]; simp
  have hl : Tendsto (fun k => f (p k - q)) atTop (𝓝 0) := by
    simp_rw [e]; simpa using (h1 f1).add (h2 f2)
  have hl' : Tendsto (fun k => f (p k)) atTop (𝓝 (f q)) := by
    have := hl.add_const (f q)
    simpa [map_sub] using this
  have := le_of_tendsto hl' (.of_forall fun k => (hf _ (hp k)).le)
  linarith

/-- A bounded sequence in `H` whose terms vanish on sets that exhaust the strip converges weakly to zero. -/
theorem weak_zero {d : ℕ → H} {A : ℝ} (hA : ∀ k, ‖d k‖ ≤ A) {E : ℕ → Set (ℝ × ℝ)} (hE : ∀ k, MeasurableSet (E k))
    (h0 : ∀ k, ∀ᵐ p ∂volume.restrict strip, p ∉ E k → d k p = 0) (hl : ∀ p ∈ strip, ∀ᶠ k in atTop, p ∉ E k) (u : H) :
    Tendsto (fun k => inner ℝ u (d k)) atTop (𝓝 0) := by
  have hu := Lp.memLp u
  have m : ∀ k, MemLp ((E k).indicator u) 2 (volume.restrict strip) := fun k => hu.indicator (hE k).nullMeasurableSet
  have h1 : ∀ k, inner ℝ u (d k) = inner ℝ ((m k).toLp _) (d k) := fun k => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h0 k, (m k).coeFn_toLp] with p a1 a2
    rw [a2]
    by_cases hp : p ∈ E k
    · rw [indicator_of_mem hp]
    · rw [a1 hp]; simp
  have h2 : Tendsto (fun k => ‖(m k).toLp _‖ ^ 2) atTop (𝓝 0) := by
    have e : ∀ k, ‖(m k).toLp _‖ ^ 2 = ∫ p in strip, (E k).indicator (fun p => u p ^ 2) p := fun k => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((m k).coeFn_toLp.mono fun p hp => ?_)
      simp only [hp]
      by_cases h : p ∈ E k
      · simp [indicator_of_mem h, sq]
      · simp [indicator_of_notMem h]
    simp_rw [e]
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict strip) (F := fun k p => (E k).indicator (fun p => u p ^ 2) p)
      (f := fun _ => (0 : ℝ)) (fun p => u p ^ 2) (fun k => (hu.integrable_sq.aestronglyMeasurable.indicator (hE k))) hu.integrable_sq
      (fun k => .of_forall fun p => ?_) (ae_strip_mem.mono fun p hp => ?_)
    · simpa using this
    · by_cases h : p ∈ E k
      · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem h, norm_zero]; exact sq_nonneg _
    · exact tendsto_const_nhds.congr' ((hl p hp).mono fun k hk => (indicator_of_notMem hk _).symm)
  have h3 : Tendsto (fun k => ‖(m k).toLp _‖) atTop (𝓝 0) := by
    have := h2.sqrt
    rw [Real.sqrt_zero] at this
    exact this.congr fun k => Real.sqrt_sq (norm_nonneg _)
  refine squeeze_zero_norm (a := fun k => ‖(m k).toLp _‖ * A) (fun k => ?_) (by simpa using h3.mul_const A)
  rw [h1]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hA k) (norm_nonneg _))

end HalfStrip.Corner
