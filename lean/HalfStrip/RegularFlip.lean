/-
The reflection `(s, t) ↦ (s, π - t)` of the strip: it exchanges the corners, and it sends the pairs of the domain and the graph limits of the
parameters `m`, `n`, `λ` to those of `n`, `m`, `-λ`, if the wall `t = π` is closed.
-/
import HalfStrip.LocalCut

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The reflection of the strip. -/
noncomputable def flip (p : ℝ × ℝ) : ℝ × ℝ := (p.1, Real.pi - p.2)

theorem flip_flip (p : ℝ × ℝ) : flip (flip p) = p := Prod.ext rfl (sub_sub_cancel _ _)

theorem contDiff_flip : ContDiff ℝ ∞ flip := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

theorem flip_mem {p : ℝ × ℝ} (hp : p ∈ closedStrip) : flip p ∈ closedStrip :=
  ⟨hp.1, sub_nonneg.2 hp.2.2, sub_le_self _ hp.2.1⟩

theorem measurePreserving_flip_volume : MeasurePreserving flip volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume Real.pi)

theorem measurePreserving_flip : MeasurePreserving flip (volume.restrict strip) (volume.restrict strip) := by
  have h := measurePreserving_flip_volume.restrict_preimage measurableSet_strip
  have e : flip ⁻¹' strip = strip := by
    ext p; simp only [flip, strip, mem_preimage, mem_prod, mem_Ioi, mem_Ioo, sub_pos, sub_lt_self_iff]; tauto
  rwa [e] at h

theorem dist_flip_zero (p : ℝ × ℝ) : dist (flip p) (0, 0) = dist p (0, Real.pi) := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [flip, sub_zero]; rw [abs_sub_comm Real.pi]

theorem dist_flip_pi (p : ℝ × ℝ) : dist (flip p) (0, Real.pi) = dist p (0, 0) := by
  rw [← dist_flip_zero, flip_flip]

theorem potential_flip (m n lam c : ℝ) (p : ℝ × ℝ) : potential n m (-lam) c p = -potential m n lam c (flip p) := by
  simp only [potential, flip, Real.sin_pi_sub, Real.cos_pi_sub, sub_neg_eq_add, ← sub_eq_add_neg]; ring

theorem stripL_flip (m n lam c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stripL n m (-lam) c (fun p => F (flip p)) p = -stripL m n lam c F (flip p) := by
  have h : ∀ s, deriv (fun t => F (flip (s, t))) p.2 = -deriv (fun t => F (s, t)) (Real.pi - p.2) := fun s =>
    deriv_comp_const_sub (f := fun t => F (s, t)) Real.pi p.2
  rw [stripL, stripL, potential_flip]
  simp only [h, deriv.fun_neg]
  simp only [flip]; ring

/-- The composition with the reflection, on `H`. -/
theorem exists_flip_op : ∃ R : H ≃L[ℝ] H, (∀ u, R u =ᵐ[volume.restrict strip] fun p => u (flip p)) ∧ ∀ u, R (R u) = u := by
  let R := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ flip measurePreserving_flip
  have h1 : ∀ u : H, R u =ᵐ[volume.restrict strip] fun p => u (flip p) := fun u => Lp.coeFn_compMeasurePreserving u measurePreserving_flip
  have h2 : ∀ u : H, R (R u) = u := fun u => Lp.ext (by
    filter_upwards [h1 (R u), measurePreserving_flip.quasiMeasurePreserving.ae (h1 u)] with p h3 h4
    rw [h3, h4, flip_flip])
  exact ⟨ContinuousLinearEquiv.equivOfInverse R.toContinuousLinearMap R.toContinuousLinearMap h2 h2, h1, h2⟩

/-- The integral over a box at the wall `t = π` is the integral of the reflected function over a box at `t = 0`. -/
theorem flip_box {f : ℝ × ℝ → ℝ} {s t : ℝ} (ht : t ∈ Icc 0 Real.pi) (hf : IntegrableOn f (box s Real.pi)) :
    IntegrableOn (fun p => f (flip p)) (box s t) ∧
      ∫ p in box s t, f (flip p) = (∫ p in box s Real.pi, f p) - ∫ p in box s (Real.pi - t), f p := by
  have hsub : box s (Real.pi - t) ⊆ box s Real.pi := box_mono le_rfl (sub_le_self _ ht.1)
  have hae : (box s Real.pi \ box s (Real.pi - t) : Set (ℝ × ℝ)) =ᵐ[volume] flip ⁻¹' box s t := by
    filter_upwards [ae_snd_ne (Real.pi - t), ae_snd_ne Real.pi] with p h1 h2
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h3 : Real.pi - t < p.2 := not_le.1 fun h3 => h.2 ⟨h.1.1, h.1.2.1, h3⟩
      exact ⟨h.1.1, sub_pos.2 (lt_of_le_of_ne h.1.2.2 h2), by simp only [flip]; linarith⟩
    · have h3 : 0 < Real.pi - p.2 := h.2.1
      have h4 : Real.pi - p.2 ≤ t := h.2.2
      have h5 : Real.pi - t < p.2 := lt_of_le_of_ne (by linarith) (Ne.symm h1)
      exact ⟨⟨h.1, by linarith [ht.2], by linarith⟩, fun h6 => absurd h6.2.2 (not_le.2 h5)⟩
  have hmp := measurePreserving_flip_volume
  have hem : MeasurableEmbedding flip :=
    (MeasurableEquiv.mk ⟨flip, flip, flip_flip, flip_flip⟩ hmp.measurable hmp.measurable).measurableEmbedding
  have e2 : flip ⁻¹' (flip ⁻¹' box s t) = box s t := by ext p; simp only [mem_preimage, flip_flip]
  constructor
  · have := (hmp.integrableOn_comp_preimage hem (f := f) (s := flip ⁻¹' box s t)).2
      ((hf.mono_set sdiff_subset).congr_set_ae hae.symm)
    rwa [e2] at this
  · have := hmp.setIntegral_preimage_emb hem f (flip ⁻¹' box s t)
    rw [e2] at this
    rw [this, ← setIntegral_congr_set hae, setIntegral_sdiff (measurableSet_box _ _) hf hsub]

theorem InDomain.flip {m n lam c : ℝ} {q q' : H × H} (hq : InDomain m n lam c True q)
    (h1 : q'.1 =ᵐ[volume.restrict strip] fun p => q.1 (flip p)) (h2 : q'.2 =ᵐ[volume.restrict strip] fun p => -q.2 (flip p)) :
    InDomain n m (-lam) c True q' := by
  have hpi := Real.pi_pos
  obtain ⟨F, a1, a2, a3, a4, a5, ⟨α, hα, C, a6⟩, a7⟩ := hq
  refine ⟨fun p => F (Corner.flip p), a1.comp contDiff_flip.continuous.continuousOn fun p hp => flip_mem hp, ?_,
    fun t ht => a3 _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, fun s hs => ?_, fun _ s hs => ?_,
    ⟨α, hα, C, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩, fun s t hs ht => ?_⟩
  · filter_upwards [h1, measurePreserving_flip.quasiMeasurePreserving.ae a2] with p h3 h4
    rw [h3, h4]
  · simp only [Corner.flip, sub_zero]; exact a5 trivial s hs
  · simp only [Corner.flip, sub_self]; exact a4 s hs
  · rw [← dist_flip_pi] at h ⊢; exact (a6 _ (flip_mem hp)).2 h
  · rw [← dist_flip_zero] at h ⊢; exact (a6 _ (flip_mem hp)).1 h
  · set f : ℝ × ℝ → ℝ := fun p => q.2 p - potential m n lam c p * F p with hf
    obtain ⟨i1, e1⟩ := a7 s Real.pi hs ⟨hpi.le, le_rfl⟩
    obtain ⟨i2, e2⟩ := a7 s (Real.pi - t) hs ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    obtain ⟨i3, e3⟩ := flip_box ht i1
    have hae : ∀ᵐ p ∂volume.restrict (Ioc 0 s ×ˢ Ioc 0 t), -f (Corner.flip p) =
        q'.2 p - potential n m (-lam) c p * F (Corner.flip p) := by
      filter_upwards [ae_mono ((Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl).trans (restrict_box_le s)) h2] with p h3
      rw [h3, potential_flip]; simp only [hf]; ring
    refine ⟨i3.neg.congr hae, ?_⟩
    rw [← integral_congr_ae hae, integral_neg]
    change F (s, Real.pi - t) = _
    rw [a5 trivial s hs] at e1
    have e4 : ∫ p in Ioc 0 s ×ˢ Ioc 0 t, f (Corner.flip p) = _ := e3
    rw [e4, e2]
    simp only [box] at *
    linarith

theorem IsCore.flip {F : ℝ × ℝ → ℝ} (hF : IsCore True F) : IsCore True fun p => F (Corner.flip p) := by
  obtain ⟨b1, ⟨s₀, b2⟩, ⟨r, hr, b3⟩, b4, b5, b6⟩ := hF
  refine ⟨b1.comp contDiff_flip, ⟨s₀, fun p hp h => b2 _ (flip_mem hp) h⟩, ⟨r, hr, fun p hp h => b3 _ (flip_mem hp) ?_⟩,
    fun t ht => b4 _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, fun s hs => ?_, fun _ s hs => ?_⟩
  · rw [dist_flip_zero, dist_flip_pi]; exact h.symm
  · simp only [Corner.flip, sub_zero]; exact b6 trivial s hs
  · simp only [Corner.flip, sub_self]; exact b5 s hs

/-- The reflection sends graph limits to graph limits. -/
theorem flip_mem_stripGraph {m n lam c : ℝ} {T : (H × H) →L[ℝ] (H × H)}
    (h1 : ∀ q, (T q).1 =ᵐ[volume.restrict strip] fun p => q.1 (flip p)) (h2 : ∀ q, (T q).2 =ᵐ[volume.restrict strip] fun p => -q.2 (flip p))
    {q : H × H} (hq : q ∈ stripGraph m n lam c True) : T q ∈ stripGraph n m (-lam) c True := by
  have h : stripGraph m n lam c True ≤ (stripGraph n m (-lam) c True).comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
    rintro q ⟨F, hF, h3, h4⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, IsCore.flip hF, ?_, ?_⟩)
    · filter_upwards [h1 q, measurePreserving_flip.quasiMeasurePreserving.ae h3] with p h5 h6
      exact h5.trans h6
    · filter_upwards [h2 q, measurePreserving_flip.quasiMeasurePreserving.ae h4] with p h5 h6
      refine h5.trans ?_
      rw [h6, stripL_flip]
  exact h hq

end HalfStrip.Corner
