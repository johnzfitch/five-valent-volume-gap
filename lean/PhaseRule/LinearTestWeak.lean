/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: `⟪ℒ φ, G⟫ = σ ⟪φ, F⟫` for the test functions
`φ`, by two integrations by parts.
-/
import PhaseRule.LinearTestDouble

namespace PhaseRule.LinearTest

open MeasureTheory Filter Topology Set HalfStrip HalfStrip.Corner
open scoped ContDiff

theorem closure_strip : closure strip = closedStrip := by
  rw [strip, closure_prod_eq, closure_Ioi, closure_Ioo Real.pi_pos.ne, closedStrip]

/-- The derivatives of a function that vanishes on an open part of the closed strip vanish there. -/
theorem fderiv_zero {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h : ∀ p ∈ closedStrip, p ∈ U → A p = 0) (v : ℝ × ℝ) :
    ∀ p ∈ closedStrip, p ∈ U → fderiv ℝ A p v = 0 := by
  have hs : IsOpen strip := isOpen_Ioi.prod isOpen_Ioo
  have hc : Continuous fun p => fderiv ℝ A p v := (hA.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : U ∩ strip ⊆ {p | fderiv ℝ A p v = 0} := fun p hp => by
    have h2 : A =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(hU.inter hs).mem_nhds hp] with q hq using h q (closure_strip ▸ subset_closure hq.2) hq.1
    show fderiv ℝ A p v = 0
    rw [h2.fderiv_eq]; simp
  intro p hp hpU
  have h2 : p ∈ closure (U ∩ strip) := hU.inter_closure ⟨hpU, closure_strip ▸ hp⟩
  exact closure_minimal h1 (isClosed_eq hc continuous_const) h2

theorem hasDerivAt_fst {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (s t : ℝ) : HasDerivAt (fun s => A (s, t)) (fderiv ℝ A (s, t) (1, 0)) s :=
  ((hA.differentiable (by simp)) (s, t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

theorem hasDerivAt_snd {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (s t : ℝ) : HasDerivAt (fun t => A (s, t)) (fderiv ℝ A (s, t) (0, 1)) t :=
  ((hA.differentiable (by simp)) (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

theorem contDiff_partial {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (v : ℝ × ℝ) : ContDiff ℝ ∞ fun p => fderiv ℝ A p v :=
  (hA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- An integral over the strip of a function that vanishes for large `s`. -/
theorem strip_box {f : ℝ × ℝ → ℝ} {S : ℝ} (h : ∀ p ∈ strip, S < p.1 → f p = 0) : ∫ p in strip, f p = ∫ p in box S Real.pi, f p := by
  have hms : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  rw [← integral_indicator hms, ← integral_indicator (measurableSet_box _ _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_snd_ne Real.pi] with p hp
  by_cases h1 : p ∈ strip
  · rw [show strip.indicator f p = f p from indicator_of_mem h1 f]
    rcases le_or_gt p.1 S with h2 | h2
    · rw [indicator_of_mem (show p ∈ box S Real.pi from ⟨⟨h1.1, h2⟩, h1.2.1, h1.2.2.le⟩)]
    · rw [indicator_of_notMem (fun h3 : p ∈ box S Real.pi => absurd h3.1.2 (not_le.2 h2)), h p h1 h2]
  · rw [show strip.indicator f p = 0 from indicator_of_notMem h1 f,
      indicator_of_notMem (fun h3 : p ∈ box S Real.pi => h1 ⟨h3.1.1, h3.2.1, lt_of_le_of_ne h3.2.2 hp⟩)]

theorem integrableOn_box_of_cont {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f closedStrip) (S : ℝ) : IntegrableOn f (box S Real.pi) :=
  ((hf.mono (prod_mono Icc_subset_Ici_self le_rfl)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 S ×ˢ Icc 0 Real.pi))).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

variable {m n lam c : ℝ} {F G Fs Gs : ℝ × ℝ → ℝ} {σ : ℝ} {closed : Prop}

/-- The weak form of `ℒ* G = σ F`. -/
theorem Prof.weak (P : Prof (potential m n lam c) σ closed F G Fs Gs) {φ : ℝ × ℝ → ℝ} (hφ : IsCore closed φ) :
    ∫ p in strip, stripL m n lam c φ p * G p = σ * ∫ p in strip, φ p * F p := by
  obtain ⟨c0, ⟨s₀, c1⟩, ⟨r, hr, c2⟩, c3, c4, c5⟩ := hφ
  set S := max s₀ 0 + 1 with hSd
  have hS : 0 < S := by have := le_max_right s₀ 0; linarith
  have hSs : s₀ < S := by have := le_max_left s₀ 0; linarith
  let φt : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (0, 1)
  let M : ℝ × ℝ → ℝ := fun p => fderiv ℝ φt p (1, 0)
  have ct : ContDiff ℝ ∞ φt := contDiff_partial c0 _
  have cM : ContDiff ℝ ∞ M := contDiff_partial ct _
  -- the supports
  have hU : IsOpen {p : ℝ × ℝ | dist p (0, 0) < r ∨ dist p (0, Real.pi) < r} :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).union (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hU' : IsOpen {p : ℝ × ℝ | s₀ < p.1} := isOpen_lt continuous_const continuous_fst
  have t2 : ∀ p ∈ closedStrip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → φt p = 0 := fderiv_zero c0 hU c2 _
  have M2 : ∀ p ∈ closedStrip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → M p = 0 := fderiv_zero ct hU t2 _
  have t1 : ∀ p ∈ closedStrip, s₀ < p.1 → φt p = 0 := fderiv_zero c0 hU' (fun p hp h => c1 p hp (le_of_lt h)) _
  have M1 : ∀ p ∈ closedStrip, s₀ < p.1 → M p = 0 := fderiv_zero ct hU' t1 _
  have hL : ∀ p, stripL m n lam c φ p = 2 * M p + potential m n lam c p * φ p := fun p => by
    have h1 : (fun s => deriv (fun t => φ (s, t)) p.2) = fun s => φt (s, p.2) := funext fun s => (hasDerivAt_snd c0 s p.2).deriv
    rw [stripL, h1, (hasDerivAt_fst ct p.1 p.2).deriv]
  -- continuous products
  have hH : ContinuousOn (fun p => (σ * F p - potential m n lam c p * G p) / 2) Dm :=
    ((P.cF.const_mul σ).sub (cont_potential.mul P.cG)).div_const 2
  have k1 := contOn_mul cM.continuous.continuousOn P.cG hr M2
  have k2 := contOn_mul ct.continuous.continuousOn P.cGs hr t2
  have k3 := contOn_mul c0.continuous.continuousOn hH hr c2
  have k4 : ContinuousOn (fun p => φ p * F p) closedStrip := c0.continuous.continuousOn.mul P.contF
  have k12 : ContinuousOn (fun p => M p * G p + φt p * Gs p) closedStrip := k1.add k2
  have k23 : ContinuousOn (fun p => φt p * Gs p + φ p * ((σ * F p - potential m n lam c p * G p) / 2)) closedStrip := k2.add k3
  have hpi := Real.pi_pos.le
  -- first integration, in `s`
  have i1 : ∫ p in box S Real.pi, (M p * G p + φt p * Gs p) = 0 := by
    have hi := integrableOn_box_of_cont k12 S
    rw [IntegrableOn, restrict_box_eq] at hi
    rw [restrict_box_eq, integral_prod_symm _ hi]
    have : ∀ᵐ t ∂volume.restrict (Ioc 0 Real.pi), ∫ s in Ioc 0 S, (M (s, t) * G (s, t) + φt (s, t) * Gs (s, t)) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume Real.pi)] with t ht ht'
      have hto : t ∈ Ioo 0 Real.pi := ⟨ht.1, lt_of_le_of_ne ht.2 ht'⟩
      rw [← intervalIntegral.integral_of_le hS.le, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => φt (s, t) * G (s, t))
        (fun s hs => ?_) (ContinuousOn.intervalIntegrable ?_)]
      · have e1 : φt (S, t) = 0 := t1 _ ⟨hS.le, ht.1.le, ht.2⟩ hSs
        have e2 : φt (0, t) = 0 := by
          refine (hasDerivAt_snd c0 0 t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
          filter_upwards [Ioo_mem_nhds hto.1 hto.2] with x hx using c3 x ⟨hx.1.le, hx.2.le⟩
        rw [e1, e2]; ring
      · rw [uIcc_of_le hS.le]
        exact k12.comp (f := fun s : ℝ => (s, t)) (by fun_prop) fun s hs => ⟨hs.1, ht.1.le, ht.2⟩
      · rw [uIcc_of_le hS.le] at hs
        exact (hasDerivAt_fst ct s t).mul (P.dG _ (mem_Dm_of_Ioo hs.1 hto))
    rw [integral_congr_ae this, integral_zero]
  -- second integration, in `t`
  have i2 : ∫ p in box S Real.pi, (φt p * Gs p + φ p * ((σ * F p - potential m n lam c p * G p) / 2)) = 0 := by
    have hi := integrableOn_box_of_cont k23 S
    rw [IntegrableOn, restrict_box_eq] at hi
    rw [restrict_box_eq, integral_prod _ hi]
    have : ∀ᵐ s ∂volume.restrict (Ioc 0 S), ∫ t in Ioc 0 Real.pi,
        (φt (s, t) * Gs (s, t) + φ (s, t) * ((σ * F (s, t) - potential m n lam c (s, t) * G (s, t)) / 2)) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [← intervalIntegral.integral_of_le hpi, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => φ (s, t) * Gs (s, t))
        (fun t ht => ?_) (ContinuousOn.intervalIntegrable ?_)]
      · have e1 : φ (s, Real.pi) * Gs (s, Real.pi) = 0 := by
          by_cases hcl : closed
          · rw [c5 hcl s hs.1.le, zero_mul]
          · have : Gs (s, Real.pi) = 0 := by
              refine (P.dG _ (mem_Dm_of_pos hs.1 ⟨hpi, le_rfl⟩)).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_)
              filter_upwards [Ioi_mem_nhds hs.1] with x hx using P.free hcl x hx
            rw [this, mul_zero]
        rw [e1, c4 s hs.1.le]; ring
      · rw [uIcc_of_le hpi]
        exact k23.comp (f := fun t : ℝ => (s, t)) (by fun_prop) fun t ht => ⟨hs.1.le, ht⟩
      · rw [uIcc_of_le hpi] at ht
        exact (hasDerivAt_snd c0 s t).mul (P.dGt _ (mem_Dm_of_pos hs.1 ht))
    rw [integral_congr_ae this, integral_zero]
  rw [strip_box (S := S) (f := fun p => stripL m n lam c φ p * G p) fun p hp h => ?_, strip_box (S := S) (f := fun p => φ p * F p) fun p hp h => ?_]
  · have e : ∀ p, stripL m n lam c φ p * G p = 2 * (M p * G p + φt p * Gs p) -
        2 * (φt p * Gs p + φ p * ((σ * F p - potential m n lam c p * G p) / 2)) + σ * (φ p * F p) := fun p => by rw [hL]; ring
    have j1 : Integrable (fun p => 2 * (M p * G p + φt p * Gs p)) (volume.restrict (box S Real.pi)) := (integrableOn_box_of_cont k12 S).const_mul 2
    have j2 : Integrable (fun p => 2 * (φt p * Gs p + φ p * ((σ * F p - potential m n lam c p * G p) / 2))) (volume.restrict (box S Real.pi)) :=
      (integrableOn_box_of_cont k23 S).const_mul 2
    have j3 : Integrable (fun p => σ * (φ p * F p)) (volume.restrict (box S Real.pi)) := (integrableOn_box_of_cont k4 S).const_mul σ
    simp only [e]
    rw [integral_add (j1.sub' j2) j3, integral_sub j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, i1, i2]
    ring
  · simp only [c1 p (strip_sub hp).1 (hSs.trans h).le, zero_mul]
  · have hp' := (strip_sub hp).1
    simp only [hL, M1 p hp' (hSs.trans h), c1 p hp' (hSs.trans h).le]; ring

end PhaseRule.LinearTest
