/-
"Which Wave at Zero?" (`masses.tex`), Section 2, the left end: the weak form of `2 G_{st} + V G = K` against the test functions. The proof is that of
`PhaseRule.LinearTest` with a general right side.
-/
import PhaseRule.LinearTestWeak

namespace ZeroWaves.LocG

open MeasureTheory Filter Topology Set HalfStrip HalfStrip.Corner PhaseRule.LinearTest
open scoped ContDiff

/-- The data: `2 G_{st} + V G = K`. -/
structure PG (V : ℝ × ℝ → ℝ) (closed : Prop) (G K Gs : ℝ × ℝ → ℝ) : Prop where
  dG : ∀ p ∈ Dm, HasDerivAt (fun s => G (s, p.2)) (Gs p) p.1
  dGt : ∀ p ∈ Dm, HasDerivAt (fun t => Gs (p.1, t)) ((K p - V p * G p) / 2) p.2
  cG : ContinuousOn G Dm
  cF : ContinuousOn K Dm
  cGs : ContinuousOn Gs Dm
  free : ¬closed → ∀ s, 0 < s → G (s, Real.pi) = 0

variable {m n lam c : ℝ} {F G Gs : ℝ × ℝ → ℝ} {closed : Prop}

/-- The weak form of `ℒ* G = σ F`. -/
theorem PG.weak (P : PG (potential m n lam c) closed G F Gs) {φ : ℝ × ℝ → ℝ} (hφ : IsCore closed φ) :
    ∫ p in strip, stripL m n lam c φ p * G p = ∫ p in strip, φ p * F p := by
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
  have hH : ContinuousOn (fun p => (F p - potential m n lam c p * G p) / 2) Dm :=
    (P.cF.sub (cont_potential.mul P.cG)).div_const 2
  have k1 := contOn_mul cM.continuous.continuousOn P.cG hr M2
  have k2 := contOn_mul ct.continuous.continuousOn P.cGs hr t2
  have k3 := contOn_mul c0.continuous.continuousOn hH hr c2
  have k4 : ContinuousOn (fun p => φ p * F p) closedStrip := contOn_mul c0.continuous.continuousOn P.cF hr c2
  have k12 : ContinuousOn (fun p => M p * G p + φt p * Gs p) closedStrip := k1.add k2
  have k23 : ContinuousOn (fun p => φt p * Gs p + φ p * ((F p - potential m n lam c p * G p) / 2)) closedStrip := k2.add k3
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
  have i2 : ∫ p in box S Real.pi, (φt p * Gs p + φ p * ((F p - potential m n lam c p * G p) / 2)) = 0 := by
    have hi := integrableOn_box_of_cont k23 S
    rw [IntegrableOn, restrict_box_eq] at hi
    rw [restrict_box_eq, integral_prod _ hi]
    have : ∀ᵐ s ∂volume.restrict (Ioc 0 S), ∫ t in Ioc 0 Real.pi,
        (φt (s, t) * Gs (s, t) + φ (s, t) * ((F (s, t) - potential m n lam c (s, t) * G (s, t)) / 2)) = 0 := by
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
        2 * (φt p * Gs p + φ p * ((F p - potential m n lam c p * G p) / 2)) + φ p * F p := fun p => by rw [hL]; ring
    have j1 : Integrable (fun p => 2 * (M p * G p + φt p * Gs p)) (volume.restrict (box S Real.pi)) := (integrableOn_box_of_cont k12 S).const_mul 2
    have j2 : Integrable (fun p => 2 * (φt p * Gs p + φ p * ((F p - potential m n lam c p * G p) / 2))) (volume.restrict (box S Real.pi)) :=
      (integrableOn_box_of_cont k23 S).const_mul 2
    have j3 : Integrable (fun p => φ p * F p) (volume.restrict (box S Real.pi)) := integrableOn_box_of_cont k4 S
    simp only [e]
    rw [integral_add (j1.sub' j2) j3, integral_sub j1 j2, integral_const_mul, integral_const_mul, i1, i2]
    ring
  · simp only [c1 p (strip_sub hp).1 (hSs.trans h).le, zero_mul]
  · have hp' := (strip_sub hp).1
    simp only [hL, M1 p hp' (hSs.trans h), c1 p hp' (hSs.trans h).le]; ring


end ZeroWaves.LocG
