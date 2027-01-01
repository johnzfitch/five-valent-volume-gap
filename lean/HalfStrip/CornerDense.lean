/-
The corner with two zero traces, part 10: the a priori estimate for all elements of the weighted space, by density.
-/
import HalfStrip.CornerApriori

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

theorem dprim_bump {k : ℕ} {s t : ℝ} {p : ℝ × ℝ} (hp : p ∈ quad) :
    dprim (fun p => bump k s p.1 * bump k t p.2) p = bumpPrim k s p.1 * bumpPrim k t p.2 := by
  have h1 : (0 : ℝ) ≤ p.1 := le_of_lt hp.1
  have h2 : (0 : ℝ) ≤ p.2 := le_of_lt hp.2
  rw [dprim, restrict_box_eq, integral_prod_mul (bump k s) (bump k t), bumpPrim, bumpPrim, intervalIntegral.integral_of_le h1,
    intervalIntegral.integral_of_le h2]

theorem dprim_congr_quad {h h' : ℝ × ℝ → ℝ} (hh : ∀ᵐ p ∂volume.restrict quad, h p = h' p) (p : ℝ × ℝ) : dprim h p = dprim h' p :=
  dprim_congr (S := p.1) (T := p.2) (ae_box hh _ _) le_rfl le_rfl

/-- **The a priori estimate.** -/
theorem apriori (m : ℕ) {ε γ₁ γ₂ : ℝ} (hε : 0 < ε) (h1 : 0 < γ₁) (h2 : γ₁ ≤ γ₂) (h3 : γ₂ < 1 / 2) {h : ℝ × ℝ → ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict quad)) (hh : ∫⁻ p in quad, ENNReal.ofReal (den (wt ε γ₁ γ₂) p * h p ^ 2) < ⊤) :
    ∫⁻ p in quad, ENNReal.ofReal (den (wt ε γ₁ γ₂) p * h p ^ 2) ≤ ENNReal.ofReal (aC m γ₁ γ₂) *
      ∫⁻ p in quad, ENNReal.ofReal (den (wt ε γ₁ γ₂) p * (h p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * dprim h p)) ^ 2) := by
  have hw := wt_isWt2 hε.le h1 h2 h3
  set w := wt ε γ₁ γ₂ with hwd
  set κ : ℝ := 4 * (m : ℝ) ^ 2 - 1 with hκ
  obtain ⟨A, hA⟩ := hw.exists_op
  set P : Submodule ℝ (Lp ℝ 2 (nu w)) :=
    Submodule.span ℝ (range fun x : ℕ × ℝ × ℝ => (hw.memLp_bump x.1 x.2.1 x.2.2).toLp _) with hP
  have hC : 0 ≤ aC m γ₁ γ₂ := by unfold aC; positivity
  set S : Set (Lp ℝ 2 (nu w)) := {u | ‖u‖ ≤ √(aC m γ₁ γ₂) * ‖u - κ • A u‖} with hS
  have hSc : IsClosed S := isClosed_le continuous_norm (continuous_const.mul (continuous_id.sub (A.continuous.const_smul κ)).norm)
  have hrep : ∀ u : Lp ℝ 2 (nu w), (u - κ • A u : Lp ℝ 2 (nu w)) =ᵐ[nu w] fun p => u p - κ * (cw p * dprim u p) := fun u => by
    filter_upwards [Lp.coeFn_sub u (κ • A u), Lp.coeFn_smul κ (A u), hA u] with p a1 a2 a3
    rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, smul_eq_mul]
  have hio : ∀ (u : Lp ℝ 2 (nu w)) S T, IntegrableOn u (box S T) := fun u S T => hw.integrableOn (Lp.memLp u) S T
  -- the elements of the span are smooth functions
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
  have hnorm : ∀ u v : Lp ℝ 2 (nu w), ∫⁻ p, ENNReal.ofReal (u p ^ 2) ∂nu w ≤ ENNReal.ofReal (aC m γ₁ γ₂) * ∫⁻ p, ENNReal.ofReal (v p ^ 2) ∂nu w ↔
      ‖u‖ ≤ √(aC m γ₁ γ₂) * ‖v‖ := fun u v => by
    rw [← eLpNorm_two_sq (Lp.aestronglyMeasurable u), ← eLpNorm_two_sq (Lp.aestronglyMeasurable v)]
    nth_rw 1 [← Real.sq_sqrt hC]
    rw [ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← mul_pow, ENNReal.pow_le_pow_left_iff two_ne_zero, Lp.norm_def, Lp.norm_def,
      ← ENNReal.toReal_ofReal (Real.sqrt_nonneg (aC m γ₁ γ₂)), ← ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top u) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top v))]
  have key : ∀ u : Lp ℝ 2 (nu w), u ∈ S ↔ ∫⁻ p in quad, ENNReal.ofReal (den w p * u p ^ 2) ≤ ENNReal.ofReal (aC m γ₁ γ₂) *
      ∫⁻ p in quad, ENNReal.ofReal (den w p * (u p - κ * (cw p * dprim u p)) ^ 2) := fun u => by
    have m1 := hw.aesm (Lp.aestronglyMeasurable (u - κ • A u))
    rw [hS, mem_ofPred_eq, ← hnorm, hw.lintegral (hw.aesm (Lp.aestronglyMeasurable u)), hw.lintegral m1]
    have : ∫⁻ p in quad, ENNReal.ofReal (den w p * (u - κ • A u : Lp ℝ 2 (nu w)) p ^ 2) =
        ∫⁻ p in quad, ENNReal.ofReal (den w p * (u p - κ * (cw p * dprim u p)) ^ 2) :=
      lintegral_congr_ae ((hw.ae_iff.1 (hrep u)).mono fun p hp => by simp only [hp])
    rw [this]
  have hsub : (P : Set (Lp ℝ 2 (nu w))) ⊆ S := fun u hu => by
    obtain ⟨h, G, a1, a2, a3⟩ := hspan u hu
    have a2 := hw.ae_iff.1 a2
    rw [key]
    have e1 : ∫⁻ p in quad, ENNReal.ofReal (den w p * u p ^ 2) = ∫⁻ p in quad, ENNReal.ofReal (den w p * h p ^ 2) :=
      lintegral_congr_ae (a2.mono fun p hp => by simp only [hp])
    have e2 : ∫⁻ p in quad, ENNReal.ofReal (den w p * (u p - κ * (cw p * dprim u p)) ^ 2) =
        ∫⁻ p in quad, ENNReal.ofReal (den w p * (h p - κ * (cw p * G p)) ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [a2, ae_restrict_mem measurableSet_quad] with p b1 b2
      rw [b1, a3 p b2]
    rw [e1, e2]
    exact a1.estimate hε h1 h2 h3
  have htop : P.topologicalClosure = ⊤ := hw.top_of_bumps (Submodule.isClosed_topologicalClosure _) fun k s t =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(k, s, t), rfl⟩)
  have hall : ∀ u : Lp ℝ 2 (nu w), u ∈ S := fun u => by
    have : u ∈ closure (P : Set (Lp ℝ 2 (nu w))) := by
      rw [← Submodule.topologicalClosure_coe, htop]; exact mem_univ u
    exact closure_minimal hsub hSc this
  have hL : MemLp h 2 (nu w) := (hw.memLp_iff hm).2 hh
  have h5 := hw.ae_iff.1 hL.coeFn_toLp
  have h6 := (key _).1 (hall (hL.toLp h))
  have e1 : ∫⁻ p in quad, ENNReal.ofReal (den w p * hL.toLp h p ^ 2) = ∫⁻ p in quad, ENNReal.ofReal (den w p * h p ^ 2) :=
    lintegral_congr_ae (h5.mono fun p hp => by simp only [hp])
  have e2 : ∫⁻ p in quad, ENNReal.ofReal (den w p * (hL.toLp h p - κ * (cw p * dprim (hL.toLp h) p)) ^ 2) =
      ∫⁻ p in quad, ENNReal.ofReal (den w p * (h p - κ * (cw p * dprim h p)) ^ 2) :=
    lintegral_congr_ae (h5.mono fun p hp => by simp only [hp, dprim_congr_quad h5 p])
  rwa [e1, e2] at h6

end HalfStrip.Corner
