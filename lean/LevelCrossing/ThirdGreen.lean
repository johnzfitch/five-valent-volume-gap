/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: a singular pair of the cut operator tested against smooth functions that satisfy the boundary
conditions.
-/
import LevelCrossing.ThirdPot
import LevelCrossing.ThirdPrim
import LevelCrossing.ThirdWeak

namespace LevelCrossing.ThirdGreen

open HalfStrip HalfStrip.Tail Set Filter Topology MeasureTheory PhaseRule.LinearTest ThirdPot ThirdProf

theorem memLp_exp {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F Dm) {C : ℝ} (hC : 0 ≤ C) (h : ∀ p ∈ Dm, |F p| ≤ C * Real.exp (-p.1)) :
    MemLp F 2 (volume.restrict strip) := by
  have hs : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  have h1 : MemLp (fun p : ℝ × ℝ => C * Real.exp (-p.1)) 2 (volume.restrict strip) := by
    refine MemLp.const_mul ?_ C
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h2 : Integrable (fun s : ℝ => Real.exp (-2 * s)) (volume.restrict (Ioi 0)) := integrableOn_exp_mul_Ioi (by norm_num) 0
    have h3 := h2.mul_prod (ν := volume.restrict (Ioo 0 Real.pi)) (g := fun _ : ℝ => (1 : ℝ)) (integrable_const _)
    rw [Measure.prod_restrict] at h3
    refine h3.congr (Eventually.of_forall fun p => ?_)
    simp only [mul_one]
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine h1.mono ((hF.mono strip_sub).aestronglyMeasurable hs) ?_
  filter_upwards [ae_restrict_mem hs] with p hp
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact h p (strip_sub hp)

/-- The weak equation for `Ψ` on the whole graph. -/
theorem weak_all {L : ℝ} {Φ Ψ Φs Ψs A B : ℝ × ℝ → ℝ} (D : Data (potT L) (Even 3) Φ Ψ Φs Ψs A B) (hB : ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |B p| ≤ C * Real.exp (-p.1)) :
    ∀ q ∈ gr L, ∫ p in strip, q.2 p * Ψ p = ∫ p in strip, q.1 p * B p := by
  obtain ⟨C, hC, hB⟩ := hB
  have hB := memLp_exp D.cB hC hB
  have hG := D.memLp.2
  have e1 := hB.coeFn_toLp
  have e2 := hG.coeFn_toLp
  let K : Submodule ℝ (H × H) :=
    { carrier := {p | inner ℝ p.2 (hG.toLp _) = inner ℝ p.1 (hB.toLp _)}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, inner_add_left] at ha hb ⊢
        rw [ha, hb]
      zero_mem' := by simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, inner_zero_left]
      smul_mem' := fun a p hp => by
        simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left] at hp ⊢
        rw [hp] }
  have hK : IsClosed (K : Set (H × H)) := isClosed_eq (by fun_prop) (by fun_prop)
  have hle : gr L ≤ K := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun q hq => ?_) hK
    obtain ⟨φ, hφ, h1, h2⟩ := hq
    show inner ℝ q.2 (hG.toLp _) = inner ℝ q.1 (hB.toLp _)
    rw [PhaseRule.LinearTest.inner_eq _ _ h2 e2, PhaseRule.LinearTest.inner_eq _ _ h1 e1]
    exact Data.weak D hφ
  intro q hq
  have h1 : inner ℝ q.2 (hG.toLp _) = inner ℝ q.1 (hB.toLp _) := hle hq
  rwa [PhaseRule.LinearTest.inner_eq _ _ (EventuallyEq.refl _ _) e2, PhaseRule.LinearTest.inner_eq _ _ (EventuallyEq.refl _ _) e1] at h1

theorem green {L σ : ℝ} {F G : H} (h : CutPair L σ F G) {Φ Ψ Φs Ψs A B : ℝ × ℝ → ℝ} (D : Data (potT L) (Even 3) Φ Ψ Φs Ψs A B)
    (hB : ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |B p| ≤ C * Real.exp (-p.1)) :
    (∫ p in strip, (A p + (cutV L p - potT L p) * Φ p) * G p = σ * ∫ p in strip, Φ p * F p) ∧
      ∫ p in strip, (σ * G p - (cutV L p - potT L p) * F p) * Ψ p = ∫ p in strip, F p * B p := by
  constructor
  · obtain ⟨C, hC, hA⟩ := D.size
    have hA := memLp_exp D.cA hC hA
    have hF := D.memLp.1
    have e1 := hF.coeFn_toLp
    have e2 := hA.coeFn_toLp
    have h1 := h.adj (hF.toLp _, hA.toLp _) ((D.inDomain e1 e2).mem_stripGraph (Real.exp_pos _))
    refine (integral_congr_ae ?_).trans (h1.trans ?_)
    · filter_upwards [e1, e2] with p a b
      simp only [a, b]
    · congr 1
      refine integral_congr_ae ?_
      filter_upwards [e1] with p a
      simp only [a]
  · obtain ⟨y, h1, h2⟩ := h.mem
    rw [← weak_all D hB _ h1]
    refine integral_congr_ae ?_
    filter_upwards [h2] with p a
    simp only [a]

end LevelCrossing.ThirdGreen
