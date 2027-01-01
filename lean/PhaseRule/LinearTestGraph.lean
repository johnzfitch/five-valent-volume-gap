/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: a pair with the data of `Prof` gives a singular
value of the closed strip operator.
-/
import PhaseRule.LinearTestWeak

namespace PhaseRule.LinearTest

open MeasureTheory Filter Topology Set HalfStrip HalfStrip.Corner

theorem inner_eq (f g : H) {f' g' : ℝ × ℝ → ℝ} (hf : f =ᵐ[volume.restrict strip] f') (hg : g =ᵐ[volume.restrict strip] g') :
    inner ℝ f g = ∫ p in strip, f' p * g' p := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with p h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

theorem Prof.isSingular {m dn : ℕ} {lam : ℤ} {c σ : ℝ} (hc : 0 < c) {F G Fs Gs : ℝ × ℝ → ℝ}
    (P : Prof (potential m (dn / 2) lam c) σ (Even dn) F G Fs Gs) (h0 : ∃ p ∈ strip, F p ≠ 0) :
    IsSingular (stripGraph m (dn / 2) lam c (Even dn)) σ := by
  obtain ⟨hF, hG⟩ := P.memLp
  have hσG : MemLp (fun p => σ * G p) 2 (volume.restrict strip) := hG.const_mul σ
  have e1 := hF.coeFn_toLp
  have e2 := hσG.coeFn_toLp
  refine ⟨(hF.toLp F, hσG.toLp _), (P.inDomain e1 e2).mem_stripGraph hc, fun h => ?_, ?_⟩
  · obtain ⟨p, hp, hne⟩ := h0
    have h1 : F =ᵐ[volume.restrict strip] fun _ => 0 := by
      have h2 : hF.toLp F = 0 := h
      rw [h2] at e1
      exact e1.symm.trans (Lp.coeFn_zero ℝ 2 _)
    exact hne (Measure.eqOn_open_of_ae_eq h1 (isOpen_Ioi.prod isOpen_Ioo) (P.cF.mono strip_sub) continuousOn_const hp)
  · let K : Submodule ℝ (H × H) :=
      { carrier := {p | inner ℝ p.2 (hσG.toLp _) = σ ^ 2 * inner ℝ p.1 (hF.toLp F)}
        add_mem' := fun {a b} ha hb => by
          simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, inner_add_left] at ha hb ⊢
          rw [ha, hb]; ring
        zero_mem' := by simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, inner_zero_left, mul_zero]
        smul_mem' := fun a p hp => by
          simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left] at hp ⊢
          rw [hp]; ring }
    have hK : IsClosed (K : Set (H × H)) := isClosed_eq (by fun_prop) (by fun_prop)
    have hle : stripGraph m (dn / 2) lam c (Even dn) ≤ K := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun q hq => ?_) hK
      obtain ⟨φ, hφ, h1, h2⟩ := hq
      show inner ℝ q.2 (hσG.toLp _) = σ ^ 2 * inner ℝ q.1 (hF.toLp F)
      rw [inner_eq _ _ h2 e2, inner_eq _ _ h1 e1]
      have h3 := P.weak hφ
      calc ∫ p in strip, stripL m (dn / 2) lam c φ p * (σ * G p) = σ * ∫ p in strip, stripL m (dn / 2) lam c φ p * G p := by
            rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p => by ring)
        _ = _ := by rw [h3]; ring
    exact fun p hp => hle hp

end PhaseRule.LinearTest
