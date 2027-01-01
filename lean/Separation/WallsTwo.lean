/-
The forward half of "Completeness of Separation": the traces of the wave at the walls `t = 0`, `s = 0`, and at the closed wall `t = π`, as relations of one matrix.
-/
import Separation.Walls

namespace Separation.Walls

open MeasureTheory Set Filter Topology HalfStrip Separation.Tst Separation.JointLim Separation.WeakEq PhaseRule PhaseRule.LinearTest Separation.Rep Separation.Cauchy Separation.Ext ComplexConjugate Matrix Complex Separation.Copy Separation.TestLine

variable {m n lam c σ μ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {cl : Prop} {x y : H}

/-- The two parts of the form. -/
noncomputable def odd (C : Matrix (Fin 2) (Fin 2) ℂ) (F : Fin 2 → ℂ → ℂ) (p : ℝ × ℝ) : ℝ := ((fm C F (wc (rf p))).re - (fm C F (wc p)).re) / 2
noncomputable def even (C : Matrix (Fin 2) (Fin 2) ℂ) (F : Fin 2 → ℂ → ℂ) (p : ℝ × ℝ) : ℝ := ((fm C F (wc (rf p))).re + (fm C F (wc p)).re) / 2

lemma strip_closure : closure strip = closedStrip := by
  unfold strip closedStrip; rw [closure_prod_eq, closure_Ioi, closure_Ioo Real.pi_pos.ne]

lemma re_at (hF : Basis m n lam (c ^ 2) E F) (C : Matrix (Fin 2) (Fin 2) ℂ) {p : ℝ × ℝ} (h : wc p ∈ Om) : ContinuousAt (fun p => (fm C F (wc p)).re) p :=
  continuous_re.continuousAt.comp (((fm_cont hF C).continuousAt (isOpen_Om.mem_nhds h)).comp continuous_wc.continuousAt)

/-- A trace at a boundary point. -/
lemma trace (hF : Basis m n lam (c ^ 2) E F) {C C' : Matrix (Fin 2) (Fin 2) ℂ} {F₀ : ℝ × ℝ → ℝ} (h0 : ContinuousOn F₀ closedStrip)
    (h : ∀ᵐ p, p ∈ strip → F₀ p = ((fm C' F (wc (rf p))).re - (fm C F (wc p)).re) / 2) {p : ℝ × ℝ} (hp : p ∈ closedStrip) (h1 : wc p ∈ Om) (h2 : wc (rf p) ∈ Om) :
    F₀ p = ((fm C' F (wc (rf p))).re - (fm C F (wc p)).re) / 2 := by
  have hs : strip ⊆ closedStrip := by rw [← strip_closure]; exact subset_closure
  have r2 : ∀ {q : ℝ × ℝ}, wc (rf q) ∈ Om → ContinuousAt (fun p => (fm C' F (wc (rf p))).re) q := fun hq => (re_at hF C' hq).comp rf_cont.continuousAt
  have hsub : ∀ q ∈ strip, wc (rf q) ∈ Om := fun q hq => lstrip_sub (by rw [lstrip, mem_preimage, rf_rf]; exact hq)
  have e : EqOn F₀ (fun p => ((fm C' F (wc (rf p))).re - (fm C F (wc p)).re) / 2) strip :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' Tst.isOpen_strip.measurableSet).2 h) Tst.isOpen_strip (h0.mono hs)
      fun q hq => (((r2 (hsub q hq)).sub (re_at hF C (strip_sub hq))).div_const 2).continuousWithinAt
  have hne : (𝓝[strip] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [strip_closure]; exact hp)
  refine tendsto_nhds_unique ((h0 p hp).mono hs) (((((r2 h2).sub (re_at hF C h1)).div_const 2).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with q hq using (e hq).symm

/-- **One matrix**, with the relations of the walls. -/
theorem exists_one (hc : 0 < c) (hE0 : E.im ≠ 0) (hF : Basis m n lam (c ^ 2) E F) {C C' : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.IsHermitian) (hC' : C'.IsHermitian)
    (h1 : ∀ᵐ p, p ∈ strip → σ⁻¹ * y p - x p = (fm C F (wc p)).re) (h2 : ∀ᵐ p, p ∈ strip → σ⁻¹ * y p + x p = (fm C' F (wc (rf p))).re)
    {z : H} (hD : InDomain m n lam c cl (x, z)) {R M : Matrix (Fin 2) (Fin 2) ℂ} (hR : ∀ w ∈ Lo, ∀ a, F a (-w) = R.mulVec (fun b => F b w) a)
    (hM : ∀ w ∈ Rp, ∀ a, F a (w + 2 * Real.pi * I) = M.mulVec (fun b => F b w) a) :
    (∀ᵐ p, p ∈ strip → x p = odd C F p) ∧ (∀ᵐ p, p ∈ strip → σ⁻¹ * y p = even C F p) ∧ R.conjTranspose * C * R = C ∧ (cl → M.conjTranspose * C * M = C) := by
  obtain ⟨F₀, a1, a2, a3, a4, a5, -, -⟩ := hD
  have a2' := (ae_restrict_iff' Tst.isOpen_strip.measurableSet).1 a2
  have h3 : ∀ᵐ p, p ∈ strip → F₀ p = ((fm C' F (wc (rf p))).re - (fm C F (wc p)).re) / 2 := by
    filter_upwards [h1, h2, a2'] with p e1 e2 e3 hp
    rw [← e3 hp, ← e1 hp, ← e2 hp]; ring
  have ext : ∀ {C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ}, C₁.IsHermitian → C₂.IsHermitian → ∀ w w', (fm C₁ F w).re = (fm C₂ F w').re → fm C₁ F w = fm C₂ F w' := fun g1 g2 w w' h => Complex.ext h (by rw [fm_im g1, fm_im g2])
  have hpi := Real.pi_pos
  have mR : ∀ s t : ℝ, 0 < s → wc (s, t) ∈ Om := fun s t hs => Rp_sub (by simpa [Rp, wc] using hs)
  obtain rfl : C = C' := eq_of_low hF hE0 fun s hs => by
    have := trace hF a1 h3 (p := (s, 0)) ⟨hs.le, le_rfl, hpi.le⟩ (mR s 0 hs) (mR s _ hs)
    rw [a4 s hs.le] at this
    have e : wc (rf (s, 0)) = s ∧ wc (s, 0) = s := by simp [wc, rf]
    rw [e.1, e.2] at this
    exact ext hC hC' _ _ (by linarith)
  refine ⟨?_, ?_, half_of_left hF hE0 hR fun t ht => ?_, fun hcl => ?_⟩
  · filter_upwards [h1, h2] with p e1 e2 hp
    unfold odd; rw [← e1 hp, ← e2 hp]; ring
  · filter_upwards [h1, h2] with p e1 e2 hp
    unfold even; rw [← e1 hp, ← e2 hp]; ring
  · have e : wc (rf (0, t)) = -(t * I) ∧ wc (0, t) = t * I := by simp [wc, rf]
    have := trace hF a1 h3 (p := (0, t)) ⟨mem_Ici.2 le_rfl, ht.1.le, ht.2.le⟩ (by rw [e.2]; exact Up_sub (by simpa [Up] using ht)) (by rw [e.1]; exact Lo_sub (by simpa [Lo, and_comm] using ht))
    rw [a3 t ⟨ht.1.le, ht.2.le⟩, e.1, e.2] at this
    exact ext hC hC _ _ (by linarith)
  · have := turn_of_high hF hc hE0 hM (C := C) (e := 1) (κ := 0) fun s hs => by
      have := trace hF a1 h3 (p := (s, Real.pi)) ⟨hs.le, hpi.le, le_rfl⟩ (mR s _ hs) (mR s _ hs)
      have e : wc (rf (s, Real.pi)) = s - Real.pi * I ∧ wc (s, Real.pi) = s + Real.pi * I := by simp [wc, rf, sub_eq_add_neg]
      rw [a5 hcl s hs.le, e.1, e.2] at this
      rw [one_mul, add_zero]
      exact ext hC hC _ _ (by linarith)
    rwa [one_smul] at this

end Separation.Walls
