/-
The two facts about the joint pairs of the strip in terms of the trace: the conjugate of the trace, and the dimension of the space for one value `μ`.
-/
import Separation.GroOne

namespace Separation.Lab

open MeasureTheory Set Filter Topology HalfStrip Separation.Walls PhaseRule PhaseRule.LinearTest Separation.Rep Separation.Cauchy Separation.Ext Matrix Complex
  Separation.Copy Separation.Gro Separation.WeakEq

variable {m dn : ℕ} {lam : ℤ}

/-- The trace for the parameter of a joint pair. -/
noncomputable def Tr0 (m dn : ℕ) (lam : ℤ) (L σ μ : ℝ) : ℂ := Connection.TR m (dn / 2) lam one_pos (Real.exp (-L)) (EE m dn lam L σ μ)

lemma odd_comb (C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ) (F : Fin 2 → ℂ → ℂ) (r t : ℝ) (p : ℝ × ℝ) : r * odd C₁ F p + t * odd C₂ F p = odd ((r : ℂ) • C₁ + (t : ℂ) • C₂) F p ∧
    r * even C₁ F p + t * even C₂ F p = even ((r : ℂ) • C₁ + (t : ℂ) • C₂) F p := by
  have h : ∀ w, fm ((r : ℂ) • C₁ + (t : ℂ) • C₂) F w = r * fm C₁ F w + t * fm C₂ F w := fun w => by
    unfold fm Herm.bf
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  unfold odd even
  simp only [h, add_re, re_ofReal_mul]
  constructor <;> ring

lemma odd_zero (F : Fin 2 → ℂ → ℂ) (p : ℝ × ℝ) : odd (0 : Matrix (Fin 2) (Fin 2) ℂ) F p = 0 ∧ even (0 : Matrix (Fin 2) (Fin 2) ℂ) F p = 0 := by
  have := odd_comb 0 0 F 0 0 p
  simp only [ofReal_zero, zero_smul, add_zero, zero_mul] at this
  exact ⟨this.1.symm, this.2.symm⟩

lemma zero_ae {z : H × H} {σ : ℝ} (hσ : 0 < σ) (h1 : ∀ᵐ p, p ∈ strip → z.1 p = 0) (h2 : ∀ᵐ p, p ∈ strip → σ⁻¹ * z.2 p = 0) : z = 0 := by
  have ms := Tst.isOpen_strip.measurableSet
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [(ae_restrict_iff' ms).2 h1, Lp.coeFn_zero ℝ 2 (volume.restrict strip)] with p b1 b2
    rw [b1]; exact b2.symm
  · filter_upwards [(ae_restrict_iff' ms).2 h2, Lp.coeFn_zero ℝ 2 (volume.restrict strip)] with p b1 b2
    rw [(mul_eq_zero.1 b1).resolve_left (inv_ne_zero hσ.ne')]; exact b2.symm

/-- **The conjugate of the trace.** -/
theorem Tr0_conj (hpar : (lam - dn) % 2 = 0) {L σ μ : ℝ} (hσ : 0 < σ) (h : JP m dn lam L σ μ) : (starRingEnd ℂ) (Tr0 m dn lam L σ μ) = (((-1 : ℝ) ^ dn : ℝ) : ℂ) * Tr0 m dn lam L σ μ := by
  obtain ⟨z, hz, hz0⟩ := h
  obtain ⟨F, hF⟩ := CornerZ.exists_bas m (dn / 2) lam (cL L ^ 2) (EE m dn lam L σ μ)
  obtain ⟨C, h1, h2, h3⟩ := pair_at hpar hσ hz hz0 hF
  have := One.test_conj one_pos hF h1 (by
    rintro rfl
    refine hz0 (zero_ae hσ ?_ ?_)
    · filter_upwards [h2] with p hp hs using (hp hs).trans (odd_zero F p).1
    · filter_upwards [h3] with p hp hs using (hp hs).trans (odd_zero F p).2)
  rw [cL_sq] at this
  exact this

/-- **One pair for each value `μ`.** -/
theorem Tr0_one (hpar : (lam - dn) % 2 = 0) {L σ μ : ℝ} (hσ : 0 < σ) (t0 : Tr0 m dn lam L σ μ ≠ 0) (t4 : Tr0 m dn lam L σ μ ^ 2 ≠ 4) {z z' : H × H} (hz : z ∈ JS m dn lam (cL L) σ μ) (hz' : z' ∈ JS m dn lam (cL L) σ μ) :
    ¬ LinearIndependent ℝ ![z, z'] := by
  intro hi
  have n1 : z ≠ 0 := hi.ne_zero 0
  have n2 : z' ≠ 0 := hi.ne_zero 1
  obtain ⟨F, hF⟩ := CornerZ.exists_bas m (dn / 2) lam (cL L ^ 2) (EE m dn lam L σ μ)
  obtain ⟨C, h1, h2, h3⟩ := pair_at hpar hσ hz n1 hF
  obtain ⟨C', h1', h2', h3'⟩ := pair_at hpar hσ hz' n2 hF
  unfold Tr0 at t0 t4
  rw [← cL_sq] at t0 t4
  obtain ⟨r, t, hrt, h0⟩ := One.test_one one_pos hF h1 h1' t0 t4
  have e : ∀ (u v : H), (r • u + t • v : H) =ᵐ[volume.restrict strip] fun p => r * u p + t * v p := fun u v => by
    filter_upwards [Lp.coeFn_add (r • u) (t • v), Lp.coeFn_smul r u, Lp.coeFn_smul t v] with p h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]; rfl
  have ms := Tst.isOpen_strip.measurableSet
  have hz : r • z + t • z' = 0 := zero_ae hσ (by
    filter_upwards [(ae_restrict_iff' ms).1 (e z.1 z'.1), h2, h2'] with p a1 a2 a3 hs
    have := a1 hs
    rw [a2 hs, a3 hs, (odd_comb C C' F r t p).1, h0, (odd_zero F p).1] at this
    exact this) (by
    filter_upwards [(ae_restrict_iff' ms).1 (e z.2 z'.2), h3, h3'] with p a1 a2 a3 hs
    have k : (r • z + t • z').2 p = r * z.2 p + t * z'.2 p := a1 hs
    have k2 := (odd_comb C C' F r t p).2
    rw [← a2 hs, ← a3 hs, h0, (odd_zero F p).2] at k2
    rw [k, ← k2]; ring)
  obtain ⟨k1, k2⟩ := LinearIndependent.pair_iff.1 hi r t hz
  exact hrt (Prod.ext k1 k2)

end Separation.Lab
