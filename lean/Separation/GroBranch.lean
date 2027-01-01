/-
The curves of joint pairs of the strip as functions of the length `L`.
-/
import Separation.GroJoint
import Separation.Family

namespace Separation.Gro

open HalfStrip Filter Topology Set MeasureTheory Separation.Alg Separation.Shift Separation.Pot Separation.Fam Separation.Assemble Separation.Family

variable {m dn : ℕ} {lam : ℤ}

/-- The part of the strip where the displacement is the identity. -/
def Ob : Set (ℝ × ℝ) := {p | p.1 < 1}

lemma isOpen_Ob : IsOpen Ob := isOpen_lt continuous_fst continuous_const
lemma ne_Ob : (strip ∩ Ob).Nonempty := ⟨(1 / 2, 1), ⟨show (0 : ℝ) < 1 / 2 by norm_num, one_pos, by linarith [Real.pi_gt_three]⟩, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The parameter `c` for the length `L`. -/
noncomputable def cL (L : ℝ) : ℝ := Real.exp (-L / 2)
lemma cL_pos (L : ℝ) : 0 < cL L := Real.exp_pos _
lemma cL_sq (L : ℝ) : cL L ^ 2 = Real.exp (-L) := by rw [cL, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- There is a joint pair at the length `L`, with the level `σ` and the value `μ`. -/
def JP (m dn : ℕ) (lam : ℤ) (L σ μ : ℝ) : Prop := ∃ z ∈ JS m dn lam (cL L) σ μ, z ≠ 0

/-- The displacement does not move the local test functions. -/
lemma mv_cl {η : ℝ} (h : Small η) (φ : Ts Ob) (x : H) : inner ℝ (mv h x) (cl Ob φ) = inner ℝ x (cl Ob φ) := by
  rw [inner_cl, inner_cl]
  refine integral_congr_ae ?_
  filter_upwards [mv_ae h x] with p hp
  rw [hp]
  by_cases h1 : p.1 < 1
  · rw [ph_low h1.le]
  · rw [image_eq_zero_of_notMem_tsupport fun h2 => h1 (φ.2.2.2 h2).2, mul_zero, mul_zero]

/-- The second operator depends analytically on the displacement. -/
lemma an_d (m n lam L : ℝ) (φ : TT Ob) : AnalyticAt ℝ (fun η => qO Ob (aD m n lam (cL (L + η)) Ob φ)) 0 := by
  have hc : AnalyticAt ℝ (fun η : ℝ => cL (L + η)) 0 := by unfold cL; fun_prop
  have key : ∀ ψ : Ts Ob, AnalyticAt ℝ (fun η => cl Ob (aT m n lam (cL (L + η)) ψ)) 0 := fun ψ => by
    have h1 : ∀ c, cl Ob (aT m n lam c ψ) = cl Ob (aT m n lam 0 ψ) + c ^ 2 • cl Ob (mulT (h := fun w => -lam * Complex.cosh w / 2 + lam / 2) (by fun_prop) ψ) +
        c ^ 4 • cl Ob (mulT (h := fun w => -Complex.cosh w ^ 2 / 4 + 1 / 4) (by fun_prop) ψ) := fun c => by
      rw [aT_poly m n lam c]; simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    refine AnalyticAt.congr ?_ (Eventually.of_forall fun η => (h1 (cL (L + η))).symm)
    exact (analyticAt_const.add ((hc.pow 2).smul analyticAt_const)).add ((hc.pow 4).smul analyticAt_const)
  exact (key φ.1).prod (key φ.2)

/-- **The strip has the observables.** -/
theorem obs (hpar : (lam - dn) % 2 = 0) (L : ℝ) {σ₀ : ℝ} (h0 : 0 < σ₀) :
    Obs (Gr m dn lam) L (Xc m dn lam L) (Yc m dn lam L) (fun η => M (aF η)) (fun η => M (bI η)) (fun η => M (ww m (dn / 2) lam (Real.exp (-L)) η))
      (qO Ob) (fun η φ => qO Ob (aD m (dn / 2) lam (cL (L + η)) Ob φ)) σ₀ := by
  refine ⟨disp hpar L, ?_, an_d _ _ _ L, Eventually.of_forall fun η σ hσ => ⟨fin_ES hpar (cL_pos _) hσ, (span_JS hpar (cL_pos (L + η)) hσ).trans (Submodule.span_mono (iUnion_mono fun μ z hz => ⟨hz.1, fun φ => ?_⟩))⟩, ?_⟩
  · filter_upwards [good_ev] with η hg
    refine ⟨mv hg.small, ⟨inn L, mem L, ab hg, ba hg, fun x x' => ?_, fun x y => ?_⟩, fun φ z => ?_⟩
    · rw [M_inner]; exact mv_inner hg.small x x'
    · refine mem_iff hg ?_ ?_ (x, y)
      · rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      · rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    · have h1 : ∀ ψ : TT Ob, Fn (qO Ob ψ) (mv hg.small z.1, mv hg.small z.2) = Fn (qO Ob ψ) z := fun ψ => by
        rw [Fn_apply, Fn_apply]
        exact congrArg₂ (· + ·) (mv_cl hg.small ψ.1 z.1) (mv_cl hg.small ψ.2 z.2)
      exact ⟨h1 φ, h1 _⟩
  · have h1 := hz.2 (in2 Ob φ)
    have h2 : aD m (dn / 2) lam (cL (L + η)) univ (in2 Ob φ) = in2 Ob (aD m (dn / 2) lam (cL (L + η)) Ob φ) :=
      Prod.ext (Subtype.ext ((aT_apply _ _ _ _ _).trans (aT_apply _ _ _ _ _).symm)) (Subtype.ext ((aT_apply _ _ _ _ _).trans (aT_apply _ _ _ _ _).symm))
    rw [h2] at h1
    exact h1
  · exact fun z hz h => (local_JS hpar (cL_pos L) h0 isOpen_Ob ne_Ob).1 z hz h

/-- A level has a joint pair. -/
theorem exists_JP (hpar : (lam - dn) % 2 = 0) {L σ : ℝ} (hσ : 0 < σ) (h : mult m dn lam L σ ≠ 0) : ∃ μ, JP m dn lam L σ μ := by
  by_contra! hn
  have h1 : ∀ μ, ∀ z ∈ JS m dn lam (cL L) σ μ, z = 0 := fun μ z hz => by
    by_contra h2; exact hn μ ⟨z, hz, h2⟩
  have h2 := span_JS (m := m) hpar (cL_pos L) hσ
  have h3 : Submodule.span ℝ (⋃ μ, (JS m dn lam (cL L) σ μ : Set (H × H))) = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro z hz
    obtain ⟨μ, hμ⟩ := mem_iUnion.1 hz
    exact h1 μ z hμ
  rw [h3] at h2
  refine h ?_
  have h4 : Copy.singularSpace (Gr m dn lam L) σ = ⊥ := (Submodule.eq_bot_iff _).2 fun z hz => by
    have e : z = (z.1, σ⁻¹ • σ • z.2) := by rw [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
    have h5 : ((z.1, σ • z.2) : H × H) ∈ ES m dn lam (cL L) σ := (scale hσ).1 (by dsimp only; rw [← e]; exact hz)
    have h6 : ((z.1, σ • z.2) : H × H) = 0 := h2 h5
    obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h6
    exact Prod.ext h7 ((smul_eq_zero.1 h8).resolve_left hσ.ne')
  show Module.finrank ℝ (Copy.singularSpace (Gr m dn lam L) σ) = 0
  rw [h4]; exact finrank_bot ℝ _

/-- **The value `μ` on a branch**: values near `μ₀` occur for all lengths near `L₀` if they occur frequently, and all values are bounded near `L₀`. -/
theorem cross (hpar : (lam - dn) % 2 = 0) {e : ℝ → ℝ} {L₀ : ℝ} (he : AnalyticAt ℝ e L₀) (h0 : 0 < e L₀) :
    (∀ μ₀, (∀ δ > 0, ∃ᶠ L in 𝓝[≠] L₀, ∃ μ, |μ - μ₀| < δ ∧ JP m dn lam L (e L) μ) → ∀ δ > 0, ∀ᶠ L in 𝓝[≠] L₀, ∃ μ, |μ - μ₀| < δ ∧ JP m dn lam L (e L) μ) ∧
      ∃ B : ℝ, ∀ᶠ L in 𝓝 L₀, ∀ μ, JP m dn lam L (e L) μ → |μ| ≤ B := by
  have he' : AnalyticAt ℝ (fun η => e (L₀ + η)) 0 := AnalyticAt.comp (g := e) (f := fun η => L₀ + η) (by rw [add_zero]; exact he) (analyticAt_const.add analyticAt_id)
  obtain ⟨h1, B, h2⟩ := (obs (m := m) hpar L₀ h0).cross h0 he' (by rw [add_zero])
  have pos : ∀ᶠ η in 𝓝 0, 0 < e (L₀ + η) := he'.continuousAt.eventually_const_lt (by show 0 < e (L₀ + 0); rw [add_zero]; exact h0)
  have tr : ∀ᶠ η in 𝓝 0, ∀ μ, JP m dn lam (L₀ + η) (e (L₀ + η)) μ ↔ ∃ z ∈ Jo (Gr m dn lam (L₀ + η)) (e (L₀ + η)) (qO Ob) (fun φ => qO Ob (aD m (dn / 2) lam (cL (L₀ + η)) Ob φ)) μ, z ≠ 0 := by
    filter_upwards [pos] with η hη μ
    constructor
    · rintro ⟨z, hz, hz0⟩
      refine ⟨z, ⟨hz.1, fun φ => ?_⟩, hz0⟩
      have h1 := hz.2 (in2 Ob φ)
      have h2 : aD m (dn / 2) lam (cL (L₀ + η)) univ (in2 Ob φ) = in2 Ob (aD m (dn / 2) lam (cL (L₀ + η)) Ob φ) :=
        Prod.ext (Subtype.ext ((aT_apply _ _ _ _ _).trans (aT_apply _ _ _ _ _).symm)) (Subtype.ext ((aT_apply _ _ _ _ _).trans (aT_apply _ _ _ _ _).symm))
      rw [h2] at h1
      exact h1
    · rintro ⟨z, hz, hz0⟩
      exact ⟨z, (local_JS hpar (cL_pos _) hη isOpen_Ob ne_Ob).2 μ z hz.1 hz.2, hz0⟩
  have m0 : map (fun η => L₀ + η) (𝓝 0) = 𝓝 L₀ := by simp
  have m1 : map (fun η => L₀ + η) (𝓝[≠] 0) = 𝓝[≠] L₀ := by
    simp
  refine ⟨fun μ₀ hf δ hδ => ?_, B, ?_⟩
  · rw [← m1, eventually_map]
    have h3 := h1 μ₀ (fun δ hδ => by
      have h4 := hf δ hδ
      rw [← m1, frequently_map] at h4
      refine (h4.and_eventually (tr.filter_mono nhdsWithin_le_nhds)).mono ?_
      rintro η ⟨⟨μ, a1, a2⟩, a3⟩
      exact ⟨μ, a1, (a3 μ).1 a2⟩) δ hδ
    filter_upwards [h3, tr.filter_mono nhdsWithin_le_nhds] with η ⟨μ, a1, a2⟩ a3 using ⟨μ, a1, (a3 μ).2 a2⟩
  · rw [← m0, eventually_map]
    filter_upwards [h2, tr] with η a1 a2 μ hμ using a1 μ ((a2 μ).1 hμ)

end Separation.Gro
