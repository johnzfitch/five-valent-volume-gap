/-
Test pairs as functionals, and small facts of linear algebra for the curves of joint pairs.
-/
import Separation.GroEig

namespace Separation.Gro

open ContinuousLinearMap Module HalfStrip Filter Topology Set Separation.Fam

/-- The pairing of two pairs. -/
noncomputable def Fn : (H × H) →L[ℝ] (H × H) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun p z : H × H => inner ℝ z.1 p.1 + inner ℝ z.2 p.2) (fun p q z => by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun c p z => by simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul]; ring) (fun p z w => by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun c p z => by simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring)) 2 fun p z => by
      simp only [LinearMap.mk₂_apply, Real.norm_eq_abs]
      have h1 := (abs_real_inner_le_norm z.1 p.1).trans (mul_le_mul (norm_fst_le z) (norm_fst_le p) (norm_nonneg _) (norm_nonneg _))
      have h2 := (abs_real_inner_le_norm z.2 p.2).trans (mul_le_mul (norm_snd_le z) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _))
      refine (abs_add_le _ _).trans ?_
      linarith

lemma Fn_apply (p z : H × H) : Fn p z = inner ℝ z.1 p.1 + inner ℝ z.2 p.2 := rfl

/-- The joint pairs for the level `σ` and the value `μ`. -/
def Jo {Φ : Type*} (Γ : Submodule ℝ (H × H)) (σ : ℝ) (q d : Φ → H × H) (μ : ℝ) : Set (H × H) := {z | z ∈ Eg Γ σ ∧ ∀ φ, Fn (d φ) z = μ * Fn (q φ) z}

/-- An eigenvector in the span of eigenvectors: one of them has the same value. -/
lemma pick_eig {V : Type*} [AddCommGroup V] [Module ℝ V] {M : V →ₗ[ℝ] V} {S : Set V} (hS : ∀ s ∈ S, ∃ μ : ℝ, M s = μ • s) {u : V} (hu : u ∈ Submodule.span ℝ S) (hu0 : u ≠ 0) {μ : ℝ}
    (hμ : M u = μ • u) : ∃ s ∈ S, s ≠ 0 ∧ M s = μ • s := by
  by_contra! hn
  have h1 : Submodule.span ℝ S ≤ ⨆ κ, ⨆ _ : κ ≠ μ, End.eigenspace M κ := Submodule.span_le.2 fun s hs => by
    obtain ⟨κ, hκ⟩ := hS s hs
    by_cases h0 : s = 0
    · rw [h0]; exact Submodule.zero_mem _
    · refine Submodule.mem_iSup_of_mem κ (Submodule.mem_iSup_of_mem ?_ (End.mem_eigenspace_iff.2 hκ))
      rintro rfl; exact hn s hs h0 hκ
  exact hu0 (Submodule.disjoint_def.1 ((End.eigenspaces_iSupIndep M) μ) u (End.mem_eigenspace_iff.2 hμ) (h1 hu))

/-- Functionals that separate the points are all functionals. -/
lemma dual_all {V Φ : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup Φ] [Module ℝ Φ] (L : Φ →ₗ[ℝ] Dual ℝ V) (h : ∀ u, (∀ φ, L φ u = 0) → u = 0) :
    Function.Surjective L := by
  have h1 : (LinearMap.range L).dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).2 fun u hu => h u fun φ => (Submodule.mem_dualCoannihilator u).1 hu _ ⟨φ, rfl⟩
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range L)
  rw [h1, finrank_bot, add_zero] at h2
  have h3 : Module.finrank ℝ (Dual ℝ V) = Module.finrank ℝ V := Subspace.dual_finrank_eq
  exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (h2.trans h3.symm))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The map `u ↦ ∑ ⟪Z u, p_j⟫ b_j`. -/
noncomputable def rd {ι : Type*} [Fintype ι] (b : ι → V) (Z : V →L[ℝ] H × H) (p : ι → H × H) : V →L[ℝ] V := ∑ j, ((Fn (p j)) ∘L Z).smulRight (b j)

lemma rd_apply {ι : Type*} [Fintype ι] (b : ι → V) (Z : V →L[ℝ] H × H) (p : ι → H × H) (u : V) : rd b Z p u = ∑ j, Fn (p j) (Z u) • b j := by
  simp [rd, sum_apply]

lemma rd_an {ι : Type*} [Fintype ι] (b : ι → V) {Z : ℝ → V →L[ℝ] H × H} {p : ℝ → ι → H × H} (hZ : AnalyticAt ℝ Z 0) (hp : ∀ j, AnalyticAt ℝ (fun t => p t j) 0) :
    AnalyticAt ℝ (fun t => rd b (Z t) (p t)) 0 := by
  unfold rd
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  have h1 : AnalyticAt ℝ (fun t => Fn (p t j)) 0 := (Fn.analyticAt _).comp (hp j)
  have h2 : AnalyticAt ℝ (fun t => (Fn (p t j)) ∘L Z t) 0 := an_comp h1 hZ
  exact ((((ContinuousLinearMap.smulRightL ℝ V V).flip (b j)).analyticAt _).comp h2)

end Separation.Gro
