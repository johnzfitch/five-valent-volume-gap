/-
Two commuting analytic families `T t`, `M t` on a finite-dimensional space with common eigenvectors: a value `e t` of `T` that has frequently a common eigenvector with the value of `M` near `μ₀`
has one for all `t ≠ 0` near `0`. No inner product of the families is needed.
-/
import Separation.PencilSplit
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

namespace Separation.Label

open Filter Topology Module Separation.Pencil

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The common eigenvectors span the space. -/
def Joint (T M : V →L[ℝ] V) : Prop := Submodule.span ℝ {u | ∃ θ μ : ℝ, T u = θ • u ∧ M u = μ • u} = ⊤

/-- A common eigenvector for `e` and a value of `M` near `μ₀`. -/
def Has (T M : V →L[ℝ] V) (e μ₀ δ : ℝ) : Prop := ∃ u, u ≠ 0 ∧ T u = e • u ∧ ∃ μ, |μ - μ₀| < δ ∧ M u = μ • u

lemma det_an {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {A : ℝ → W →L[ℝ] W} (hA : AnalyticAt ℝ A 0) :
    AnalyticAt ℝ (fun t => LinearMap.det (A t : W →ₗ[ℝ] W)) 0 := by
  classical
  let b := Module.finBasis ℝ W
  have h : ∀ t, LinearMap.det (A t : W →ₗ[ℝ] W) = ∑ σ : Equiv.Perm (Fin (finrank ℝ W)), Equiv.Perm.sign σ • ∏ i, b.coord (σ i) (A t (b i)) := fun t => by
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    simp [LinearMap.toMatrix_apply]
  simp only [h]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  have h2 : AnalyticAt ℝ (fun t => ∏ i, b.coord (σ i) (A t (b i))) 0 := Finset.analyticAt_fun_prod _ fun i _ => by
    have h3 : AnalyticAt ℝ (fun t => A t (b i)) 0 := ((ContinuousLinearMap.apply ℝ W (b i)).analyticAt _).comp hA
    exact ((LinearMap.toContinuousLinearMap (b.coord (σ i))).analyticAt _).comp h3
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h3 | h3
  · simpa [h3] using h2
  · simpa [h3] using h2.fun_neg

/-- An analytic family of operators that is frequently singular is singular. -/
lemma singular {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {A : ℝ → W →L[ℝ] W} (hA : AnalyticAt ℝ A 0)
    (h : ∃ᶠ t in 𝓝[≠] 0, ∃ u, u ≠ 0 ∧ A t u = 0) : ∀ᶠ t in 𝓝 0, ∃ u, u ≠ 0 ∧ A t u = 0 := by
  have key : ∀ t, (∃ u, u ≠ 0 ∧ A t u = 0) ↔ LinearMap.det (A t : W →ₗ[ℝ] W) = 0 := fun t => by
    rw [← not_iff_not]
    constructor
    · intro h1 h2
      have h3 := LinearMap.bot_lt_ker_of_det_eq_zero h2
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 h3.ne'
      exact h1 ⟨u, hu0, hu⟩
    · rintro h1 ⟨u, hu0, hu⟩
      exact hu0 ((LinearMap.equivOfDetNeZero _ h1).injective (by simpa using hu))
  simp only [key] at h ⊢
  exact (det_an hA).frequently_zero_iff_eventually_zero.1 h

section
variable {T M : V →L[ℝ] V}

lemma Joint.comm (h : Joint T M) (x : V) : T (M x) = M (T x) := by
  have hx : x ∈ Submodule.span ℝ {u | ∃ θ μ : ℝ, T u = θ • u ∧ M u = μ • u} := by rw [h]; trivial
  induction hx using Submodule.span_induction with
  | mem u hu => obtain ⟨θ, μ, h1, h2⟩ := hu; rw [h2, map_smul, h1, map_smul, h2, smul_comm]
  | zero => simp
  | add x y _ _ h1 h2 => simp [h1, h2]
  | smul a x _ h1 => simp [h1]

lemma Joint.iSup (h : Joint T M) : ⨆ μ : ℝ, End.eigenspace (M : V →ₗ[ℝ] V) μ = ⊤ := by
  rw [eq_top_iff, ← h, Submodule.span_le]
  rintro u ⟨θ, μ, -, h2⟩
  exact Submodule.mem_iSup_of_mem μ (End.mem_eigenspace_iff.2 h2)

/-- The kernel and the range of `M - μ₀` span the space. -/
lemma Joint.sup (h : Joint T M) (μ₀ : ℝ) (x : V) : ∃ k w : V, M k = μ₀ • k ∧ x = k + (M w - μ₀ • w) := by
  have hx : x ∈ Submodule.span ℝ {u | ∃ θ μ : ℝ, T u = θ • u ∧ M u = μ • u} := by rw [h]; trivial
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨θ, μ, -, h2⟩ := hu
    by_cases hμ : μ = μ₀
    · exact ⟨u, 0, hμ ▸ h2, by simp⟩
    · refine ⟨0, (μ - μ₀)⁻¹ • u, by simp, ?_⟩
      rw [map_smul, h2, smul_comm μ₀, ← smul_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hμ), one_smul, zero_add]
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨k, w, a, b⟩ := h1
    obtain ⟨k', w', a', b'⟩ := h2
    exact ⟨k + k', w + w', by rw [map_add, a, a', smul_add], by rw [b, b', map_add, smul_add]; abel⟩
  | smul a x _ h1 =>
    obtain ⟨k, w, c, b⟩ := h1
    exact ⟨a • k, a • w, by rw [map_smul, c, smul_comm], by rw [b, map_smul, smul_add, smul_sub, smul_comm a μ₀]⟩

end

/-- `(w, k) ↦ (M - μ) w - J k` on `R × K`. -/
noncomputable def bl (K R : Submodule ℝ V) (M : V →L[ℝ] V) (μ : ℝ) (J : K →L[ℝ] V) : (R × K) →L[ℝ] V :=
  ((M - μ • ContinuousLinearMap.id ℝ V) ∘L R.subtypeL) ∘L .fst ℝ R K - J ∘L .snd ℝ R K

lemma bl_apply (K R : Submodule ℝ V) (M : V →L[ℝ] V) (μ : ℝ) (J : K →L[ℝ] V) (z : R × K) : bl K R M μ J z = (M z.1 - μ • (z.1 : V)) - J z.2 := rfl

/-- The range of `M - μ`. -/
def rg (M : V →L[ℝ] V) (μ : ℝ) : Submodule ℝ V := LinearMap.range ((M - μ • ContinuousLinearMap.id ℝ V : V →L[ℝ] V) : V →ₗ[ℝ] V)

lemma bl_bij [FiniteDimensional ℝ V] {T M : V →L[ℝ] V} (h : Joint T M) (μ : ℝ) :
    Function.Bijective (bl (eig M μ) (rg M μ) M μ (eig M μ).subtypeL) ∧ Disjoint (eig M μ) (rg M μ) := by
  have hd : finrank ℝ (rg M μ × eig M μ) = finrank ℝ V := by
    rw [finrank_prod]
    exact LinearMap.finrank_range_add_finrank_ker _
  have hs : Function.Surjective (bl (eig M μ) (rg M μ) M μ (eig M μ).subtypeL) := fun x => by
    obtain ⟨k, w, h1, h2⟩ := h.sup μ x
    obtain ⟨k', w', h1', h2'⟩ := h.sup μ w
    refine ⟨(⟨M w' - μ • w', w', rfl⟩, ⟨-k, ?_⟩), ?_⟩
    · show M (-k) - μ • (-k) = 0
      rw [map_neg, h1, smul_neg, sub_self]
    · rw [bl_apply, h2]
      have h3 : M w - μ • w = M (M w' - μ • w') - μ • (M w' - μ • w') := by
        conv_lhs => rw [h2', map_add, h1', smul_add]
        abel
      show M (M w' - μ • w') - μ • (M w' - μ • w') - (-k) = _
      rw [← h3]; abel
  refine ⟨⟨((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (bl (eig M μ) (rg M μ) M μ (eig M μ).subtypeL : (rg M μ × eig M μ) →ₗ[ℝ] V)) hd).2 hs), hs⟩, ?_⟩
  have htop : eig M μ ⊔ rg M μ = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨k, w, h1, h2⟩ := h.sup μ x
    rw [h2]
    exact Submodule.add_mem_sup (show M k - μ • k = 0 by rw [h1, sub_self]) ⟨w, rfl⟩
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq (eig M μ) (rg M μ)
  rw [htop, finrank_top] at h5
  rw [finrank_prod] at hd
  exact disjoint_iff.2 (Submodule.finrank_eq_zero.1 (by omega))

end Separation.Label
