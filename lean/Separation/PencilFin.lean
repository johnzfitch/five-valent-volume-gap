/-
Analytic perturbation theory: the reduction to the finite-dimensional kernel keeps the pencil symmetric.
-/
import Separation.PencilSplit
import Separation.PencilSum

namespace Separation.Pencil

open Filter Topology Set ContinuousLinearMap
open scoped ContDiff

variable {G V : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A symmetric operator. -/
def Sy {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (A : G →L[ℝ] G) : Prop := ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)

open Classical in
/-- Near `t = 0` the values of the pencil near `θ₀` are `n` analytic functions, with multiplicity. -/
def Br {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (A B : ℝ → G →L[ℝ] G) (θ₀ : ℝ) (n : ℕ) : Prop :=
  ∃ e : Fin n → ℝ → ℝ, (∀ i, AnalyticAt ℝ (e i) 0 ∧ e i 0 = θ₀) ∧ ∃ ε > 0, ∀ᶠ t in 𝓝 0, ∀ θ, |θ - θ₀| < ε → Module.finrank ℝ (ker (A t) (B t) θ) = (Finset.univ.filter fun i => e i t = θ).card

/-- A positive form stays positive. -/
theorem pos_near {A : ℝ → V →L[ℝ] V} (hA : ContinuousAt A 0) (h0 : ∀ x, x ≠ 0 → 0 < inner ℝ (A 0 x) x) : ∀ᶠ t in 𝓝 0, ∀ x, x ≠ 0 → 0 < inner ℝ (A t x) x := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  obtain ⟨κ, hκ, h1⟩ : ∃ κ > 0, ∀ x ∈ Metric.sphere (0 : V) 1, κ ≤ inner ℝ (A 0 x) x := by
    rcases (Metric.sphere (0 : V) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact hx.elim⟩
    · obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne (f := fun x => inner ℝ (A 0 x) x) (by fun_prop)
      exact ⟨_, h0 y (by rintro rfl; simp at hy), fun x hx => hm hx⟩
  filter_upwards [Metric.continuousAt_iff'.1 hA κ hκ] with t ht x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : κ * ‖x‖ ^ 2 ≤ inner ℝ (A 0 x) x := by
    have := h1 (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
    rw [map_smul, inner_smul_left, inner_smul_right] at this
    have e : κ * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ * (‖x‖⁻¹ * inner ℝ (A 0 x) x)) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
    rwa [show (‖x‖⁻¹ * (‖x‖⁻¹ * inner ℝ (A 0 x) x)) * ‖x‖ ^ 2 = inner ℝ (A 0 x) x by field_simp] at e
  have h3 : |inner ℝ ((A t - A 0) x) x| ≤ ‖A t - A 0‖ * ‖x‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := (A t - A 0).le_opNorm x
    nlinarith
  rw [dist_eq_norm] at ht
  have h4 : inner ℝ (A t x) x = inner ℝ (A 0 x) x + inner ℝ ((A t - A 0) x) x := by rw [← inner_add_left, sub_apply]; congr 1; abel
  have h5 : ‖A t - A 0‖ * ‖x‖ ^ 2 < κ * ‖x‖ ^ 2 := by gcongr
  rw [h4]; linarith [neg_abs_le (inner ℝ ((A t - A 0) x) x)]

/-- In finite dimensions each value is isolated. -/
theorem isolated_fin {A B : V →L[ℝ] V} (hA : Sy A) (hB : Sy B) (hp : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x) (θ : ℝ) : Isolated A B θ := by
  refine ⟨hA, hB, inferInstance, fun x _ => hp x, fun y hy => ?_⟩
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let D : V →ₗ[ℝ] V := (B - θ • A : V →L[ℝ] V)
  have hD : LinearMap.adjoint D = D := by
    symm; rw [LinearMap.eq_adjoint_iff]
    intro x y
    show inner ℝ ((B - θ • A) x) y = inner ℝ x ((B - θ • A) y)
    simp only [sub_apply, smul_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hA x y, hB x y]; rfl
  have h1 : y ∈ (LinearMap.ker D)ᗮ := hy
  rw [LinearMap.orthogonal_ker, hD] at h1
  exact h1

/-- The adjoint as a real linear map. -/
noncomputable def adj (K G : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] : (K →L[ℝ] G) →L[ℝ] (G →L[ℝ] K) :=
  LinearMap.mkContinuous { toFun := fun f => ContinuousLinearMap.adjoint f, map_add' := fun f g => map_add _ f g, map_smul' := fun r f => by simp } 1 fun f => by simp

/-- **The reduction.** -/
theorem reduce {A B : ℝ → G →L[ℝ] G} (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0) (sA : ∀ᶠ t in 𝓝 0, Sy (A t)) (sB : ∀ᶠ t in 𝓝 0, Sy (B t)) {θ₀ : ℝ} (h : Isolated (A 0) (B 0) θ₀) {n : ℕ}
    (H : ∀ a b : ℝ → ker (A 0) (B 0) θ₀ →L[ℝ] ker (A 0) (B 0) θ₀, AnalyticAt ℝ a 0 → AnalyticAt ℝ b 0 → (∀ᶠ t in 𝓝 0, Sy (a t)) → (∀ᶠ t in 𝓝 0, Sy (b t)) → (∀ x, x ≠ 0 → 0 < inner ℝ (a 0 x) x) →
      b 0 = θ₀ • a 0 → Br a b θ₀ n) : Br A B θ₀ n := by
  obtain ⟨J, Θ, Ja, Θa, J0, Θ0, he, ε, hε, hk⟩ := split hA hB h
  have := h.fin
  have hJ : ∀ (T : G →L[ℝ] G) (t : ℝ) (u v : (ker (A 0) (B 0) θ₀)), inner ℝ ((adj (ker (A 0) (B 0) θ₀) G (J t) ∘L T ∘L J t) u) v = inner ℝ (T (J t u)) (J t v) := fun T t u v =>
    ContinuousLinearMap.adjoint_inner_left (J t) v (T (J t u))
  have an : ∀ {T : ℝ → G →L[ℝ] G}, AnalyticAt ℝ T 0 → AnalyticAt ℝ (fun t => adj (ker (A 0) (B 0) θ₀) G (J t) ∘L T t ∘L J t) 0 := fun hT => by
    have j1 : AnalyticAt ℝ (fun t => adj (ker (A 0) (B 0) θ₀) G (J t)) 0 := ((adj (ker (A 0) (B 0) θ₀) G).analyticAt _).comp Ja
    exact (j1.contDiffAt.clm_comp ((hT.contDiffAt (n := ω)).clm_comp Ja.contDiffAt)).analyticAt
  have sy : ∀ {T : ℝ → G →L[ℝ] G}, (∀ᶠ t in 𝓝 0, Sy (T t)) → ∀ᶠ t in 𝓝 0, Sy (adj (ker (A 0) (B 0) θ₀) G (J t) ∘L T t ∘L J t) := fun hT => by
    filter_upwards [hT] with t ht u v
    rw [hJ, ht, real_inner_comm, ← hJ, real_inner_comm]
  have p0 : ∀ x : (ker (A 0) (B 0) θ₀), x ≠ 0 → 0 < inner ℝ ((adj (ker (A 0) (B 0) θ₀) G (J 0) ∘L A 0 ∘L J 0) x) x := fun x hx => by
    rw [hJ, J0]; exact h.pos _ x.2 fun h0 => hx (Subtype.ext h0)
  have b0 : adj (ker (A 0) (B 0) θ₀) G (J 0) ∘L B 0 ∘L J 0 = θ₀ • (adj (ker (A 0) (B 0) θ₀) G (J 0) ∘L A 0 ∘L J 0) := by
    ext1 u
    have h1 : B 0 (J 0 u) = θ₀ • A 0 (J 0 u) := by rw [J0]; exact mem_ker.1 u.2
    show adj (ker (A 0) (B 0) θ₀) G (J 0) (B 0 (J 0 u)) = θ₀ • adj (ker (A 0) (B 0) θ₀) G (J 0) (A 0 (J 0 u))
    rw [h1, map_smul]
  obtain ⟨e, e1, ε', hε', e2⟩ := H _ _ (an hA) (an hB) (sy sA) (sy sB) p0 b0
  refine ⟨e, e1, min ε ε', lt_min hε hε', ?_⟩
  filter_upwards [he, hk, e2, pos_near (an hA).continuousAt p0] with t t1 t2 t3 t4 θ hθ
  rw [t2 θ (hθ.trans_le (min_le_left _ _)), ← t3 θ (hθ.trans_le (min_le_right _ _))]
  suffices eig (Θ t) θ = ker (adj (ker (A 0) (B 0) θ₀) G (J t) ∘L A t ∘L J t) (adj (ker (A 0) (B 0) θ₀) G (J t) ∘L B t ∘L J t) θ by rw [this]
  ext u
  have key : (adj (ker (A 0) (B 0) θ₀) G (J t) ∘L B t ∘L J t) u - θ • (adj (ker (A 0) (B 0) θ₀) G (J t) ∘L A t ∘L J t) u = (adj (ker (A 0) (B 0) θ₀) G (J t) ∘L A t ∘L J t) ((Θ t - θ • ContinuousLinearMap.id ℝ (ker (A 0) (B 0) θ₀)) u) := by
    show adj (ker (A 0) (B 0) θ₀) G (J t) (B t (J t u)) - θ • adj (ker (A 0) (B 0) θ₀) G (J t) (A t (J t u)) = adj (ker (A 0) (B 0) θ₀) G (J t) (A t (J t (Θ t u - θ • u)))
    rw [t1, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul]
  rw [mem_ker, ← sub_eq_zero, key]
  constructor
  · intro h0
    show (adj (ker (A 0) (B 0) θ₀) G (J t) ∘L A t ∘L J t) ((Θ t - θ • ContinuousLinearMap.id ℝ (ker (A 0) (B 0) θ₀)) u) = 0
    rw [show (Θ t - θ • ContinuousLinearMap.id ℝ (ker (A 0) (B 0) θ₀)) u = 0 from h0, map_zero]
  · intro h0
    by_contra hne
    have h9 : inner ℝ ((adj (ker (A 0) (B 0) θ₀) G (J t) ∘L A t ∘L J t) ((Θ t - θ • ContinuousLinearMap.id ℝ (ker (A 0) (B 0) θ₀)) u)) ((Θ t - θ • ContinuousLinearMap.id ℝ (ker (A 0) (B 0) θ₀)) u) = 0 := by rw [h0, inner_zero_left]
    exact (t4 _ hne).ne' h9

end Separation.Pencil
