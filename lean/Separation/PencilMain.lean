/-
Analytic perturbation theory: the theorem of Rellich for analytic symmetric pencils on a Hilbert space, near an isolated value of finite multiplicity.
-/
import Separation.PencilBranch

namespace Separation.Pencil

open Filter Topology Set ContinuousLinearMap Module
open scoped ContDiff

universe u

/-- The finite-dimensional case. -/
theorem branch_fin (n : ℕ) : ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V], finrank ℝ V = n → ∀ {A B : ℝ → V →L[ℝ] V}, AnalyticAt ℝ A 0 → AnalyticAt ℝ B 0 →
    (∀ᶠ t in 𝓝 0, Sy (A t)) → (∀ᶠ t in 𝓝 0, Sy (B t)) → (∀ x, x ≠ 0 → 0 < inner ℝ (A 0 x) x) → ∀ {θ₀ : ℝ}, B 0 = θ₀ • A 0 → Br A B θ₀ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn A B hA hB sA sB hp θ₀ h0
  have hc : CompleteSpace V := FiniteDimensional.complete ℝ V
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun i => i.elim0, fun i => i.elim0, 1, one_pos, Eventually.of_forall fun t θ _ => ?_⟩
    have : Subsingleton V := finrank_zero_iff.1 hn
    rw [finrank_zero_of_subsingleton, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  have : Nontrivial V := finrank_pos_iff.1 (hn ▸ hpos)
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  -- the scalar part
  have ev : ∀ {T : ℝ → V →L[ℝ] V}, AnalyticAt ℝ T 0 → AnalyticAt ℝ (fun t => inner ℝ u (T t u)) 0 := fun {T} hT => by
    let l : (V →L[ℝ] V) →L[ℝ] ℝ := (innerSL ℝ u) ∘L (ContinuousLinearMap.apply ℝ V u)
    exact (l.analyticAt _).comp hT
  have pu : inner ℝ u (A 0 u) ≠ 0 := by rw [real_inner_comm]; exact (hp u hu).ne'
  set τ : ℝ → ℝ := fun t => inner ℝ u (B t u) / inner ℝ u (A t u) with hτd
  have hτ : AnalyticAt ℝ τ 0 := (ev hB).div (ev hA) pu
  have τ0 : τ 0 = θ₀ := by
    rw [hτd]; dsimp only
    rw [h0, smul_apply, inner_smul_right, mul_div_assoc, div_self pu, mul_one]
  have hf : AnalyticAt ℝ (fun t => B t - τ t • A t) 0 := hB.sub (hτ.smul hA)
  have f0 : B 0 - τ 0 • A 0 = 0 := by rw [τ0, h0, sub_self]
  by_cases hz : ∀ᶠ t in 𝓝 0, B t - τ t • A t = 0
  · classical
    refine ⟨fun _ => τ, fun _ => ⟨hτ, τ0⟩, 1, one_pos, ?_⟩
    filter_upwards [hz, pos_near hA.continuousAt hp] with t t1 t2 θ _
    rw [ker_scalar t2 (sub_eq_zero.1 t1), hn]
    by_cases h : θ = τ t
    · rw [ite_eq_left h, Finset.filter_true_of_mem fun _ _ => h.symm, Finset.card_univ, Fintype.card_fin]
    · rw [ite_eq_right h, Finset.filter_false_of_mem fun _ _ h' => h h'.symm, Finset.card_empty]
  obtain ⟨r, C, hC, C0, hr⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.2 hz
  simp only [sub_zero] at hr
  have r0 : r ≠ 0 := by
    rintro rfl
    have := hr.self_of_nhds
    rw [f0, pow_zero, one_smul] at this
    exact C0 this.symm
  -- symmetry and the vanishing entry pass to the quotient
  have cne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Sy (C t) ∧ inner ℝ u (C t u) = 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hr, nhdsWithin_le_nhds sA, nhdsWithin_le_nhds sB, nhdsWithin_le_nhds ((ev hA).continuousAt.eventually_ne pu)] with t ht t1 t2 t3 t4
    have hT : t ^ r ≠ 0 := pow_ne_zero _ ht
    have e : ∀ x, C t x = (t ^ r)⁻¹ • (B t x - τ t • A t x) := fun x => by
      have : B t x - τ t • A t x = t ^ r • C t x := DFunLike.congr_fun t1 x
      rw [this, smul_smul, inv_mul_cancel₀ hT, one_smul]
    constructor
    · intro x y
      rw [e, e, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, t2 x y, t3 x y]; rfl
    · rw [e, inner_smul_right, inner_sub_right, inner_smul_right, hτd]
      dsimp only
      rw [div_mul_cancel₀ _ t4, sub_self, mul_zero]
  have cx : ∀ x y : V, Tendsto (fun t => inner ℝ (C t x) y) (𝓝[≠] 0) (𝓝 (inner ℝ (C 0 x) y)) := fun x y =>
    (((hC.continuousAt.clm_apply continuousAt_const).inner continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
  have s0 : Sy (C 0) := fun x y => by
    have h2 : Tendsto (fun t => inner ℝ x (C t y)) (𝓝[≠] 0) (𝓝 (inner ℝ x (C 0 y))) := by
      have := cx y x; simpa only [real_inner_comm] using this
    refine tendsto_nhds_unique (cx x y) (h2.congr' ?_)
    filter_upwards [cne] with t ht using (ht.1 x y).symm
  have u0 : inner ℝ (C 0 u) u = 0 := by
    refine tendsto_nhds_unique (cx u u) (tendsto_const_nhds.congr' ?_)
    filter_upwards [cne] with t ht using by rw [real_inner_comm]; exact ht.2.symm
  have sC : ∀ᶠ t in 𝓝 0, Sy (C t) := by
    have := eventually_nhdsWithin_iff.1 cne
    filter_upwards [this] with t ht
    by_cases h : t = 0
    · rw [h]; exact s0
    · exact (ht h).1
  refine lift hn r0 hA.continuousAt hp sA sC hτ τ0 h0 hr fun κ => ?_
  have hlt : finrank ℝ (ker (A 0) (C 0) κ) < n := by
    rw [← hn]
    refine Submodule.finrank_lt fun htop => C0 ?_
    have h1 : ∀ x, C 0 x = κ • A 0 x := fun x => mem_ker.1 (htop ▸ Submodule.mem_top)
    have h2 : κ = 0 := by
      rw [h1, inner_smul_left] at u0
      exact (mul_eq_zero.1 u0).resolve_right (hp u hu).ne'
    ext x
    rw [h1, h2, zero_smul, zero_apply]
  exact reduce hA hC sA sC (isolated_fin sA.self_of_nhds s0 hp κ) fun a b ha hb s1 s2 p b0 => ih _ hlt rfl ha hb s1 s2 p b0

/-- **Rellich's theorem** for pencils: near an isolated value `θ₀` of finite multiplicity `n` all values of the pencil `(A t, B t)` are given, with their multiplicities, by `n` analytic functions. -/
theorem branch {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {A B : ℝ → G →L[ℝ] G} (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0) (sA : ∀ᶠ t in 𝓝 0, Sy (A t))
    (sB : ∀ᶠ t in 𝓝 0, Sy (B t)) {θ₀ : ℝ} (h : Isolated (A 0) (B 0) θ₀) : Br A B θ₀ (finrank ℝ (ker (A 0) (B 0) θ₀)) := by
  have := h.fin
  exact reduce hA hB sA sB h fun a b ha hb s1 s2 p b0 => branch_fin _ rfl ha hb s1 s2 p b0

end Separation.Pencil
