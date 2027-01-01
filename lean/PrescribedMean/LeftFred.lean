/-
The left end, part 15: abstract operator theory. A surjective operator "identity plus compact" is injective; an operator `(a, f) ↦ f + K (a, f)` with `K` compact
that has a dense range has a kernel of the dimension of the space of the `a`.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

namespace PrescribedMean.LeftFred

open Filter Topology Set

/-- Bounded sequences have subsequences with convergent images. -/
def Cpt {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] (K : X → Y) : Prop :=
  ∀ x : ℕ → X, (∃ M, ∀ k, ‖x k‖ ≤ M) → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ y, Tendsto (fun k => K (x (ψ k))) atTop (𝓝 y)

section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem Cpt.isCompactOperator {K : X →L[ℝ] Y} (h : Cpt K) : IsCompactOperator K := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (K : X →ₗ[ℝ] Y) one_pos).2 ?_
  refine IsSeqCompact.isCompact fun y hy => ?_
  have h1 : ∀ k : ℕ, ∃ x ∈ Metric.closedBall (0 : X) 1, dist (y k) (K x) < 1 / (k + 1) := fun k => by
    obtain ⟨z, ⟨x, hx, rfl⟩, h2⟩ := Metric.mem_closure_iff.1 (hy k) (1 / (k + 1)) (by positivity)
    exact ⟨x, hx, h2⟩
  choose x hx hd using h1
  obtain ⟨ψ, hψ, z, hz⟩ := h x ⟨1, fun k => by simpa using hx k⟩
  have h3 : Tendsto (fun k => y (ψ k)) atTop (𝓝 z) := by
    refine tendsto_of_tendsto_of_dist hz (squeeze_zero (fun _ => dist_nonneg) (g := fun k => 1 / ((ψ k : ℝ) + 1)) (fun k => ?_)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop))
    rw [dist_comm]; exact (hd (ψ k)).le
  exact ⟨z, isClosed_closure.mem_of_tendsto h3 (.of_forall fun k => hy _), ψ, hψ, h3⟩

theorem Cpt.of_op {K : X →L[ℝ] Y} (h : IsCompactOperator K) : Cpt K := fun x ⟨M, hM⟩ => by
  have h1 := h.isCompact_closure_image_closedBall (f := (K : X →ₗ[ℝ] Y)) M
  obtain ⟨y, -, ψ, hψ, hy⟩ := h1.tendsto_subseq (x := fun k => K (x k)) fun k => subset_closure ⟨x k, by simpa using hM k, rfl⟩
  exact ⟨ψ, hψ, y, hy⟩

/-- A linear map with this property is bounded. -/
theorem Cpt.bounded {K : X →ₗ[ℝ] Y} (h : Cpt K) : ∃ C, ∀ x, ‖K x‖ ≤ C * ‖x‖ := by
  by_contra hcon
  push Not at hcon
  choose x hx using fun k : ℕ => hcon k
  have hn : ∀ k, 0 < ‖x k‖ := fun k => norm_pos_iff.2 fun h0 => by simpa [h0] using hx k
  obtain ⟨ψ, hψ, y, hy⟩ := h (fun k => ‖x k‖⁻¹ • x k) ⟨1, fun k => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn k).ne']⟩
  obtain ⟨M, hM⟩ := hy.norm.bddAbove_range
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have h1 : ‖K (‖x (ψ k)‖⁻¹ • x (ψ k))‖ ≤ M := hM ⟨k, rfl⟩
  have h2 := hx (ψ k)
  rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hn _)] at h1
  have h3 : (k : ℝ) ≤ ψ k := by exact_mod_cast hψ.id_le k
  have h4 := mul_lt_mul_of_pos_right (hk.trans_le h3) (hn (ψ k))
  linarith

variable [CompleteSpace X]

/-- Injective implies surjective. -/
theorem inj_surj {K : X →L[ℝ] X} (hK : Cpt K) (h : Function.Injective fun x => x + K x) : Function.Surjective fun x => x + K x := by
  rcases hK.isCompactOperator.hasEigenvalue_or_mem_resolventSet (show (-1 : ℝ) ≠ 0 by norm_num) with h1 | h1
  · obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
    refine absurd (h (a₁ := v) (a₂ := 0) ?_) hv.2
    have := hv.apply_eq_smul
    simp only [neg_smul, one_smul] at this
    change v + K v = 0 + K 0
    have h2 : K v = -v := this
    rw [h2]; simp
  · rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at h1
    intro y
    obtain ⟨x, hx⟩ := h1.2 (-y)
    refine ⟨x, ?_⟩
    simp only [Algebra.algebraMap_eq_smul_one, neg_smul, one_smul, sub_apply, neg_apply, one_apply_eq_self] at hx
    change x + K x = y
    rw [← neg_inj, ← hx]; abel

end

section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- A bounded right inverse. -/
theorem exists_right {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : X →L[ℝ] Y) (h : Function.Surjective T) :
    ∃ U : Y →L[ℝ] X, (∀ y, T (U y) = y) ∧ ∀ y, ∀ x, T x = 0 → inner ℝ (U y) x = 0 := by
  have hc : IsClosed (T.ker : Set X) := T.isClosed_ker
  have : CompleteSpace T.ker := hc.completeSpace_coe
  set S : T.kerᗮ →L[ℝ] Y := T ∘L T.kerᗮ.subtypeL
  have hi : S.ker = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    have h1 : (x : X) ∈ T.ker := hx
    exact Subtype.ext (inner_self_eq_zero.1 (x.2 _ h1))
  have hs : S.range = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨x, rfl⟩ := h y
    refine ⟨⟨x - T.ker.starProjection x, Submodule.sub_starProjection_mem_orthogonal _⟩, ?_⟩
    change T (x - T.ker.starProjection x) = T x
    rw [map_sub, show T (T.ker.starProjection x) = 0 from Submodule.starProjection_apply_mem T.ker x, sub_zero]
  set e := ContinuousLinearEquiv.ofBijective S hi hs
  refine ⟨T.kerᗮ.subtypeL ∘L e.symm, fun y => e.apply_symm_apply y, fun y x hx => ?_⟩
  rw [real_inner_comm]
  exact (e.symm y).2 x hx

theorem surj_inj {K : X →L[ℝ] X} (hK : Cpt K) (h : Function.Surjective fun x => x + K x) : Function.Injective fun x => x + K x := by
  obtain ⟨U, hU, ho⟩ := exists_right (1 + K) h
  have h1 : ∀ y, U y + K (U y) = y := hU
  have h2 : Cpt (-(K ∘L U)) := fun x ⟨M, hM⟩ => by
    obtain ⟨ψ, hψ, y, hy⟩ := hK (fun k => U (x k)) ⟨‖U‖ * M, fun k => (U.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _))⟩
    exact ⟨ψ, hψ, -y, hy.neg⟩
  have h3 : ∀ y, y + (-(K ∘L U)) y = U y := fun y => by
    change y + -(K (U y)) = U y; nth_rw 1 [← h1 y]; abel
  have h4 := inj_surj h2 fun a b hab => by
    simp only [h3] at hab; rw [← h1 a, ← h1 b, hab]
  intro a b hab
  obtain ⟨y, hy⟩ := h4 (a - b)
  simp only [h3] at hy
  have h5 : (1 + K) (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact hab
  have h6 := ho y (a - b) h5
  rw [hy] at h6
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h6)

/-- A closed range from a subsequence property. -/
theorem closed_range {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : X →L[ℝ] Y)
    (h : ∀ x : ℕ → X, (∃ M, ∀ k, ‖x k‖ ≤ M) → (∃ y, Tendsto (fun k => T (x k)) atTop (𝓝 y)) → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z, Tendsto (fun k => x (ψ k)) atTop (𝓝 z)) :
    IsClosed (range T) := by
  have hc : IsClosed (T.ker : Set X) := T.isClosed_ker
  have : CompleteSpace T.ker := hc.completeSpace_coe
  have key : ∃ c > 0, ∀ x ∈ T.kerᗮ, c * ‖x‖ ≤ ‖T x‖ := by
    by_contra hcon
    push Not at hcon
    choose x hx1 hx2 using fun k : ℕ => hcon (1 / (k + 1)) (by positivity)
    have hn : ∀ k, 0 < ‖x k‖ := fun k => norm_pos_iff.2 fun h0 => by simpa [h0] using hx2 k
    set y := fun k => ‖x k‖⁻¹ • x k with hy
    have y1 : ∀ k, ‖y k‖ = 1 := fun k => by rw [hy]; simp only; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn k).ne']
    have y2 : Tendsto (fun k => T (y k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [hy]; simp only; rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hn k), mul_comm]; exact (hx2 k).le
    obtain ⟨ψ, hψ, z, hz⟩ := h y ⟨1, fun k => (y1 k).le⟩ ⟨0, y2⟩
    have z1 : ‖z‖ = 1 := tendsto_nhds_unique hz.norm (by simp only [y1]; exact tendsto_const_nhds)
    have z2 : z ∈ T.kerᗮ := (Submodule.isClosed_orthogonal _).mem_of_tendsto hz (.of_forall fun k => Submodule.smul_mem _ _ (hx1 _))
    have z3 : T z = 0 := tendsto_nhds_unique ((T.continuous.tendsto z).comp hz) (y2.comp hψ.tendsto_atTop)
    have z4 : z = 0 := inner_self_eq_zero.1 (z2 z z3)
    rw [z4, norm_zero] at z1; exact zero_ne_one z1
  obtain ⟨c, hc0, hc1⟩ := key
  refine isSeqClosed_iff_isClosed.1 fun y y0 hy hl => ?_
  have h1 : ∀ k, ∃ x ∈ T.kerᗮ, T x = y k := fun k => by
    obtain ⟨x, hx⟩ := hy k
    refine ⟨x - T.ker.starProjection x, Submodule.sub_starProjection_mem_orthogonal _, ?_⟩
    rw [map_sub, show T (T.ker.starProjection x) = 0 from Submodule.starProjection_apply_mem T.ker x, sub_zero, hx]
  choose x hx1 hx2 using h1
  have h2 : ∃ M, ∀ k, ‖x k‖ ≤ M := by
    obtain ⟨M, hM⟩ := hl.norm.bddAbove_range
    refine ⟨M / c, fun k => ?_⟩
    rw [le_div_iff₀ hc0, mul_comm]
    exact (hc1 _ (hx1 k)).trans (by rw [hx2]; exact hM ⟨k, rfl⟩)
  obtain ⟨ψ, hψ, z, hz⟩ := h x h2 ⟨y0, by simpa only [hx2] using hl⟩
  exact ⟨z, tendsto_nhds_unique ((T.continuous.tendsto z).comp hz) (by simpa only [Function.comp_def, hx2] using hl.comp hψ.tendsto_atTop)⟩

end

/-- **The dimension of the kernel.** -/
theorem count {A H : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : WithLp 2 (A × H) →L[ℝ] H) (hK : Cpt K) (L : WithLp 2 (A × H) →L[ℝ] H) (hL : ∀ x, L x = x.snd + K x) (hd : DenseRange L) :
    FiniteDimensional ℝ L.ker ∧ Module.finrank ℝ L.ker = Module.finrank ℝ A := by
  have hA : CompleteSpace A := FiniteDimensional.complete ℝ A
  -- bounded sequences in the finite-dimensional factor
  have hfst : ∀ (φ : WithLp 2 (A × H) →L[ℝ] A), Cpt φ := fun φ x ⟨M, hM⟩ => by
    obtain ⟨y, -, ψ, hψ, hy⟩ := (isCompact_closedBall (0 : A) (‖φ‖ * M)).tendsto_subseq (x := fun k => φ (x k))
      fun k => by simpa using (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _))
    exact ⟨ψ, hψ, y, hy⟩
  set π₁ : WithLp 2 (A × H) →L[ℝ] A := (ContinuousLinearMap.fst ℝ A H) ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ A H : WithLp 2 (A × H) →L[ℝ] A × H) with hπ
  set ι : A × H →L[ℝ] WithLp 2 (A × H) := ((WithLp.prodContinuousLinearEquiv 2 ℝ A H).symm : A × H →L[ℝ] WithLp 2 (A × H)) with hι
  have hsurj : Function.Surjective L := by
    have h1 : IsClosed (range L) := closed_range L fun x hx ⟨y, hy⟩ => by
      obtain ⟨ψ, hψ, a, ha⟩ := hfst π₁ x hx
      obtain ⟨M, hM⟩ := hx
      obtain ⟨φ, hφ, b, hb⟩ := hK (fun k => x (ψ k)) ⟨M, fun k => hM _⟩
      refine ⟨ψ ∘ φ, hψ.comp hφ, ι (a, y - b), ?_⟩
      have h2 : Tendsto (fun k => (x (ψ (φ k))).snd) atTop (𝓝 (y - b)) := by
        refine ((hy.comp (hψ.comp hφ).tendsto_atTop).sub hb).congr fun k => ?_
        simp only [Function.comp_apply, hL]; abel
      exact (ι.continuous.tendsto _).comp ((ha.comp hφ.tendsto_atTop).prodMk_nhds h2)
    rw [← range_eq_univ, ← h1.closure_eq]; exact hd.closure_range
  -- the auxiliary operator
  have aux : ∀ φ : WithLp 2 (A × H) →L[ℝ] A, (∀ x, L x = 0 → φ x = 0 → x = 0) ↔ ∀ a, ∃ x, L x = 0 ∧ φ x = a := fun φ => by
    set K' : WithLp 2 (A × H) →L[ℝ] WithLp 2 (A × H) := ι ∘L ((φ - π₁).prod K) with hK'
    have e : ∀ x, x + K' x = ι (φ x, L x) := fun x => by
      have : x = ι (x.fst, x.snd) := rfl
      nth_rw 1 [this]
      rw [hK', hL]
      change ι (x.fst, x.snd) + ι (φ x - x.fst, K x) = _
      rw [← map_add]; congr 1; ext <;> simp
    have hi : Function.Injective ι := (WithLp.prodContinuousLinearEquiv 2 ℝ A H).symm.injective
    have hc : Cpt K' := fun x hx => by
      obtain ⟨ψ, hψ, a, ha⟩ := hfst (φ - π₁) x hx
      obtain ⟨M, hM⟩ := hx
      obtain ⟨θ, hθ, b, hb⟩ := hK (fun k => x (ψ k)) ⟨M, fun k => hM _⟩
      exact ⟨ψ ∘ θ, hψ.comp hθ, ι (a, b), (ι.continuous.tendsto _).comp ((ha.comp hθ.tendsto_atTop).prodMk_nhds hb)⟩
    constructor
    · intro h a
      have h1 : Function.Injective fun x => x + K' x := fun x y hxy => by
        simp only [e] at hxy
        have h2 := Prod.mk.inj (hi hxy)
        refine sub_eq_zero.1 (h _ ?_ ?_)
        · rw [map_sub, h2.2, sub_self]
        · rw [map_sub, h2.1, sub_self]
      obtain ⟨x, hx⟩ := inj_surj hc h1 (ι (a, 0))
      simp only [e] at hx
      have h2 := Prod.mk.inj (hi hx)
      exact ⟨x, h2.2, h2.1⟩
    · intro h x h1 h2
      have h3 : Function.Surjective fun x => x + K' x := fun y => by
        obtain ⟨u, hu⟩ := hsurj y.snd
        obtain ⟨v, hv, hv'⟩ := h (y.fst - φ u)
        refine ⟨u + v, ?_⟩
        change (u + v) + K' (u + v) = y
        rw [e, map_add, map_add, hu, hv, hv', add_zero, add_sub_cancel]
        rfl
      refine surj_inj hc h3 ?_
      change x + K' x = 0 + K' 0
      rw [e, e, h1, h2, map_zero, map_zero]
  by_cases hg : ∃ g : A →ₗ[ℝ] L.ker, Function.Injective g
  · obtain ⟨g, hg⟩ := hg
    set g' : A →ₗ[ℝ] WithLp 2 (A × H) := L.ker.subtype ∘ₗ g with hg'
    have hgi : Function.Injective g' := Subtype.val_injective.comp hg
    set r : A →ₗ[ℝ] LinearMap.range g' := g'.rangeRestrict
    obtain ⟨l, hl⟩ := r.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun a b (h : r a = r b) => hgi (show g' a = g' b from congrArg (fun z : LinearMap.range g' => (z : WithLp 2 (A × H))) h))
    set φ : WithLp 2 (A × H) →L[ℝ] A := (LinearMap.toContinuousLinearMap l) ∘L (LinearMap.range g').orthogonalProjectionOnto with hφ
    have h1 : ∀ a, φ (g' a) = a := fun a => by
      change l ((LinearMap.range g').orthogonalProjectionOnto (r a : WithLp 2 (A × H))) = a
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      exact congrArg (fun f => f a) hl
    have h2 := (aux φ).2 fun a => ⟨g' a, (g a).2, h1 a⟩
    set φ' : L.ker →ₗ[ℝ] A := (φ : WithLp 2 (A × H) →ₗ[ℝ] A) ∘ₗ L.ker.subtype
    have h3 : Function.Injective φ' := (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (h2 x x.2 hx)
    have hf := FiniteDimensional.of_injective φ' h3
    exact ⟨hf, le_antisymm (LinearMap.finrank_le_finrank_of_injective h3) (LinearMap.finrank_le_finrank_of_injective hg)⟩
  · exfalso
    have hlt : Module.rank ℝ L.ker < Module.finrank ℝ A := by
      by_contra h
      rw [not_lt, le_rank_iff_exists_linearIndependent_finset] at h
      obtain ⟨s, hs, hi⟩ := h
      let b := Module.finBasisOfFinrankEq ℝ A hs.symm
      have e : Fin s.card ≃ s := s.equivFin.symm
      refine hg ⟨b.constr ℝ (fun i => (e i : L.ker)), ?_⟩
      rw [← LinearMap.ker_eq_bot]
      refine LinearMap.ker_eq_bot'.2 fun a ha => ?_
      rw [Module.Basis.constr_apply_fintype] at ha
      have h3 := Fintype.linearIndependent_iff.1 (hi.comp e e.injective) _ ha
      exact b.equivFun.injective (funext fun i => by rw [h3 i, map_zero]; rfl)
    have hf : FiniteDimensional ℝ L.ker := Module.rank_lt_aleph0_iff.1 (hlt.trans (Cardinal.natCast_lt_aleph0))
    rw [← Module.finrank_eq_rank, Nat.cast_lt] at hlt
    obtain ⟨j, hj⟩ : ∃ j : L.ker →ₗ[ℝ] A, Function.Injective j := Module.Free.exists_linearMap_injective_of_lift_rank_lt (by
      rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, Cardinal.lift_natCast, Cardinal.lift_natCast]; exact_mod_cast hlt)
    set φ : WithLp 2 (A × H) →L[ℝ] A := (LinearMap.toContinuousLinearMap j) ∘L L.ker.orthogonalProjectionOnto
    have h1 : ∀ x (hx : L x = 0), φ x = j ⟨x, hx⟩ := fun x hx => by
      change j (L.ker.orthogonalProjectionOnto x) = _
      exact congrArg j (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨x, hx⟩ : L.ker))
    have h2 := (aux φ).1 fun x hx h0 => by
      rw [h1 x hx] at h0
      exact congrArg Subtype.val (hj (h0.trans (map_zero j).symm))
    have h3 : Function.Surjective j := fun a => by
      obtain ⟨x, hx, hx'⟩ := h2 a
      exact ⟨⟨x, hx⟩, by rw [← h1 x hx, hx']⟩
    exact absurd (LinearMap.finrank_le_finrank_of_surjective h3) (not_le.2 hlt)

end PrescribedMean.LeftFred
