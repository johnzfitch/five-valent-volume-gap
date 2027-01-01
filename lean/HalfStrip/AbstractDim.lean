/-
Finite-dimensional subspaces of a graph: dimensions, bounds and small perturbations, the comparison of two lists of singular values, and
the lower bound of an operator away from its kernel. These are the lemmas for min-max in `HalfStrip/Abstract.lean`.
-/
import HalfStrip.AbstractList

namespace HalfStrip

open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Dimensions -/

/-- A subspace of dimension at least `n` contains a subspace of dimension `n`. -/
theorem exists_le_finrank_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {W : Submodule ℝ V} {n : ℕ} (h : n ≤ Module.finrank ℝ W) :
    ∃ W' ≤ W, Module.finrank ℝ W' = n := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h
  refine ⟨(Submodule.span ℝ (range v)).map W.subtype, Submodule.map_subtype_le _ _, ?_⟩
  rw [← (Submodule.equivMapOfInjective _ W.subtype_injective _).finrank_eq, finrank_span_eq_card hv, Fintype.card_fin]

/-- The part of the graph over a subspace `U` of the domain has the dimension of `U`. -/
theorem finrank_lift {G : Submodule ℝ (E × F)} (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) {U : Submodule ℝ E}
    (hU : U ≤ G.map (LinearMap.fst ℝ E F)) :
    Module.finrank ℝ (G ⊓ U.comap (LinearMap.fst ℝ E F) : Submodule ℝ (E × F)) = Module.finrank ℝ U := by
  have h1 : LinearMap.range ((LinearMap.fst ℝ E F).comp (G ⊓ U.comap (LinearMap.fst ℝ E F)).subtype) = U := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2.2
    · intro hx
      obtain ⟨q, hq, rfl⟩ := hU hx
      exact ⟨⟨q, hq, hx⟩, rfl⟩
  rw [← LinearMap.finrank_range_of_inj (fst_injective h0 (inf_le_left : G ⊓ U.comap (LinearMap.fst ℝ E F) ≤ G)), h1]

/-- On a finite-dimensional subspace of the graph the first component controls the norm. -/
theorem exists_norm_le_fst {W : Submodule ℝ (E × F)} [FiniteDimensional ℝ W] (hW : ∀ g, ((0 : E), g) ∈ W → g = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ W, ‖q‖ ≤ c * ‖q.1‖ := by
  obtain ⟨K, hK, h⟩ := LinearMap.exists_antilipschitzWith _ (LinearMap.ker_eq_bot.2 (fst_injective hW le_rfl))
  refine ⟨K, hK, fun q hq => ?_⟩
  exact h.le_mul_norm (map_zero _) ⟨q, hq⟩

/-- A small perturbation of a basis: if a basis of `W` is close to vectors of `G'`, there is a subspace of `G'` of the same dimension with
nearly the same bound. -/
theorem exists_perturbation {W : Submodule ℝ (E × F)} [FiniteDimensional ℝ W] (hW : ∀ g, ((0 : E), g) ∈ W → g = 0) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1) :
    ∃ δ > 0, ∀ G' : Submodule ℝ (E × F), (∀ i, ∃ p ∈ G', ‖p - (Module.finBasis ℝ W i : E × F)‖ ≤ δ) →
      ∃ W' ≤ G', Module.finrank ℝ W' = Module.finrank ℝ W ∧
        ∀ x, 0 ≤ x → (∀ q ∈ W, ‖q.2‖ ≤ x * ‖q.1‖) → ∀ q ∈ W', ‖q.2‖ ≤ (x + η) / (1 - η) * ‖q.1‖ := by
  obtain ⟨c, hc, hcW⟩ := exists_norm_le_fst hW
  set b := Module.finBasis ℝ W
  let a : ∀ i, W →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have hS : 0 < (∑ i, ‖a i‖) * c + 1 := by positivity
  refine ⟨η / ((∑ i, ‖a i‖) * c + 1), div_pos hη hS, fun G' hG' => ?_⟩
  choose p hp hpb using hG'
  let T : W →ₗ[ℝ] E × F := b.constr ℝ p
  have hTq : ∀ q : W, T q = ∑ i, b.repr q i • p i := fun q => b.constr_apply_fintype ℝ p q
  have hT : ∀ q : W, ‖T q - q‖ ≤ η * ‖(q : E × F).1‖ := fun q => by
    have h1 : T q - q = ∑ i, b.repr q i • (p i - b i) := by
      have h2 : (q : E × F) = ∑ i, b.repr q i • (b i : E × F) :=
        (congrArg W.subtype (b.sum_repr q)).symm.trans (by rw [map_sum]; rfl)
      conv_lhs => rw [hTq, h2]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
    set δ := η / ((∑ i, ‖a i‖) * c + 1)
    have hδ : 0 < δ := div_pos hη hS
    have hδS : δ * ((∑ i, ‖a i‖) * c + 1) = η := div_mul_cancel₀ _ hS.ne'
    calc ‖T q - q‖ ≤ ∑ i, ‖b.repr q i • (p i - b i)‖ := by rw [h1]; exact norm_sum_le _ _
      _ ≤ ∑ i, ‖a i‖ * ‖q‖ * δ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul ((a i).le_opNorm q) (hpb i) (norm_nonneg _) (by positivity)
      _ = δ * (∑ i, ‖a i‖) * ‖q‖ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ δ * (∑ i, ‖a i‖) * (c * ‖(q : E × F).1‖) := mul_le_mul_of_nonneg_left (hcW q q.2) (by positivity)
      _ ≤ η * ‖(q : E × F).1‖ := by
        rw [← hδS]
        nlinarith [mul_nonneg hδ.le (norm_nonneg (q : E × F).1)]
  have hT1 : ∀ q : W, (1 - η) * ‖(q : E × F).1‖ ≤ ‖(T q).1‖ := fun q => by
    have h1 := (norm_fst_le _).trans (hT q)
    have h2 := norm_sub_norm_le (q : E × F).1 (T q).1
    rw [norm_sub_rev] at h2
    rw [Prod.fst_sub] at h1
    linarith
  have hTi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have h1 := hT1 q
    rw [hq, Prod.fst_zero, norm_zero] at h1
    have h2 : ‖(q : E × F).1‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    have h3 := hcW q q.2
    rw [h2, mul_zero] at h3
    exact Subtype.ext (norm_le_zero_iff.1 h3)
  refine ⟨LinearMap.range T, ?_, LinearMap.finrank_range_of_inj hTi, ?_⟩
  · rintro _ ⟨q, rfl⟩
    rw [hTq]
    exact G'.sum_mem fun i _ => G'.smul_mem _ (hp i)
  · rintro x hx hxW _ ⟨q, rfl⟩
    have h1 := (norm_snd_le _).trans (hT q)
    have h2 := norm_sub_norm_le (T q).2 (q : E × F).2
    have h3 := hxW q q.2
    rw [Prod.snd_sub] at h1
    have h4 := hT1 q
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h4 (add_nonneg hx hη.le)]

/-! ### Lists of singular values -/

/-- A singular vector of one list is a combination of the vectors of another list with values that are not larger. -/
theorem mem_span_of_lt {G : Submodule ℝ (E × F)} {s : ℝ} (hs : 0 < s) {u : E} {v : F} (hu : (u, s • v) ∈ G)
    (hu' : ∀ p ∈ G, inner ℝ p.2 v = s * inner ℝ p.1 u) {τ : ℕ → ℝ} (hm : Monotone τ) {f : ℕ → E} {g : ℕ → F}
    (hf : Orthonormal ℝ f) (hfg : ∀ i, (f i, τ i • g i) ∈ G) (hgf : ∀ i, ∀ p ∈ G, inner ℝ p.2 (g i) = τ i * inner ℝ p.1 (f i))
    (hcompl : ∀ p ∈ G, (∀ i, inner ℝ p.1 (f i) = 0) → p.2 = 0) {j : ℕ} (hj : s < τ j) :
    u ∈ Submodule.span ℝ (f '' (Finset.range j : Set ℕ)) := by
  have hort : ∀ m, j ≤ m → inner ℝ u (f m) = 0 := fun m hjm => by
    have h1 := hgf m _ hu
    have h2 := hu' _ (hfg m)
    simp only [real_inner_smul_left] at h1 h2
    rw [real_inner_comm v, real_inner_comm u] at h2
    have h3 : (τ m ^ 2 - s ^ 2) * inner ℝ u (f m) = 0 := by linear_combination s * h2 - τ m * h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · have := hj.trans_le (hm hjm)
      nlinarith
    · exact h4
  let z : E × F := ∑ k ∈ Finset.range j, inner ℝ u (f k) • (f k, τ k • g k)
  have hz1 : z.1 = ∑ k ∈ Finset.range j, inner ℝ u (f k) • f k := by simp [z, Prod.fst_sum]
  have hz : z ∈ G := G.sum_mem fun k _ => G.smul_mem _ (hfg k)
  have hp := G.sub_mem hu hz
  have hpf : ∀ m, inner ℝ ((u, s • v) - z).1 (f m) = 0 := fun m => by
    rw [Prod.fst_sub, inner_sub_left, hz1]
    by_cases hmj : m < j
    · rw [hf.inner_left_sum _ (Finset.mem_range.2 hmj)]
      simp
    · rw [hort m (not_lt.1 hmj), sum_inner, Finset.sum_eq_zero, sub_zero]
      intro k hk
      rw [real_inner_smul_left, hf.2 (by have := Finset.mem_range.1 hk; omega), mul_zero]
  have h1 := hu' _ hp
  rw [hcompl _ hp hpf, inner_zero_left] at h1
  have h2 : inner ℝ ((u, s • v) - z).1 u = 0 := (mul_eq_zero.1 h1.symm).resolve_left hs.ne'
  have h5 : inner ℝ ((u, s • v) - z).1 z.1 = 0 := by
    rw [hz1, inner_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [inner_smul_right, hpf, mul_zero]
  have h3 : inner ℝ ((u, s • v) - z).1 ((u, s • v) - z).1 = (0 : ℝ) := by
    nth_rw 2 [Prod.fst_sub]
    rw [inner_sub_right, h2, h5, sub_zero]
  have h4 : u = z.1 := sub_eq_zero.1 (inner_self_eq_zero.1 h3)
  rw [h4, hz1]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- The values of one list are not smaller than those of another. -/
theorem IsSingularList.le {G : Submodule ℝ (E × F)} {σ τ : ℕ → ℝ} (h : IsSingularList G σ) (h' : IsSingularList G τ) (j : ℕ) :
    τ j ≤ σ j := by
  by_contra! hj
  obtain ⟨hm, hpos, -, f, g, hf, -, hfg, hgf, -⟩ := h
  obtain ⟨hm', hpos', -, f', g', hf', -, hfg', hgf', hc'⟩ := h'
  have h1 : Submodule.span ℝ (range fun i : Fin (j + 1) => f i) ≤ Submodule.span ℝ (f' '' (Finset.range j : Set ℕ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_span_of_lt (hpos i) (hfg i) (hgf i) hm' hf' hfg' hgf' hc' ((hm (Nat.lt_succ_iff.1 i.2)).trans_lt hj)
  have h2 := finrank_span_eq_card (hf.linearIndependent.comp (fun i : Fin (j + 1) => (i : ℕ)) Fin.val_injective)
  have : FiniteDimensional ℝ (Submodule.span ℝ (f' '' (Finset.range j : Set ℕ))) :=
    FiniteDimensional.span_of_finite ℝ ((Finset.range j).finite_toSet.image f')
  have h3 := Submodule.finrank_mono h1
  have h4 : Module.finrank ℝ (Submodule.span ℝ (f' '' (Finset.range j : Set ℕ))) ≤ j := by
    classical
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (Finset.card_range j).le)
  rw [Fintype.card_fin] at h2
  have h5 : Module.finrank ℝ (Submodule.span ℝ (range fun i : Fin (j + 1) => f i)) = j + 1 := h2
  omega

/-! ### Lower bounds -/

theorem orthonormal_summable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {e : ℕ → H}
    (he : Orthonormal ℝ e) (x : H) : Summable fun n => inner ℝ (e n) x • e n := by
  have h1 := (he.orthogonalFamily.summable_iff_norm_sq_summable (f := fun n => inner ℝ (e n) x)).2 (he.inner_products_summable x)
  simpa using h1

theorem orthonormal_norm_sq_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e : ℕ → H}
    (he : Orthonormal ℝ e) (a : ℕ → ℝ) (s : Finset ℕ) : ‖∑ n ∈ s, a n • e n‖ ^ 2 = ∑ n ∈ s, a n ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, he.inner_sum]
  exact Finset.sum_congr rfl fun n _ => by simp [sq]

/-- On the orthogonal complement of the kernel and of the first `i` singular vectors a closed operator is at least `σ i`. -/
theorem norm_snd_ge [CompleteSpace E] [CompleteSpace F] {G : Submodule ℝ (E × F)} (hG : IsClosed (G : Set (E × F))) {σ : ℕ → ℝ}
    (hm : Monotone σ) (hpos : ∀ i, 0 < σ i) {f : ℕ → E} {g : ℕ → F} (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g)
    (hfg : ∀ i, (f i, σ i • g i) ∈ G) (hgf : ∀ i, ∀ p ∈ G, inner ℝ p.2 (g i) = σ i * inner ℝ p.1 (f i))
    (hcompl : ∀ p ∈ G, (∀ i, inner ℝ p.1 (f i) = 0) → p.2 = 0) {q : E × F} (hq : q ∈ G) (hqk : ∀ k ∈ graphKer G, inner ℝ k q.1 = 0)
    {i : ℕ} (hqf : ∀ m < i, inner ℝ (f m) q.1 = 0) : σ i * ‖q.1‖ ≤ ‖q.2‖ := by
  have hsE := (orthonormal_summable hf q.1).hasSum.tendsto_sum_nat
  have hsF := (orthonormal_summable hg q.2).hasSum.tendsto_sum_nat
  set S₁ := ∑' n, inner ℝ (f n) q.1 • f n
  set S₂ := ∑' n, inner ℝ (g n) q.2 • g n
  have hcoef : ∀ n, inner ℝ (g n) q.2 = σ n * inner ℝ (f n) q.1 := fun n => by
    rw [real_inner_comm, hgf n q hq, real_inner_comm]
  have hS : (S₁, S₂) ∈ G := by
    refine hG.mem_of_tendsto (hsE.prodMk_nhds hsF) (Eventually.of_forall fun N => ?_)
    have h1 : (∑ n ∈ Finset.range N, inner ℝ (f n) q.1 • f n, ∑ n ∈ Finset.range N, inner ℝ (g n) q.2 • g n) =
        ∑ n ∈ Finset.range N, inner ℝ (f n) q.1 • (f n, σ n • g n) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_smul]
        exact Finset.sum_congr rfl fun n _ => by rw [hcoef, mul_comm]
    rw [h1]
    exact G.sum_mem fun n _ => G.smul_mem _ (hfg n)
  have hr := G.sub_mem hq hS
  have hrf : ∀ m, inner ℝ (q - (S₁, S₂)).1 (f m) = 0 := fun m => by
    have h1 : Tendsto (fun N => inner ℝ (∑ n ∈ Finset.range N, inner ℝ (f n) q.1 • f n) (f m)) atTop (𝓝 (inner ℝ S₁ (f m))) :=
      hsE.inner tendsto_const_nhds
    have h2 : Tendsto (fun N => inner ℝ (∑ n ∈ Finset.range N, inner ℝ (f n) q.1 • f n) (f m)) atTop (𝓝 (inner ℝ (f m) q.1)) := by
      refine tendsto_const_nhds.congr' ((eventually_gt_atTop m).mono fun N hN => ?_)
      beta_reduce
      rw [hf.inner_left_sum _ (Finset.mem_range.2 hN)]
      simp
    rw [Prod.fst_sub, inner_sub_left, tendsto_nhds_unique h1 h2, real_inner_comm, sub_self]
  have hr2 : (q - (S₁, S₂)).2 = 0 := hcompl _ hr hrf
  have hrk : (q - (S₁, S₂)).1 ∈ graphKer G := by
    rw [mem_graphKer, ← hr2]
    exact hr
  have hr1 : (q - (S₁, S₂)).1 = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 2 [Prod.fst_sub]
    rw [inner_sub_right, hqk _ hrk, zero_sub, neg_eq_zero]
    have h1 : Tendsto (fun N => inner ℝ (q - (S₁, S₂)).1 (∑ n ∈ Finset.range N, inner ℝ (f n) q.1 • f n)) atTop
        (𝓝 (inner ℝ (q - (S₁, S₂)).1 S₁)) := tendsto_const_nhds.inner hsE
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun N => ?_)
    rw [inner_sum, Finset.sum_eq_zero]
    intro n _
    rw [inner_smul_right, hrf, mul_zero]
  have hq1 : q.1 = S₁ := sub_eq_zero.1 hr1
  have hq2 : q.2 = S₂ := sub_eq_zero.1 hr2
  have hle : ∀ N, σ i * ‖∑ n ∈ Finset.range N, inner ℝ (f n) q.1 • f n‖ ≤ ‖∑ n ∈ Finset.range N, inner ℝ (g n) q.2 • g n‖ := fun N => by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [mul_pow, orthonormal_norm_sq_sum hf, orthonormal_norm_sq_sum hg, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [hcoef, mul_pow]
    rcases lt_or_ge n i with h | h
    · rw [hqf n h]; simp
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hpos i).le (hm h) 2) (sq_nonneg _)
  have h1 := le_of_tendsto_of_tendsto' (hsE.norm.const_mul (σ i)) hsF.norm hle
  rwa [← hq1, ← hq2] at h1

/-- A closed operator with a compact graph domain is bounded below on the orthogonal complement of its kernel. -/
theorem exists_norm_snd_ge {G : Submodule ℝ (E × F)} (hG : IsClosed (G : Set (E × F))) (hc : CompactDomain G) :
    ∃ c > 0, ∀ q ∈ G, (∀ k ∈ graphKer G, inner ℝ k q.1 = 0) → c * ‖q.1‖ ≤ ‖q.2‖ := by
  by_contra! hcon
  have h1 : ∀ n : ℕ, ∃ p ∈ G, (∀ k ∈ graphKer G, inner ℝ k p.1 = 0) ∧ ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨q, hq, hk, hlt⟩ := hcon _ (Nat.one_div_pos_of_nat (n := n))
    have h2 : 0 < ‖q.1‖ := by
      by_contra! h3
      rw [le_antisymm h3 (norm_nonneg _), mul_zero] at hlt
      exact absurd hlt (not_lt.2 (norm_nonneg _))
    refine ⟨‖q.1‖⁻¹ • q, G.smul_mem _ hq, fun k hk' => ?_, ?_, ?_⟩
    · rw [Prod.smul_fst, inner_smul_right, hk k hk', mul_zero]
    · rw [Prod.smul_fst, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2.ne']
    · rw [Prod.smul_snd, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ h2, mul_comm]
      exact hlt.le
  choose p hp hpk hp1 hp2 using h1
  have hp3 : ∀ n, ‖(p n).2‖ ≤ 1 := fun n => (hp2 n).trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨x, ψ, hψ, hx⟩ := hc.exists_subseq hp (C := 1) fun n => max_le (hp1 n).le (hp3 n)
  have h2 : Tendsto (fun n => (p (ψ n)).2) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hp2 (ψ n)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
  have hxG : (x, (0 : F)) ∈ G := hG.mem_of_tendsto (hx.prodMk_nhds h2) (Eventually.of_forall fun n => hp _)
  have h3 : ‖x‖ = 1 := tendsto_nhds_unique hx.norm (tendsto_const_nhds.congr fun n => (hp1 _).symm)
  have h4 : inner ℝ x x = (0 : ℝ) :=
    tendsto_nhds_unique (tendsto_const_nhds.inner hx) (tendsto_const_nhds.congr fun n => (hpk _ x hxG).symm)
  rw [inner_self_eq_zero.1 h4, norm_zero] at h3
  exact zero_ne_one h3

/-- In a subspace of the domain whose dimension exceeds that of `U` there is a vector orthogonal to `U`. -/
theorem exists_orthogonal {G W : Submodule ℝ (E × F)} (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) (hW : W ≤ G) [FiniteDimensional ℝ W]
    {U : Submodule ℝ E} [FiniteDimensional ℝ U] (hd : Module.finrank ℝ U < Module.finrank ℝ W) :
    ∃ q ∈ W, q.1 ≠ 0 ∧ ∀ u ∈ U, inner ℝ u q.1 = 0 := by
  let φ : W →ₗ[ℝ] U := (U.orthogonalProjectionOnto : E →ₗ[ℝ] U).comp ((LinearMap.fst ℝ E F).comp W.subtype)
  obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := φ) hd)
  refine ⟨q, q.2, fun h => hq0 (fst_injective h0 hW (h.trans (map_zero _).symm)), fun u hu => ?_⟩
  have h1 : U.orthogonalProjectionOnto (q : E × F).1 = 0 := hq
  exact (Submodule.mem_orthogonal _ _).1 (Submodule.orthogonalProjectionOnto_eq_zero_iff.1 h1) u hu

end HalfStrip
