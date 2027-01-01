/-
Closed operators with a compact graph domain, given by their graph: the list of positive singular values, its uniqueness, min-max, the
resolvent `(1 + L* L)⁻¹`, and the convergence of the singular values when the resolvents converge in norm. Mathlib has none of this for
unbounded operators.
-/
import HalfStrip.AbstractDim

namespace HalfStrip

open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### FROZEN definition -/

/-- The `j`-th singular value (from `0`) by min-max, with the zeros of the kernel counted: the least `x` such that `‖L u‖ ≤ x ‖u‖` on some
subspace of the domain of dimension `j + 1`. If the domain has a smaller dimension, the value is `0`. -/
noncomputable def minMaxValue (G : Submodule ℝ (E × F)) (j : ℕ) : ℝ :=
  sInf {x | 0 ≤ x ∧ ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = j + 1 ∧ ∀ q ∈ W, ‖q.2‖ ≤ x * ‖q.1‖}

/-! ### Lemmas on the min-max values -/

theorem minMaxValue_nonneg (G : Submodule ℝ (E × F)) (j : ℕ) : 0 ≤ minMaxValue G j := Real.sInf_nonneg fun _ hx => hx.1

theorem minMaxValue_bddBelow (G : Submodule ℝ (E × F)) (j : ℕ) :
    BddBelow {x | 0 ≤ x ∧ ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = j + 1 ∧ ∀ q ∈ W, ‖q.2‖ ≤ x * ‖q.1‖} :=
  ⟨0, fun _ hx => hx.1⟩

theorem minMaxValue_le {G : Submodule ℝ (E × F)} {j : ℕ} {x : ℝ} (hx : 0 ≤ x) {W : Submodule ℝ (E × F)} (hW : W ≤ G)
    (hd : Module.finrank ℝ W = j + 1) (hb : ∀ q ∈ W, ‖q.2‖ ≤ x * ‖q.1‖) : minMaxValue G j ≤ x :=
  csInf_le (minMaxValue_bddBelow G j) ⟨hx, W, hW, hd, hb⟩

/-- If the domain has dimension at least `j + 1`, the infimum is over a set that is not empty. -/
theorem minMaxValue_nonempty {G : Submodule ℝ (E × F)} (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) {j : ℕ}
    (hj : ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = j + 1) :
    {x | 0 ≤ x ∧ ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = j + 1 ∧ ∀ q ∈ W, ‖q.2‖ ≤ x * ‖q.1‖}.Nonempty := by
  obtain ⟨W, hW, hd⟩ := hj
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨c, hc, hcW⟩ := exists_norm_le_fst (W := W) fun g hg => h0 g (hW hg)
  exact ⟨c, hc.le, W, hW, hd, fun q hq => (norm_snd_le q).trans (hcW q hq)⟩

/-- The min-max values below the dimension of the kernel vanish. -/
theorem minMaxValue_eq_zero {G : Submodule ℝ (E × F)} (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) {j : ℕ}
    (hj : j < Module.finrank ℝ (graphKer G)) : minMaxValue G j = 0 := by
  refine le_antisymm ?_ (minMaxValue_nonneg G j)
  obtain ⟨K', hK', hd⟩ := exists_le_finrank_eq (Nat.succ_le_of_lt hj)
  have hU : K' ≤ G.map (LinearMap.fst ℝ E F) := fun k hk => ⟨(k, 0), hK' hk, rfl⟩
  refine minMaxValue_le le_rfl inf_le_left ((finrank_lift h0 hU).trans hd) ?_
  rintro ⟨x, l⟩ ⟨hq, hx⟩
  have hx' : (x, (0 : F)) ∈ G := hK' hx
  have h1 := G.sub_mem hq hx'
  rw [Prod.mk_sub_mk, sub_self] at h1
  have h2 : l = 0 := by simpa using h0 _ h1
  simp [h2]

/-- The min-max values from the dimension of the kernel on are positive. -/
theorem minMaxValue_pos {G : Submodule ℝ (E × F)} (hG : IsClosed (G : Set (E × F))) (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0)
    (hc : CompactDomain G) {j : ℕ} (hj : ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = j + 1)
    (hd : Module.finrank ℝ (graphKer G) ≤ j) : 0 < minMaxValue G j := by
  have hK := hc.finiteDimensional_ker
  obtain ⟨c, hc0, hcG⟩ := exists_norm_snd_ge hG hc
  refine hc0.trans_le (le_csInf (minMaxValue_nonempty h0 hj) ?_)
  rintro x ⟨hx, W, hW, hWd, hb⟩
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨q, hq, hq0, hqU⟩ := exists_orthogonal (U := graphKer G) h0 hW (by omega)
  exact le_of_mul_le_mul_right ((hcG q (hW hq) hqU).trans (hb q hq)) (norm_pos_iff.2 hq0)

/-- One half of `minMaxValue_close`. -/
theorem minMaxValue_close_aux {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {G : Submodule ℝ (E × F)}
    {G' : Submodule ℝ (E × F')} (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) (h0' : ∀ g, ((0 : E), g) ∈ G' → g = 0) {R R' : E →L[ℝ] E}
    (hR : IsResolvent G R) (hR' : IsResolvent G' R') {j : ℕ}
    (hj : ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = j + 1) :
    (1 + minMaxValue G j ^ 2)⁻¹ - (1 + minMaxValue G' j ^ 2)⁻¹ ≤ ‖R - R'‖ := by
  have hclosed : IsClosed {a : ℝ | (1 + a ^ 2)⁻¹ - (1 + minMaxValue G' j ^ 2)⁻¹ ≤ ‖R - R'‖} :=
    isClosed_le (((continuous_const.add (continuous_pow 2)).inv₀ fun a : ℝ => (by positivity : (1 + a ^ 2) ≠ 0)).sub
      continuous_const) continuous_const
  refine closure_minimal ?_ hclosed (csInf_mem_closure (minMaxValue_nonempty h0 hj) (minMaxValue_bddBelow G j))
  rintro a ⟨ha, W, hW, hd, hb⟩
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  by_contra hlt0
  have hlt : ‖R - R'‖ < (1 + a ^ 2)⁻¹ - (1 + minMaxValue G' j ^ 2)⁻¹ := not_le.1 hlt0
  set y := minMaxValue G' j with hy
  set μ := (1 + a ^ 2)⁻¹ - ‖R - R'‖ with hμ
  have hyμ : (1 + y ^ 2)⁻¹ < μ := by rw [hμ]; linarith
  have hμ0 : 0 < μ := lt_trans (by positivity) hyμ
  let V : Submodule ℝ E := W.map (LinearMap.fst ℝ E F)
  have hVd : Module.finrank ℝ V = j + 1 := by
    rw [← hd, ← LinearMap.finrank_range_of_inj (fst_injective h0 hW), LinearMap.range_comp, Submodule.range_subtype]
  have hV : ∀ u ∈ V, μ * ‖u‖ ^ 2 ≤ inner ℝ (R' u) u := by
    rintro _ ⟨p, hp, rfl⟩
    change μ * ‖p.1‖ ^ 2 ≤ inner ℝ (R' p.1) p.1
    obtain ⟨g, -, hg, he⟩ := hR.energy p.1
    have h1 := hg p (hW hp)
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 := real_inner_le_norm p.2 g
    have h3 := real_inner_le_norm p.1 (R p.1)
    have h4 := mul_le_mul_of_nonneg_right (hb p hp) (norm_nonneg g)
    have h5 : ‖p.1‖ ≤ a * ‖g‖ + ‖R p.1‖ := by
      rcases (norm_nonneg p.1).eq_or_lt with h | h
      · rw [← h]; positivity
      · refine le_of_mul_le_mul_left ?_ h
        nlinarith
    have h6 : ‖p.1‖ ^ 2 ≤ (1 + a ^ 2) * inner ℝ (R p.1) p.1 := by
      rw [← he]
      refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
      nlinarith [sq_nonneg (‖g‖ - a * ‖R p.1‖)]
    have h7 : (1 + a ^ 2)⁻¹ * ‖p.1‖ ^ 2 ≤ inner ℝ (R p.1) p.1 := (inv_mul_le_iff₀ (by positivity)).2 h6
    have h8 : inner ℝ (R p.1) p.1 - inner ℝ (R' p.1) p.1 ≤ ‖R - R'‖ * ‖p.1‖ ^ 2 := by
      rw [← inner_sub_left, ← sub_apply]
      refine (real_inner_le_norm _ _).trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((R - R').le_opNorm _) (norm_nonneg _)
    rw [hμ, sub_mul]
    linarith
  have hinj : Function.Injective ((R' : E →ₗ[ℝ] E).comp V.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 := hV u u.2
    have h2 : R' u = 0 := hu
    rw [h2, inner_zero_left] at h1
    have h3 : ‖(u : E)‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact Subtype.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  let U : Submodule ℝ E := V.map (R' : E →ₗ[ℝ] E)
  have hUd : Module.finrank ℝ U = j + 1 := by
    rw [← hVd, ← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]
  have hU : U ≤ G'.map (LinearMap.fst ℝ E F') := by
    rintro _ ⟨u, -, rfl⟩
    obtain ⟨g, hg, -⟩ := hR' u
    exact ⟨_, hg, rfl⟩
  have hkey : ∀ q ∈ G' ⊓ U.comap (LinearMap.fst ℝ E F'), ‖q.2‖ ^ 2 ≤ (μ⁻¹ - 1) * ‖q.1‖ ^ 2 := by
    rintro ⟨x, l⟩ ⟨hq, u, hu, hx⟩
    obtain rfl : R' u = x := hx
    obtain ⟨g, hg, -, he⟩ := hR'.energy u
    have h1 : l = g := by
      have h2 := G'.sub_mem hq hg
      rw [Prod.mk_sub_mk, sub_self] at h2
      exact sub_eq_zero.1 (h0' _ h2)
    change ‖l‖ ^ 2 ≤ (μ⁻¹ - 1) * ‖R' u‖ ^ 2
    rw [h1]
    have h3 := hV u hu
    have h4 := real_inner_le_norm (R' u) u
    set I := inner ℝ (R' u) u
    have hI : 0 ≤ I := by rw [← he]; positivity
    have h5 : I ≤ μ⁻¹ * ‖R' u‖ ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hμ0]
      rcases hI.eq_or_lt with h | h
      · rw [← h, zero_mul]; positivity
      · refine le_of_mul_le_mul_left ?_ h
        calc I * (I * μ) = μ * I ^ 2 := by ring
          _ ≤ μ * (‖R' u‖ * ‖u‖) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hI h4 2) hμ0.le
          _ = μ * ‖u‖ ^ 2 * ‖R' u‖ ^ 2 := by ring
          _ ≤ I * ‖R' u‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    linarith
  have hWd := finrank_lift h0' hU
  rw [hUd] at hWd
  have hμ1 : 0 ≤ μ⁻¹ - 1 := by
    have h1 : (1 + a ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg a])
    have h2 : 1 ≤ μ⁻¹ := (one_le_inv₀ hμ0).2 (by linarith [norm_nonneg (R - R')])
    linarith
  have h1 := minMaxValue_le (Real.sqrt_nonneg (μ⁻¹ - 1)) inf_le_left hWd fun q hq => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hμ1]
    exact hkey q hq
  rw [← hy] at h1
  have h2 := pow_le_pow_left₀ (minMaxValue_nonneg G' j) h1 2
  rw [Real.sq_sqrt hμ1] at h2
  have h3 : μ ≤ (1 + y ^ 2)⁻¹ := (le_inv_comm₀ hμ0 (by positivity)).2 (by linarith)
  exact absurd hyμ (not_lt.2 h3)

/-! ### FROZEN statements -/

/-- The list of positive singular values is unique. -/
theorem IsSingularList.unique {G : Submodule ℝ (E × F)} {σ τ : ℕ → ℝ} (h : IsSingularList G σ) (h' : IsSingularList G τ) : σ = τ := by
  exact funext fun j => le_antisymm (h'.le h j) (h.le h' j)

/-- A closed operator with a compact graph domain and an infinite-dimensional range has a list of positive singular values. -/
theorem exists_isSingularList [CompleteSpace E] [CompleteSpace F] {G : Submodule ℝ (E × F)} (hG : IsClosed (G : Set (E × F)))
    (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) (hc : CompactDomain G)
    (hinf : ¬ FiniteDimensional ℝ (G.map (LinearMap.snd ℝ E F))) : IsSingularList G (singularValue G) := by
  have h := exists_singularList hG h0 hc hinf
  rw [singularValue, dite_eq_left h]
  exact h.choose_spec

/-- Each closed graph has exactly one resolvent, of norm at most one. It is compact if the graph domain is. -/
theorem exists_isResolvent [CompleteSpace E] [CompleteSpace F] {G : Submodule ℝ (E × F)} (hG : IsClosed (G : Set (E × F))) :
    ∃ R, IsResolvent G R ∧ ‖R‖ ≤ 1 ∧ (∀ R', IsResolvent G R' → R' = R) ∧ (CompactDomain G → IsCompactOperator R) := by
  obtain ⟨R, hR⟩ := exists_resolvent_aux hG
  refine ⟨R, hR, R.opNorm_le_bound zero_le_one fun h => ?_, fun R' hR' => hR.unique hR', fun hc => hc.isCompactOperator (M := 1) fun h => ?_⟩
  · obtain ⟨g, -, -, h1, -⟩ := hR.bound h
    rwa [one_mul]
  · obtain ⟨g, hg, -, h1, h2⟩ := hR.bound h
    exact ⟨g, hg, by rwa [one_mul], by rwa [one_mul]⟩

/-- If `‖u‖ ≤ C ‖L u‖` on the domain, then `(L* L)⁻¹` exists, exactly once; it is compact if the graph domain is. -/
theorem exists_isGramInverse [CompleteSpace E] [CompleteSpace F] {G : Submodule ℝ (E × F)} (hG : IsClosed (G : Set (E × F))) {C : ℝ}
    (hb : ∀ p ∈ G, ‖p.1‖ ≤ C * ‖p.2‖) :
    ∃ R, IsGramInverse G R ∧ (∀ R', IsGramInverse G R' → R' = R) ∧ (CompactDomain G → IsCompactOperator R) := by
  obtain ⟨R, hR⟩ := exists_gramInverse_aux hG hb
  refine ⟨R, hR, fun R' hR' => hR.unique hb hR', fun hc => hc.isCompactOperator (M := max (C ^ 2) |C|) fun h => ?_⟩
  obtain ⟨g, hg, -, h1, h2⟩ := hR.bound hb h
  exact ⟨g, hg, h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)),
    h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h))⟩

/-- Min-max: with a kernel of dimension `d`, the positive singular values are the min-max values from the index `d` on. A compact graph
domain makes the kernel finite-dimensional. -/
theorem minMaxValue_eq [CompleteSpace E] [CompleteSpace F] {G : Submodule ℝ (E × F)} (hG : IsClosed (G : Set (E × F)))
    (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) (hc : CompactDomain G) {σ : ℕ → ℝ} (h : IsSingularList G σ) :
    FiniteDimensional ℝ (graphKer G) ∧ (∀ i, minMaxValue G (Module.finrank ℝ (graphKer G) + i) = σ i) ∧
      ∀ j < Module.finrank ℝ (graphKer G), minMaxValue G j = 0 := by
  obtain ⟨hm, hpos, -, f, g, hf, hg, hfg, hgf, hcompl⟩ := h
  have hK := hc.finiteDimensional_ker
  have hkf : ∀ k ∈ graphKer G, ∀ m, inner ℝ k (f m) = 0 := fun k hk m => by
    have h1 := hgf m (k, 0) hk
    rw [inner_zero_left] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (hpos m).ne'
  have hUfin : ∀ n, FiniteDimensional ℝ (Submodule.span ℝ (f '' (Finset.range n : Set ℕ))) := fun n =>
    FiniteDimensional.span_of_finite ℝ ((Finset.range n).finite_toSet.image f)
  have hspan : ∀ n, Module.finrank ℝ (Submodule.span ℝ (f '' (Finset.range n : Set ℕ))) = n := fun n => by
    have h1 := finrank_span_eq_card (hf.linearIndependent.comp (fun i : Fin n => (i : ℕ)) Fin.val_injective)
    rw [Fintype.card_fin] at h1
    have h2 : range (f ∘ fun i : Fin n => (i : ℕ)) = f '' (Finset.range n : Set ℕ) := by
      rw [range_comp]
      congr 1
      ext x
      simp only [mem_range, Finset.coe_range, mem_Iio]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [← h2]
    exact h1
  have hdim : ∀ n, Module.finrank ℝ (graphKer G ⊔ Submodule.span ℝ (f '' (Finset.range n : Set ℕ)) : Submodule ℝ E) =
      Module.finrank ℝ (graphKer G) + n := fun n => by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (graphKer G) (Submodule.span ℝ (f '' (Finset.range n : Set ℕ)))
    have h2 : Submodule.span ℝ (f '' (Finset.range n : Set ℕ)) ≤ (graphKer G)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨m, -, rfl⟩
      exact (Submodule.mem_orthogonal _ _).2 fun k hk => hkf k hk m
    have h3 : graphKer G ⊓ Submodule.span ℝ (f '' (Finset.range n : Set ℕ)) = ⊥ :=
      le_bot_iff.1 ((inf_le_inf_left _ h2).trans (Submodule.inf_orthogonal_eq_bot _).le)
    rw [h3, finrank_bot, add_zero, hspan] at h1
    exact h1
  refine ⟨hK, fun i => le_antisymm ?_ ?_, fun j hj => minMaxValue_eq_zero h0 hj⟩
  · have hU : graphKer G ⊔ Submodule.span ℝ (f '' (Finset.range (i + 1) : Set ℕ)) ≤ G.map (LinearMap.fst ℝ E F) := by
      refine sup_le (fun k hk => ⟨(k, 0), hk, rfl⟩) (Submodule.span_le.2 ?_)
      rintro _ ⟨m, -, rfl⟩
      exact ⟨_, hfg m, rfl⟩
    refine minMaxValue_le (hpos i).le inf_le_left ((finrank_lift h0 hU).trans (hdim (i + 1))) ?_
    rintro ⟨x, l⟩ ⟨hq, hx⟩
    obtain ⟨k, hk, z, hz, hkz⟩ := Submodule.mem_sup.1 hx
    obtain rfl : k + z = x := hkz
    obtain ⟨a, rfl⟩ : ∃ a : ℕ → ℝ, ∑ m ∈ Finset.range (i + 1), a m • f m = z := by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 hz
      refine ⟨fun m => if hm : m ∈ Finset.range (i + 1) then a ⟨m, hm⟩ else 0, ?_⟩
      rw [← ha, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun m _ => by simp only [m.2, dite_true]
    have hk' : (k, (0 : F)) ∈ G := hk
    have h1 : (k + ∑ m ∈ Finset.range (i + 1), a m • f m, ∑ m ∈ Finset.range (i + 1), (a m * σ m) • g m) ∈ G := by
      have h2 := G.add_mem hk' (G.sum_mem fun m (_ : m ∈ Finset.range (i + 1)) => G.smul_mem (a m) (hfg m))
      convert h2 using 1
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, smul_smul]
    have h2 : l = ∑ m ∈ Finset.range (i + 1), (a m * σ m) • g m := by
      have h3 := G.sub_mem hq h1
      rw [Prod.mk_sub_mk, sub_self] at h3
      exact sub_eq_zero.1 (h0 _ h3)
    have h3 : inner ℝ k (∑ m ∈ Finset.range (i + 1), a m • f m) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun m _ => by rw [inner_smul_right, hkf k hk, mul_zero]
    change ‖l‖ ≤ σ i * ‖k + ∑ m ∈ Finset.range (i + 1), a m • f m‖
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (hpos i).le (norm_nonneg _)) |>.2
    rw [h2, mul_pow, norm_add_sq_real, h3, orthonormal_norm_sq_sum hg, orthonormal_norm_sq_sum hf]
    have h4 : ∑ m ∈ Finset.range (i + 1), (a m * σ m) ^ 2 ≤ σ i ^ 2 * ∑ m ∈ Finset.range (i + 1), a m ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hmi => ?_
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hpos m).le (hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hmi))) 2) (sq_nonneg _)
    nlinarith [mul_nonneg (sq_nonneg (σ i)) (sq_nonneg ‖k‖)]
  · have hne : ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = Module.finrank ℝ (graphKer G) + i + 1 := by
      have hU : graphKer G ⊔ Submodule.span ℝ (f '' (Finset.range (i + 1) : Set ℕ)) ≤ G.map (LinearMap.fst ℝ E F) := by
        refine sup_le (fun k hk => ⟨(k, 0), hk, rfl⟩) (Submodule.span_le.2 ?_)
        rintro _ ⟨m, -, rfl⟩
        exact ⟨_, hfg m, rfl⟩
      exact ⟨_, inf_le_left, (finrank_lift h0 hU).trans (hdim (i + 1))⟩
    refine le_csInf (minMaxValue_nonempty h0 hne) ?_
    rintro x ⟨hx, W, hW, hd, hb⟩
    have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
    obtain ⟨q, hq, hq0, hqU⟩ := exists_orthogonal (U := graphKer G ⊔ Submodule.span ℝ (f '' (Finset.range i : Set ℕ))) h0 hW
      (by rw [hdim, hd]; exact Nat.lt_succ_self _)
    have h1 := norm_snd_ge hG hm hpos hf hg hfg hgf hcompl (hW hq) (fun k hk => hqU k (Submodule.mem_sup_left hk)) (i := i)
      fun m hmi => hqU _ (Submodule.mem_sup_right (Submodule.subset_span ⟨m, Finset.mem_coe.2 (Finset.mem_range.2 hmi), rfl⟩))
    exact le_of_mul_le_mul_right (h1.trans (hb q hq)) (norm_pos_iff.2 hq0)

/-- Min-max on a subspace that is dense in the graph gives the same values. -/
theorem minMaxValue_closure {G : Submodule ℝ (E × F)} (h0 : ∀ g, ((0 : E), g) ∈ G.topologicalClosure → g = 0) {j : ℕ}
    (hj : ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = j + 1) :
    minMaxValue G.topologicalClosure j = minMaxValue G j := by
  have h0G : ∀ g, ((0 : E), g) ∈ G → g = 0 := fun g hg => h0 g (G.le_topologicalClosure hg)
  have hj' : ∃ W : Submodule ℝ (E × F), W ≤ G.topologicalClosure ∧ Module.finrank ℝ W = j + 1 := by
    obtain ⟨W, hW, hd⟩ := hj
    exact ⟨W, hW.trans G.le_topologicalClosure, hd⟩
  refine le_antisymm (csInf_le_csInf (minMaxValue_bddBelow _ j) (minMaxValue_nonempty h0G hj) ?_)
    (le_csInf (minMaxValue_nonempty h0 hj') ?_)
  · rintro x ⟨hx, W, hW, hd, hb⟩
    exact ⟨hx, W, hW.trans G.le_topologicalClosure, hd, hb⟩
  · rintro x ⟨hx, W, hW, hd, hb⟩
    have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
    have h1 : ∀ η ∈ Ioo (0 : ℝ) 1, minMaxValue G j ≤ (x + η) / (1 - η) := fun η hη => by
      obtain ⟨δ, hδ, h⟩ := exists_perturbation (W := W) (fun g hg => h0 g (hW hg)) hη.1 hη.2
      obtain ⟨W', hW', hd', hb'⟩ := h G fun i => by
        obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.1 (hW (Module.finBasis ℝ W i).2) δ hδ
        exact ⟨p, hp, by rw [← dist_eq_norm, dist_comm]; exact hd.le⟩
      exact minMaxValue_le (div_nonneg (add_nonneg hx hη.1.le) (by linarith [hη.2])) hW' (hd'.trans hd) (hb' x hx hb)
    have h2 : Tendsto (fun η : ℝ => (x + η) / (1 - η)) (𝓝[>] 0) (𝓝 ((x + 0) / (1 - 0))) :=
      ((tendsto_const_nhds.add tendsto_id).div (tendsto_const_nhds.sub tendsto_id) (by norm_num)).mono_left nhdsWithin_le_nhds
    rw [add_zero, sub_zero, div_one] at h2
    exact ge_of_tendsto h2 (mem_of_superset (Ioo_mem_nhdsGT one_pos) h1)

/-- The min-max values are as close as the resolvents: `|(1 + x²)⁻¹ - (1 + y²)⁻¹| ≤ ‖R - R'‖` for the `j`-th values `x`, `y` of two closed
operators whose domains have dimension at least `j + 1`. The targets can differ. -/
theorem minMaxValue_close {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {G : Submodule ℝ (E × F)}
    {G' : Submodule ℝ (E × F')} (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) (h0' : ∀ g, ((0 : E), g) ∈ G' → g = 0) {R R' : E →L[ℝ] E}
    (hR : IsResolvent G R) (hR' : IsResolvent G' R') {j : ℕ}
    (hj : ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = j + 1)
    (hj' : ∃ W : Submodule ℝ (E × F'), W ≤ G' ∧ Module.finrank ℝ W = j + 1) :
    |(1 + minMaxValue G j ^ 2)⁻¹ - (1 + minMaxValue G' j ^ 2)⁻¹| ≤ ‖R - R'‖ := by
  refine abs_sub_le_iff.2 ⟨minMaxValue_close_aux h0 h0' hR hR' hj, ?_⟩
  rw [norm_sub_rev]
  exact minMaxValue_close_aux h0' h0 hR' hR hj'

end HalfStrip
