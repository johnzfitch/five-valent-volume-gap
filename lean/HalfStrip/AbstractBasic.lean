/-
Closed operators given by their graph: subsequences in a compact graph domain, the kernel, and the two resolvents `(1 + L* L)⁻¹` and
`(L* L)⁻¹`. These are the lemmas behind `HalfStrip/Abstract.lean` and `HalfStrip/AbstractConvergence.lean`.
-/
import HalfStrip.Cells
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace HalfStrip

open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Compact graph domains -/

/-- A bounded sequence of graph elements has a subsequence whose first components converge. -/
theorem CompactDomain.exists_subseq {G : Submodule ℝ (E × F)} (hc : CompactDomain G) {q : ℕ → E × F} (hq : ∀ n, q n ∈ G) {C : ℝ}
    (hC : ∀ n, ‖q n‖ ≤ C) : ∃ x : E, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun n => (q (ψ n)).1) atTop (𝓝 x) := by
  have hM : 0 < max C 1 := lt_max_of_lt_right one_pos
  set M := max C 1
  have hs : ∀ n, ‖M⁻¹ • q n‖ ≤ 1 := fun n => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hM.le, inv_mul_le_iff₀ hM, mul_one]
    exact (hC n).trans (le_max_left _ _)
  have hmem : ∀ n, M⁻¹ • (q n).1 ∈ closure {x : E | ∃ y, (x, y) ∈ G ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1} := fun n =>
    subset_closure ⟨M⁻¹ • (q n).2, G.smul_mem M⁻¹ (hq n), (norm_fst_le _).trans (hs n), (norm_snd_le _).trans (hs n)⟩
  obtain ⟨x, -, ψ, hψ, hx⟩ := hc.tendsto_subseq hmem
  refine ⟨M • x, ψ, hψ, (hx.const_smul M).congr fun n => ?_⟩
  simp [smul_smul, hM.ne']

/-- The converse: subsequences with convergent first components make the graph domain compact. -/
theorem CompactDomain.of_subseq {G : Submodule ℝ (E × F)}
    (h : ∀ q : ℕ → E × F, (∀ n, q n ∈ G) → (∀ n, ‖q n‖ ≤ 1) →
      ∃ x : E, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun n => (q (ψ n)).1) atTop (𝓝 x)) : CompactDomain G := by
  apply IsSeqCompact.isCompact
  intro u hu
  have h1 : ∀ n : ℕ, ∃ p ∈ G, ‖p‖ ≤ 1 ∧ dist (u n) p.1 < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨x, ⟨y, hy, hx1, hy1⟩, hd⟩ := Metric.mem_closure_iff.1 (hu n) _ (Nat.one_div_pos_of_nat (n := n))
    exact ⟨(x, y), hy, max_le hx1 hy1, hd⟩
  choose q hq hq1 hd using h1
  obtain ⟨x, ψ, hψ, hx⟩ := h q hq hq1
  have h2 : Tendsto (fun n => u (ψ n)) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_dist hx ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    rw [dist_comm]
    exact (hd _).le
  exact ⟨x, isClosed_closure.mem_of_tendsto h2 (Eventually.of_forall fun n => hu _), ψ, hψ, h2⟩

/-- A compact graph domain has no bounded sequence of graph elements with separated first components. -/
theorem CompactDomain.not_separated {G : Submodule ℝ (E × F)} (hc : CompactDomain G) {q : ℕ → E × F} (hq : ∀ n, q n ∈ G) {C : ℝ}
    (hC : ∀ n, ‖q n‖ ≤ C) (hs : Pairwise fun m n => 1 ≤ ‖(q m).1 - (q n).1‖) : False := by
  obtain ⟨x, ψ, hψ, hx⟩ := hc.exists_subseq hq hC
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hx.cauchySeq 1 one_pos
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at h1
  exact absurd (hs (hψ.injective.ne (Nat.succ_ne_self N))) (not_le.2 h1)

theorem mem_graphKer {G : Submodule ℝ (E × F)} {x : E} : x ∈ graphKer G ↔ (x, (0 : F)) ∈ G := Iff.rfl

/-- The kernel of an operator with a compact graph domain is finite-dimensional. -/
theorem CompactDomain.finiteDimensional_ker {G : Submodule ℝ (E × F)} (hc : CompactDomain G) : FiniteDimensional ℝ (graphKer G) := by
  by_contra hinf
  obtain ⟨R, f, -, hf, hs⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) (E := graphKer G) hinf
  refine hc.not_separated (q := fun n => ((f n : E), (0 : F))) (C := R) (fun n => (f n).2) (fun n => ?_) fun m n hmn => hs hmn
  have h1 : ‖(f n : E)‖ ≤ R := hf n
  exact max_le h1 (by simpa using (norm_nonneg _).trans h1)

/-- The first projection is injective on a subspace of the graph of an operator. -/
theorem fst_injective {G : Submodule ℝ (E × F)} (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) {W : Submodule ℝ (E × F)} (hW : W ≤ G) :
    Function.Injective ((LinearMap.fst ℝ E F).comp W.subtype) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨x, y⟩, hp⟩ hx
  obtain rfl : x = 0 := hx
  obtain rfl := h0 y (hW hp)
  rfl

/-! ### The two resolvents -/

/-- The energy identity of the resolvent. -/
theorem IsResolvent.energy {G : Submodule ℝ (E × F)} {R : E →L[ℝ] E} (hR : IsResolvent G R) (h : E) :
    ∃ g, (R h, g) ∈ G ∧ (∀ p ∈ G, inner ℝ p.2 g + inner ℝ p.1 (R h) = inner ℝ p.1 h) ∧ ‖g‖ ^ 2 + ‖R h‖ ^ 2 = inner ℝ (R h) h := by
  obtain ⟨g, hg, hp⟩ := hR h
  refine ⟨g, hg, hp, ?_⟩
  simpa using hp _ hg

theorem IsResolvent.symm {G : Submodule ℝ (E × F)} {R : E →L[ℝ] E} (hR : IsResolvent G R) (x y : E) :
    inner ℝ (R x) y = inner ℝ x (R y) := by
  obtain ⟨g, hg, hp⟩ := hR x
  obtain ⟨g', hg', hp'⟩ := hR y
  have h1 := hp _ hg'
  have h2 := hp' _ hg
  simp only at h1 h2
  rw [← h2, real_inner_comm (R y) x, ← h1, real_inner_comm g g', real_inner_comm (R x) (R y)]

theorem IsResolvent.nonneg {G : Submodule ℝ (E × F)} {R : E →L[ℝ] E} (hR : IsResolvent G R) (x : E) : 0 ≤ inner ℝ (R x) x := by
  obtain ⟨g, -, -, h⟩ := hR.energy x
  rw [← h]; positivity

theorem IsResolvent.unique {G : Submodule ℝ (E × F)} {R R' : E →L[ℝ] E} (hR : IsResolvent G R) (hR' : IsResolvent G R') : R' = R := by
  ext h
  obtain ⟨g, hg, hp⟩ := hR h
  obtain ⟨g', hg', hp'⟩ := hR' h
  have h1 := hp _ (G.sub_mem hg' hg)
  have h2 := hp' _ (G.sub_mem hg' hg)
  simp only [Prod.mk_sub_mk] at h1 h2
  have h3 : inner ℝ (g' - g) (g' - g) + inner ℝ (R' h - R h) (R' h - R h) = (0 : ℝ) := by
    rw [inner_sub_right (g' - g), inner_sub_right (R' h - R h)]; linarith
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h3
  have h4 : ‖R' h - R h‖ = 0 := by nlinarith [sq_nonneg ‖g' - g‖, sq_nonneg ‖R' h - R h‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

theorem IsGramInverse.unique {G : Submodule ℝ (E × F)} {C : ℝ} (hb : ∀ p ∈ G, ‖p.1‖ ≤ C * ‖p.2‖) {R R' : E →L[ℝ] E}
    (hR : IsGramInverse G R) (hR' : IsGramInverse G R') : R' = R := by
  ext h
  obtain ⟨g, hg, hp⟩ := hR h
  obtain ⟨g', hg', hp'⟩ := hR' h
  have h1 := hp _ (G.sub_mem hg' hg)
  have h2 := hp' _ (G.sub_mem hg' hg)
  simp only [Prod.mk_sub_mk] at h1 h2
  have h3 : inner ℝ (g' - g) (g' - g) = (0 : ℝ) := by rw [inner_sub_right (g' - g)]; linarith
  have h4 := hb _ (G.sub_mem hg' hg)
  simp only [Prod.mk_sub_mk, inner_self_eq_zero.1 h3, norm_zero, mul_zero] at h4
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)

/-- The bounds of the resolvent and its image under `L`. -/
theorem IsResolvent.bound {G : Submodule ℝ (E × F)} {R : E →L[ℝ] E} (hR : IsResolvent G R) (h : E) :
    ∃ g, (R h, g) ∈ G ∧ (∀ p ∈ G, inner ℝ p.2 g + inner ℝ p.1 (R h) = inner ℝ p.1 h) ∧ ‖R h‖ ≤ ‖h‖ ∧ ‖g‖ ≤ ‖h‖ := by
  obtain ⟨g, hg, hp, he⟩ := hR.energy h
  have h1 := real_inner_le_norm (R h) h
  have h2 : ‖R h‖ ≤ ‖h‖ := by
    by_contra hlt
    nlinarith [norm_nonneg (R h), norm_nonneg h, sq_nonneg ‖g‖]
  exact ⟨g, hg, hp, h2, abs_le_of_sq_le_sq' (by nlinarith [norm_nonneg (R h), norm_nonneg h]) (norm_nonneg h) |>.2⟩

/-- The bounds of `(L* L)⁻¹` and its image under `L`. -/
theorem IsGramInverse.bound {G : Submodule ℝ (E × F)} {C : ℝ} (hb : ∀ p ∈ G, ‖p.1‖ ≤ C * ‖p.2‖) {R : E →L[ℝ] E}
    (hR : IsGramInverse G R) (h : E) :
    ∃ g, (R h, g) ∈ G ∧ (∀ p ∈ G, inner ℝ p.2 g = inner ℝ p.1 h) ∧ ‖R h‖ ≤ C ^ 2 * ‖h‖ ∧ ‖g‖ ≤ |C| * ‖h‖ := by
  obtain ⟨g, hg, hp⟩ := hR h
  have h1 := real_inner_le_norm (R h) h
  have h2 : ‖R h‖ ≤ |C| * ‖g‖ := (hb _ hg).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg g))
  have h3 : ‖g‖ ^ 2 = inner ℝ (R h) h := by simpa using hp _ hg
  have h4 : ‖g‖ ≤ |C| * ‖h‖ := by
    rcases (norm_nonneg g).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_left ?_ h0
      nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg h)]
  refine ⟨g, hg, hp, h2.trans ?_, h4⟩
  rw [← sq_abs C]
  nlinarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg C)]

/-- An operator that maps into a compact graph domain, with a bound in the graph norm, is compact. -/
theorem CompactDomain.isCompactOperator {G : Submodule ℝ (E × F)} (hc : CompactDomain G) {R : E →L[ℝ] E} {M : ℝ}
    (hR : ∀ h, ∃ g, (R h, g) ∈ G ∧ ‖R h‖ ≤ M * ‖h‖ ∧ ‖g‖ ≤ M * ‖h‖) : IsCompactOperator R := by
  have hM : 0 < max M 1 := lt_max_of_lt_right one_pos
  refine ⟨_, hc, mem_of_superset (Metric.closedBall_mem_nhds 0 (inv_pos.2 hM)) fun h hh => subset_closure ?_⟩
  obtain ⟨g, hg, h1, h2⟩ := hR h
  have h3 : M * ‖h‖ ≤ 1 := by
    rw [mem_closedBall_zero_iff] at hh
    calc M * ‖h‖ ≤ max M 1 * (max M 1)⁻¹ := mul_le_mul (le_max_left _ _) hh (norm_nonneg h) hM.le
      _ = 1 := mul_inv_cancel₀ hM.ne'
  exact ⟨g, hg, h1.trans h3, h2.trans h3⟩

section Hilbert

variable [CompleteSpace E] [CompleteSpace F]

/-- The graph as a subspace of the Hilbert space `E ⊕ F`. -/
noncomputable def hilbertGraph (G : Submodule ℝ (E × F)) : Submodule ℝ (WithLp 2 (E × F)) :=
  G.comap (WithLp.linearEquiv 2 ℝ (E × F)).toLinearMap

/-- The two projections of the graph. -/
noncomputable def graphFst (G : Submodule ℝ (E × F)) : hilbertGraph G →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E F) ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap ∘L (hilbertGraph G).subtypeL

noncomputable def graphSnd (G : Submodule ℝ (E × F)) : hilbertGraph G →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ E F) ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap ∘L (hilbertGraph G).subtypeL

omit [CompleteSpace E] [CompleteSpace F] in
theorem graph_mem {G : Submodule ℝ (E × F)} (v : hilbertGraph G) : (graphFst G v, graphSnd G v) ∈ G := v.2

omit [CompleteSpace E] [CompleteSpace F] in
theorem exists_graph {G : Submodule ℝ (E × F)} {p : E × F} (hp : p ∈ G) : ∃ v : hilbertGraph G, graphFst G v = p.1 ∧ graphSnd G v = p.2 :=
  ⟨⟨WithLp.toLp 2 p, hp⟩, rfl, rfl⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem graph_inner {G : Submodule ℝ (E × F)} (v w : hilbertGraph G) :
    inner ℝ v w = inner ℝ (graphFst G v) (graphFst G w) + inner ℝ (graphSnd G v) (graphSnd G w) := rfl

theorem completeSpace_hilbertGraph {G : Submodule ℝ (E × F)} (hG : IsClosed (G : Set (E × F))) : CompleteSpace (hilbertGraph G) :=
  (hG.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous).completeSpace_coe

theorem exists_resolvent_aux {G : Submodule ℝ (E × F)} (hG : IsClosed (G : Set (E × F))) : ∃ R, IsResolvent G R := by
  have := completeSpace_hilbertGraph hG
  refine ⟨graphFst G ∘L ContinuousLinearMap.adjoint (graphFst G), fun h => ⟨graphSnd G (ContinuousLinearMap.adjoint (graphFst G) h),
    graph_mem _, fun p hp => ?_⟩⟩
  obtain ⟨v, h1, h2⟩ := exists_graph hp
  have h3 := ContinuousLinearMap.adjoint_inner_right (graphFst G) v h
  rw [graph_inner, add_comm] at h3
  rw [← h1, ← h2]
  exact h3

theorem exists_gramInverse_aux {G : Submodule ℝ (E × F)} (hG : IsClosed (G : Set (E × F))) {C : ℝ}
    (hb : ∀ p ∈ G, ‖p.1‖ ≤ C * ‖p.2‖) : ∃ R, IsGramInverse G R := by
  have := completeSpace_hilbertGraph hG
  let B : hilbertGraph G →L[ℝ] hilbertGraph G →L[ℝ] ℝ := (innerSL ℝ).bilinearComp (graphSnd G) (graphSnd G)
  have hB : ∀ v w, B v w = inner ℝ (graphSnd G v) (graphSnd G w) := fun v w => rfl
  have hco : IsCoercive B := by
    have hpos : 0 < 1 + C ^ 2 := by positivity
    refine ⟨(1 + C ^ 2)⁻¹, inv_pos.2 hpos, fun v => ?_⟩
    have h1 := graph_inner v v
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hb _ (graph_mem v)) 2
    simp only [real_inner_self_eq_norm_sq] at h1
    rw [hB, real_inner_self_eq_norm_sq, mul_assoc, inv_mul_le_iff₀ hpos]
    simp only [mul_pow] at h2
    nlinarith
  let A := hco.continuousLinearEquivOfBilin
  have hA : ∀ v w, inner ℝ (A v) w = B v w := fun v w => hco.continuousLinearEquivOfBilin_apply v w
  refine ⟨graphFst G ∘L A.symm.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (graphFst G),
    fun h => ⟨graphSnd G (A.symm (ContinuousLinearMap.adjoint (graphFst G) h)), graph_mem _, fun p hp => ?_⟩⟩
  obtain ⟨v, h1, h2⟩ := exists_graph hp
  have h3 := hA (A.symm (ContinuousLinearMap.adjoint (graphFst G) h)) v
  rw [ContinuousLinearEquiv.apply_symm_apply, hB, ContinuousLinearMap.adjoint_inner_left] at h3
  rw [← h1, ← h2, real_inner_comm, ← h3, real_inner_comm]

end Hilbert

end HalfStrip
