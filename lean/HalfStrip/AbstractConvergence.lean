/-
Norm convergence of resolvents from graph limits: the functional-analytic part of Theorem 6.1 of "Four Outer Spins at Fixed Differences"
(`patterns.tex`, Section 6) and of Theorem 8.1 of "The Spectrum on the Half-Strip" (`strip.tex`, Section 8).
-/
import HalfStrip.Abstract

namespace HalfStrip

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### FROZEN definition -/

/-- The graphs `Gn` tend to the graph `G`, compactly in the source: a set `D` that spans a dense part of `G` consists of strong limits of graph
elements, and each bounded sequence of graph elements along a subsequence of the graphs has a further subsequence whose first components
converge strongly and whose second components converge weakly, to an element of `G`. -/
def GraphConverges (Gn : ℕ → Submodule ℝ (E × F)) (G : Submodule ℝ (E × F)) : Prop :=
  (∃ D : Set (E × F), D ⊆ G ∧ (G : Set (E × F)) ⊆ closure (Submodule.span ℝ D : Set (E × F)) ∧
      ∀ p ∈ D, ∃ q : ℕ → E × F, (∀ n, q n ∈ Gn n) ∧ Tendsto q atTop (𝓝 p)) ∧
    ∀ (φ : ℕ → ℕ) (q : ℕ → E × F), StrictMono φ → (∀ n, q n ∈ Gn (φ n)) → (∃ C, ∀ n, ‖q n‖ ≤ C) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ p ∈ G, Tendsto (fun n => (q (ψ n)).1) atTop (𝓝 p.1) ∧
        ∀ y, Tendsto (fun n => inner ℝ (q (ψ n)).2 y) atTop (𝓝 (inner ℝ p.2 y))

/-! ### Lemmas on graph limits -/

/-- Each element of the limit graph is approximated by elements of the graphs `Gn`. -/
theorem GraphConverges.approx {Gn : ℕ → Submodule ℝ (E × F)} {G : Submodule ℝ (E × F)} (h : GraphConverges Gn G) {p : E × F}
    (hp : p ∈ G) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∃ q ∈ Gn n, ‖q - p‖ ≤ δ := by
  obtain ⟨⟨D, -, hD, hlim⟩, -⟩ := h
  obtain ⟨s, hs, hsp⟩ := Metric.mem_closure_iff.1 (hD hp) (δ / 2) (half_pos hδ)
  have h1 : ∃ q : ℕ → E × F, (∀ n, q n ∈ Gn n) ∧ Tendsto q atTop (𝓝 s) := by
    clear hsp
    induction hs using Submodule.span_induction with
    | mem x hx => exact hlim x hx
    | zero => exact ⟨fun _ => 0, fun n => (Gn n).zero_mem, tendsto_const_nhds⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      exact ⟨fun n => a n + b n, fun n => (Gn n).add_mem (ha n) (hb n), ha'.add hb'⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, ha'⟩ := hx
      exact ⟨fun n => c • a n, fun n => (Gn n).smul_mem c (ha n), ha'.const_smul c⟩
  obtain ⟨q, hq, hqs⟩ := h1
  filter_upwards [Metric.tendsto_nhds.1 hqs (δ / 2) (half_pos hδ)] with n hn
  refine ⟨q n, hq n, ?_⟩
  rw [← dist_eq_norm]
  have := dist_triangle (q n) s p
  rw [dist_comm s p] at this
  linarith

/-- Bounded sequences in the limit graph have the compactness of the definition too. -/
theorem GraphConverges.limit_subseq {Gn : ℕ → Submodule ℝ (E × F)} {G : Submodule ℝ (E × F)} (h : GraphConverges Gn G)
    {v : ℕ → E × F} (hv : ∀ n, v n ∈ G) {C : ℝ} (hC : ∀ n, ‖v n‖ ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ p ∈ G, Tendsto (fun n => (v (ψ n)).1) atTop (𝓝 p.1) ∧
      ∀ y, Tendsto (fun n => inner ℝ (v (ψ n)).2 y) atTop (𝓝 (inner ℝ p.2 y)) := by
  obtain ⟨φ, hφ, hq⟩ := extraction_forall_of_eventually fun n : ℕ => h.approx (hv n) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose q hqG hqv using hq
  have hb : ∀ n, ‖q n‖ ≤ C + 1 := fun n => by
    have h1 := norm_le_norm_add_norm_sub' (q n) (v n)
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith [hC n, hqv n]
  obtain ⟨ψ, hψ, p, hp, h1, h2⟩ := h.2 φ q hφ hqG ⟨_, hb⟩
  have h3 : Tendsto (fun n => q (ψ n) - v (ψ n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hqv (ψ n)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
  refine ⟨ψ, hψ, p, hp, ?_, fun y => ?_⟩
  · have h4 := h1.sub ((continuous_fst.tendsto (0 : E × F)).comp h3)
    rw [Prod.fst_zero, sub_zero] at h4
    exact h4.congr fun n => by simp
  · have h4 := (h2 y).sub (((continuous_snd.tendsto (0 : E × F)).comp h3).inner (tendsto_const_nhds (x := y)))
    rw [Prod.snd_zero, inner_zero_left, sub_zero] at h4
    exact h4.congr fun n => by simp [inner_sub_left]

/-- The common argument for the two resolvents: `t = 1` for `(1 + L* L)⁻¹` and `t = 0` for `(L* L)⁻¹`. -/
theorem GraphConverges.tendsto_aux {Gn : ℕ → Submodule ℝ (E × F)} {G : Submodule ℝ (E × F)} (h : GraphConverges Gn G) {t M : ℝ}
    {Rn : ℕ → E →L[ℝ] E} {R : E →L[ℝ] E}
    (hRn : ∀ n x, ∃ g, (Rn n x, g) ∈ Gn n ∧ (∀ p ∈ Gn n, inner ℝ p.2 g + t * inner ℝ p.1 (Rn n x) = inner ℝ p.1 x) ∧
      ‖Rn n x‖ ≤ M * ‖x‖ ∧ ‖g‖ ≤ M * ‖x‖)
    (hR : ∀ x, ∃ g, (R x, g) ∈ G ∧ (∀ p ∈ G, inner ℝ p.2 g + t * inner ℝ p.1 (R x) = inner ℝ p.1 x) ∧
      ‖R x‖ ≤ M * ‖x‖ ∧ ‖g‖ ≤ M * ‖x‖)
    (hnd : ∀ p ∈ G, inner ℝ p.2 p.2 + t * inner ℝ p.1 p.1 = 0 → p.1 = 0) : Tendsto Rn atTop (𝓝 R) := by
  by_contra hcon
  obtain ⟨ε, hε, hfr⟩ : ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ ‖Rn n - R‖ := by
    rw [Metric.tendsto_nhds] at hcon
    push Not at hcon
    obtain ⟨ε, hε, h1⟩ := hcon
    exact ⟨ε, hε, h1.mono fun n hn => by simpa [dist_eq_norm] using hn⟩
  obtain ⟨φ, hφ, hφε⟩ := extraction_of_frequently_atTop hfr
  have h1 : ∀ n, ∃ x : E, ‖x‖ < 1 ∧ ε / 2 < ‖(Rn (φ n) - R) x‖ := fun n =>
    (Rn (φ n) - R).exists_lt_apply_of_lt_opNorm ((half_lt_self hε).trans_le (hφε n))
  choose x hx1 hxε using h1
  choose g hg hgp hg1 hg2 using fun n => hRn (φ n) (x n)
  choose g' hg' hgp' hg1' hg2' using fun n => hR (x n)
  have hM : ∀ n, M * ‖x n‖ ≤ |M| := fun n => by
    have := mul_le_mul (le_abs_self M) (hx1 n).le (norm_nonneg _) (abs_nonneg M)
    rwa [mul_one] at this
  obtain ⟨ψ, hψ, p, hp, hp1, hp2⟩ := h.2 φ (fun n => (Rn (φ n) (x n), g n)) hφ hg
    ⟨|M|, fun n => max_le ((hg1 n).trans (hM n)) ((hg2 n).trans (hM n))⟩
  obtain ⟨ω, hω, p', hp', hp1', hp2'⟩ := h.limit_subseq (v := fun n => (R (x (ψ n)), g' (ψ n))) (fun n => hg' _) (C := |M|)
    fun n => max_le ((hg1' _).trans (hM _)) ((hg2' _).trans (hM _))
  replace hp1 := hp1.comp hω.tendsto_atTop
  replace hp2 := fun y => (hp2 y).comp hω.tendsto_atTop
  let χ := ψ ∘ ω
  have hχ : StrictMono χ := hψ.comp hω
  let l : E × F →L[ℝ] ℝ := (innerSL ℝ (p.2 - p'.2)) ∘L (ContinuousLinearMap.snd ℝ E F) +
    t • ((innerSL ℝ (p.1 - p'.1)) ∘L (ContinuousLinearMap.fst ℝ E F))
  have hl : ∀ d : E × F, l d = inner ℝ (p.2 - p'.2) d.2 + t * inner ℝ (p.1 - p'.1) d.1 := fun d => rfl
  obtain ⟨⟨D, hDG, hD, hlim⟩, -⟩ := h
  have hlD : ∀ d ∈ D, l d = 0 := fun d hd => by
    obtain ⟨q, hq, hqd⟩ := hlim d hd
    have hqd' := hqd.comp (hφ.comp hχ).tendsto_atTop
    have hz1 : Tendsto (fun n => q (φ (χ n)) - d) atTop (𝓝 0) := by
      have := hqd'.sub_const d
      rwa [sub_self] at this
    have hz : Tendsto (fun n => inner ℝ (q (φ (χ n)) - d).2 (g (χ n)) + t * inner ℝ (q (φ (χ n)) - d).1 (Rn (φ (χ n)) (x (χ n))) -
        inner ℝ (q (φ (χ n)) - d).1 (x (χ n))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ‖q (φ (χ n)) - d‖ * (|M| + |t| * |M| + 1)) atTop (𝓝 0) := by
        have := hz1.norm.mul_const (|M| + |t| * |M| + 1)
        rwa [norm_zero, zero_mul] at this
      refine squeeze_zero_norm (fun n => ?_) h2
      set e := q (φ (χ n)) - d
      have e1 : |inner ℝ e.2 (g (χ n))| ≤ ‖e‖ * |M| :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le e) ((hg2 _).trans (hM _)) (norm_nonneg _) (norm_nonneg _))
      have e2 : |inner ℝ e.1 (Rn (φ (χ n)) (x (χ n)))| ≤ ‖e‖ * |M| :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_fst_le e) ((hg1 _).trans (hM _)) (norm_nonneg _) (norm_nonneg _))
      have e3 : |inner ℝ e.1 (x (χ n))| ≤ ‖e‖ * 1 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_fst_le e) (hx1 _).le (norm_nonneg _) (norm_nonneg _))
      rw [Real.norm_eq_abs]
      calc _ ≤ |inner ℝ e.2 (g (χ n))| + |t * inner ℝ e.1 (Rn (φ (χ n)) (x (χ n)))| + |inner ℝ e.1 (x (χ n))| :=
            (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ ‖e‖ * |M| + |t| * (‖e‖ * |M|) + ‖e‖ * 1 := by
            rw [abs_mul]
            exact add_le_add (add_le_add e1 (mul_le_mul_of_nonneg_left e2 (abs_nonneg t))) e3
        _ = ‖e‖ * (|M| + |t| * |M| + 1) := by ring
    have hA := ((hp2 d.2).sub (hp2' d.2)).add (((hp1.sub hp1').inner (tendsto_const_nhds (x := d.1))).const_mul t)
    have hB := tendsto_nhds_unique (hA.add hz) (tendsto_const_nhds (x := (0 : ℝ)) |>.congr fun n => ?_)
    · rw [hl, inner_sub_left p.2]
      linarith
    · have k1 := hgp (χ n) _ (hq (φ (χ n)))
      have k2 := hgp' (χ n) d (hDG hd)
      simp only [Function.comp_apply, χ] at k1 k2 ⊢
      simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left]
      rw [real_inner_comm d.2, real_inner_comm d.2, real_inner_comm d.1, real_inner_comm d.1]
      linear_combination k2 - k1
  have hlG : ∀ d ∈ G, l d = 0 := fun d hd => by
    have h2 : (Submodule.span ℝ D : Set (E × F)) ⊆ {d | l d = 0} := by
      have h3 : Submodule.span ℝ D ≤ LinearMap.ker (l : E × F →ₗ[ℝ] ℝ) := Submodule.span_le.2 hlD
      exact h3
    exact closure_minimal h2 (isClosed_eq l.continuous continuous_const) (hD hd)
  have h2 := hlG _ (G.sub_mem hp hp')
  rw [hl] at h2
  have h3 : p.1 - p'.1 = 0 := hnd _ (G.sub_mem hp hp') h2
  have h4 := (hp1.sub hp1').norm
  rw [h3, norm_zero] at h4
  have h5 := ge_of_tendsto' h4 fun n => (hxε (χ n)).le
  linarith

/-- The dimension of the domain is lower semicontinuous. -/
theorem GraphConverges.eventually_finrank {Gn : ℕ → Submodule ℝ (E × F)} {G : Submodule ℝ (E × F)} (h : GraphConverges Gn G)
    (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) {j : ℕ} (hj : ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = j + 1) :
    ∀ᶠ n in atTop, ∃ W : Submodule ℝ (E × F), W ≤ Gn n ∧ Module.finrank ℝ W = j + 1 := by
  obtain ⟨W, hW, hd⟩ := hj
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨δ, hδ, hp⟩ := exists_perturbation (W := W) (fun g hg => h0 g (hW hg)) (η := 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [eventually_all.2 fun i => h.approx (hW (Module.finBasis ℝ W i).2) hδ] with n hn
  obtain ⟨W', hW', hd', -⟩ := hp (Gn n) hn
  exact ⟨W', hW', hd'.trans hd⟩

/-- A finite-dimensional graph domain is compact. -/
theorem compactDomain_of_finiteDimensional (G : Submodule ℝ (E × F)) [FiniteDimensional ℝ G] : CompactDomain G := by
  refine CompactDomain.of_subseq fun q hq hq1 => ?_
  have : ProperSpace G := FiniteDimensional.proper ℝ G
  obtain ⟨p, -, ψ, hψ, hp⟩ := (isCompact_closedBall (0 : G) 1).tendsto_subseq (x := fun n => ⟨q n, hq n⟩)
    fun n => mem_closedBall_zero_iff.2 (hq1 n)
  exact ⟨(p : E × F).1, ψ, hψ, ((continuous_fst.comp continuous_subtype_val).tendsto p).comp hp⟩

/-- A subspace of infinite dimension has subspaces of all finite dimensions. -/
theorem exists_finrank_eq_of_not_finite {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Submodule ℝ V} (hG : ¬ FiniteDimensional ℝ G)
    (n : ℕ) : ∃ W ≤ G, Module.finrank ℝ W = n := by
  let b := Module.Basis.ofVectorSpace ℝ G
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex ℝ G) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hG (Module.Finite.of_basis b)
  let e := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℝ G)
  have hv : LinearIndependent ℝ fun i : Fin n => b (e i) := b.linearIndependent.comp (fun i : Fin n => e i) fun i k hik =>
    Fin.val_injective (e.injective hik)
  refine ⟨(Submodule.span ℝ (Set.range fun i : Fin n => b (e i))).map G.subtype, Submodule.map_subtype_le _ _, ?_⟩
  rw [← (Submodule.equivMapOfInjective _ G.subtype_injective _).finrank_eq, finrank_span_eq_card hv, Fintype.card_fin]

/-! ### FROZEN statements -/

/-- The graph domain of the limit embeds compactly. -/
theorem GraphConverges.compactDomain [CompleteSpace E] [CompleteSpace F] {Gn : ℕ → Submodule ℝ (E × F)} {G : Submodule ℝ (E × F)}
    (h : GraphConverges Gn G) : CompactDomain G := by
  refine CompactDomain.of_subseq fun q hq hq1 => ?_
  obtain ⟨ψ, hψ, p, -, hp, -⟩ := h.limit_subseq hq hq1
  exact ⟨p.1, ψ, hψ, hp⟩

/-- The resolvents `(1 + L* L)⁻¹` converge in operator norm. -/
theorem GraphConverges.tendsto_resolvent [CompleteSpace E] [CompleteSpace F] {Gn : ℕ → Submodule ℝ (E × F)} {G : Submodule ℝ (E × F)}
    (h : GraphConverges Gn G) {Rn : ℕ → E →L[ℝ] E} {R : E →L[ℝ] E} (hRn : ∀ n, IsResolvent (Gn n) (Rn n)) (hR : IsResolvent G R) :
    Tendsto Rn atTop (𝓝 R) := by
  refine h.tendsto_aux (t := 1) (M := 1) (fun n x => ?_) (fun x => ?_) fun p _ hp => ?_
  · simpa only [one_mul] using (hRn n).bound x
  · simpa only [one_mul] using hR.bound x
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, one_mul] at hp
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]))

/-- With a common lower bound on the graphs, `(L* L)⁻¹` converges in operator norm, and the limit has the same lower bound. -/
theorem GraphConverges.tendsto_gramInverse [CompleteSpace E] [CompleteSpace F] {Gn : ℕ → Submodule ℝ (E × F)} {G : Submodule ℝ (E × F)}
    (h : GraphConverges Gn G) {C : ℝ} (hb : ∀ n, ∀ p ∈ Gn n, ‖p.1‖ ≤ C * ‖p.2‖) {Rn : ℕ → E →L[ℝ] E} {R : E →L[ℝ] E}
    (hRn : ∀ n, IsGramInverse (Gn n) (Rn n)) (hR : IsGramInverse G R) :
    (∀ p ∈ G, ‖p.1‖ ≤ C * ‖p.2‖) ∧ Tendsto Rn atTop (𝓝 R) := by
  have hbG : ∀ p ∈ G, ‖p.1‖ ≤ C * ‖p.2‖ := fun p hp => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hS : 0 < 1 + |C| := by positivity
    obtain ⟨n, q, hq, hqp⟩ := (h.approx hp (div_pos hε hS)).exists
    have h1 := (norm_fst_le _).trans hqp
    have h2 := (norm_snd_le _).trans hqp
    rw [Prod.fst_sub] at h1
    rw [Prod.snd_sub] at h2
    have h3 := norm_sub_norm_le p.1 q.1
    rw [norm_sub_rev] at h3
    have h4 := abs_norm_sub_norm_le q.2 p.2
    have h5 : C * (‖q.2‖ - ‖p.2‖) ≤ |C| * (ε / (1 + |C|)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h4.trans h2) (abs_nonneg C)
    have h6 : ε / (1 + |C|) + |C| * (ε / (1 + |C|)) = ε := by field_simp
    nlinarith [hb n q hq]
  have hbd : ∀ {G' : Submodule ℝ (E × F)} {R' : E →L[ℝ] E}, (∀ p ∈ G', ‖p.1‖ ≤ C * ‖p.2‖) → IsGramInverse G' R' → ∀ x,
      ∃ g, (R' x, g) ∈ G' ∧ (∀ p ∈ G', inner ℝ p.2 g + 0 * inner ℝ p.1 (R' x) = inner ℝ p.1 x) ∧
        ‖R' x‖ ≤ max (C ^ 2) |C| * ‖x‖ ∧ ‖g‖ ≤ max (C ^ 2) |C| * ‖x‖ := fun hb' hR' x => by
    obtain ⟨g, hg, hp, h1, h2⟩ := hR'.bound hb' x
    exact ⟨g, hg, fun p hpG => by rw [zero_mul, add_zero]; exact hp p hpG,
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))⟩
  refine ⟨hbG, h.tendsto_aux (fun n => hbd (hb n) (hRn n)) (hbd hbG hR) fun p hp hp0 => ?_⟩
  rw [zero_mul, add_zero] at hp0
  have h1 := hbG p hp
  rw [inner_self_eq_zero.1 hp0, norm_zero, mul_zero] at h1
  exact norm_le_zero_iff.1 h1

/-- The min-max values converge, for each index below the dimension of the limit domain. -/
theorem GraphConverges.tendsto_minMaxValue [CompleteSpace E] [CompleteSpace F] {Gn : ℕ → Submodule ℝ (E × F)} {G : Submodule ℝ (E × F)}
    (h : GraphConverges Gn G) (hn : ∀ n, IsClosed (Gn n : Set (E × F))) (hG : IsClosed (G : Set (E × F)))
    (h0n : ∀ n g, ((0 : E), g) ∈ Gn n → g = 0) (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) {j : ℕ}
    (hj : ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = j + 1) :
    Tendsto (fun n => minMaxValue (Gn n) j) atTop (𝓝 (minMaxValue G j)) := by
  choose Rn hRn using fun n => exists_resolvent_aux (hn n)
  obtain ⟨R, hR⟩ := exists_resolvent_aux hG
  have h1 : Tendsto (fun n => ‖Rn n - R‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto_resolvent hRn hR)
  have h2 : Tendsto (fun n => (1 + minMaxValue (Gn n) j ^ 2)⁻¹) atTop (𝓝 (1 + minMaxValue G j ^ 2)⁻¹) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [h.eventually_finrank h0 hj] with n hjn
    exact minMaxValue_close (h0n n) h0 (hRn n) hR hjn hj
  have h3 : ∀ x : ℝ, 0 ≤ x → √(((1 + x ^ 2)⁻¹)⁻¹ - 1) = x := fun x hx => by
    rw [inv_inv, add_sub_cancel_left, Real.sqrt_sq hx]
  have h4 := ((h2.inv₀ (by positivity)).sub_const 1).sqrt
  rw [h3 _ (minMaxValue_nonneg G j)] at h4
  exact h4.congr fun n => h3 _ (minMaxValue_nonneg _ j)

/-- If the positive min-max values of the graphs `Gn` have a common positive lower bound, the dimension of the kernel is eventually that of the
limit. -/
theorem GraphConverges.finrank_ker [CompleteSpace E] [CompleteSpace F] {Gn : ℕ → Submodule ℝ (E × F)} {G : Submodule ℝ (E × F)}
    (h : GraphConverges Gn G) (hn : ∀ n, FiniteDimensional ℝ (Gn n)) (hG : IsClosed (G : Set (E × F)))
    (h0n : ∀ n g, ((0 : E), g) ∈ Gn n → g = 0) (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0)
    (hinf : ¬ FiniteDimensional ℝ (G.map (LinearMap.snd ℝ E F))) {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ n j, minMaxValue (Gn n) j = 0 ∨ κ ≤ minMaxValue (Gn n) j) :
    ∀ᶠ n in atTop, Module.finrank ℝ (graphKer (Gn n)) = Module.finrank ℝ (graphKer G) := by
  have hGinf : ¬ FiniteDimensional ℝ G := fun _ => hinf inferInstance
  have hj : ∀ j, ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = j + 1 := fun j => exists_finrank_eq_of_not_finite hGinf (j + 1)
  have hcl : ∀ n, IsClosed (Gn n : Set (E × F)) := fun n => (Gn n).closed_of_finiteDimensional
  have hlim := fun j => h.tendsto_minMaxValue hcl hG h0n h0 (hj j)
  set d := Module.finrank ℝ (graphKer G) with hd
  have hle : ∀ᶠ n in atTop, Module.finrank ℝ (graphKer (Gn n)) ≤ d := by
    filter_upwards [(hlim d).eventually_const_lt (minMaxValue_pos hG h0 h.compactDomain (hj d) le_rfl)] with n hpos
    by_contra! hlt
    exact hpos.ne' (minMaxValue_eq_zero (h0n n) hlt)
  have hge : ∀ᶠ n in atTop, d ≤ Module.finrank ℝ (graphKer (Gn n)) := by
    rcases Nat.eq_zero_or_pos d with h1 | h1
    · exact Eventually.of_forall fun n => h1 ▸ Nat.zero_le _
    · have h2 := hlim (d - 1)
      rw [minMaxValue_eq_zero h0 (by omega)] at h2
      filter_upwards [h2.eventually_lt_const hκ, h.eventually_finrank h0 (hj (d - 1))] with n hlt hjn
      by_contra! hker
      have h3 := minMaxValue_pos (hcl n) (h0n n) (compactDomain_of_finiteDimensional (Gn n)) hjn (by omega)
      rcases hgap n (d - 1) with h4 | h4
      · exact h3.ne' h4
      · exact absurd hlt (not_lt.2 h4)
  filter_upwards [hle, hge] with n h1 h2 using le_antisymm h1 h2

end HalfStrip
