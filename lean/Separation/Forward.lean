/-
The forward half of "Completeness of Separation": the joint limit is a pair of a matrix that satisfies the test, and the singular space is spanned by such pairs.
-/
import Separation.NullCols
import Separation.FreeEndWall
import Separation.Converse
import HalfStrip.Levels

namespace Separation.Forward

open MeasureTheory Set Filter Topology HalfStrip Separation.Tst Separation.JointLim Separation.WeakEq Separation.Walls PhaseRule PhaseRule.LinearTest Separation.Rep Separation.Cauchy Separation.Ext Matrix Complex Separation.Copy

variable {m dn : ℕ} {lam : ℤ} {c σ : ℝ}

/-- **The joint limit separates.** -/
theorem pair_of_joint (hc : 0 < c) (hσ : 0 < σ) {x y : H} {μ : ℝ} (hD : InDomain m (dn / 2) lam c (Even dn) (x, y))
    (ha : ∀ p ∈ stripGraph m (dn / 2) lam c (Even dn), inner ℝ p.2 y = σ ^ 2 * inner ℝ p.1 x)
    (h : ∀ φ, IsTst φ → (∫ p in strip, x p * aOp m (dn / 2) lam c φ p = μ * ∫ p in strip, x p * φ p) ∧ ∫ p in strip, y p * aOp m (dn / 2) lam c φ p = μ * ∫ p in strip, y p * φ p) :
    ∃ E : ℂ, 4 * E.im = σ ∧ IsProductPair m dn lam (c ^ 2) E (x, σ⁻¹ • y) := by
  set E : ℂ := (((μ - c0 m (dn / 2) lam c : ℝ) : ℂ) + I * σ) / 4 with hEd
  have hE : 4 * E = ((μ - c0 m (dn / 2) lam c : ℝ) : ℂ) + I * σ := by rw [hEd]; ring
  have hEi : 4 * E.im = σ := by
    have := congrArg Complex.im hE
    simpa using this
  have hE0 : E.im ≠ 0 := fun h => by rw [h, mul_zero] at hEi; exact hσ.ne hEi
  obtain ⟨F, hF⟩ := CornerZ.exists_bas m (dn / 2) lam (c ^ 2) E
  obtain ⟨R, hR⟩ := TestLine.exists_turn hF
  obtain ⟨M, hM⟩ := TestLine.exists_trans hF
  obtain ⟨C, C', hC, hC', h1, h2⟩ := exists_pair hσ hF hE (hD.mem_stripGraph hc) ha h
  obtain ⟨hx, hy, hRC, hcl⟩ := exists_one hc hE0 hF hC hC' h1 h2 hD hR hM
  have hMC : M.conjTranspose * C * M = (-1 : ℂ) ^ dn • C := by
    rcases Nat.even_or_odd dn with he | ho
    · rw [he.neg_one_pow, one_smul]; exact hcl he
    · rw [ho.neg_one_pow]
      have hn : (Even dn) = False := eq_false (Nat.not_even_iff_odd.2 ho)
      rw [hn] at ha
      exact Free.turn_free hc hE0 hC hσ hF hx hy ha hM
  have sm := Tst.isOpen_strip.measurableSet
  -- the form is square integrable
  have hSq : NullCols.Sq C F := by
    have k := (Lp.memLp (σ⁻¹ • y - x : H)).integrable_norm_pow (by norm_num)
    refine k.congr ?_
    filter_upwards [(ae_restrict_iff' sm).2 h1, Lp.coeFn_sub (σ⁻¹ • y) x, Lp.coeFn_smul σ⁻¹ y] with p e1 e2 e3
    rw [e2, Pi.sub_apply, e3, Pi.smul_apply, smul_eq_mul, e1]
    have e4 : fm C F (wc p) = (((fm C F (wc p)).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [fm_im hC, ofReal_im])
    show _ = ‖fm C F (wc p)‖ ^ _
    conv_rhs => rw [e4, norm_real]
  obtain ⟨hG, hU⟩ := NullCols.inf_cols (by positivity) hF hSq
  have pr : ∀ s t : ℝ, product F C s t = (fm C F (wc (s, t))).re := fun s t => rfl
  have test : IsTest m dn lam (c ^ 2) E F C := by
    refine ⟨fun a => (hF.sol a).mono Rp_sub, fun u hu => ?_, hC, ⟨R, hRC, fun t ht => ⟨fun a => F a (-(t * I)), fun a => ?_⟩⟩, ⟨M, hMC, fun w hw a => hM w hw a⟩, NullCols.zero_col hF hR hRC hSq,
      NullCols.pi_col hF hR hRC hM hMC hSq, hG, hU⟩
    · obtain ⟨a, b⟩ := comb_zero hF isOpen_Rp Rp_sub (w₀ := 1) (by simp [Rp]) (x := u 0) (y := u 1) fun w hw => by rw [← hu w hw, Fin.sum_univ_two]
      funext i; fin_cases i
      exacts [a, b]
    · have hl : (-(t * I) : ℂ) ∈ Lo := by simp only [Lo, mem_ofPred_eq]; simp; exact ⟨ht.2, ht.1⟩
      have hu : (t * I : ℂ) ∈ Up := by simpa [Up] using ht
      have lim : ∀ z ∈ Om, Tendsto (fun s : ℝ => F a (s + z)) (𝓝[>] 0) (𝓝 (F a z)) := fun z hz => by
        have h1 : ContinuousAt (F a) z := (hF.sol a).1.continuousOn.continuousAt (isOpen_Om.mem_nhds hz)
        have h2 : Tendsto (fun s : ℝ => (s + z : ℂ)) (𝓝[>] 0) (𝓝 z) := by
          have : Continuous fun s : ℝ => (s + z : ℂ) := by fun_prop
          have := this.tendsto 0
          rw [ofReal_zero, zero_add] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact h1.tendsto.comp h2
      refine ⟨lim _ (Lo_sub hl), ?_⟩
      rw [← hR _ hl a, neg_neg]
      exact lim _ (Up_sub hu)
  refine ⟨E, hEi, F, C, test, ?_, ?_⟩
  · filter_upwards [(ae_restrict_iff' sm).2 hx] with p e
    rw [pr, pr]; exact e
  · filter_upwards [(ae_restrict_iff' sm).2 hy, Lp.coeFn_smul σ⁻¹ y] with p e e2
    rw [pr, pr]
    show (σ⁻¹ • y : H) p = _
    rw [e2]; exact e

/-- The first components of a singular space, as a kernel. -/
lemma finite_dim (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) (hσ : 0 < σ) : FiniteDimensional ℝ (singularSpace (stripGraph m (dn / 2) lam c (Even dn)) σ) := by
  set G := stripGraph m (dn / 2) lam c (Even dn) with hG
  set S := singularSpace G σ with hS
  -- the norms of the two parts agree
  have hn : ∀ q ∈ S, ‖q.2‖ = ‖q.1‖ := fun q hq => by
    obtain ⟨h1, h2⟩ := Converse.mem_singularSpace.1 hq
    have := h2 _ h1
    dsimp only at this
    rw [inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    have h3 := mul_left_cancel₀ hσ.ne' (by simpa using this : σ * ‖q.2‖ ^ 2 = σ * ‖q.1‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  let T : Submodule ℝ (H × H) := S.map ((LinearMap.inl ℝ H H).comp (LinearMap.fst ℝ H H))
  have hT : CompactDomain T := by
    have k := stripGraph_compactDomain (m := m) hpar hc
    -- scale into the unit ball of the graph
    set r := max 1 σ with hr
    have hr0 : 0 < r := lt_max_of_lt_left one_pos
    refine (k.image (continuous_const_smul r)).of_isClosed_subset isClosed_closure (closure_minimal ?_ (k.image (continuous_const_smul r)).isClosed)
    rintro u ⟨v, hv, h1, -⟩
    obtain ⟨q, hq, e⟩ := hv
    have e1 : q.1 = u := congrArg Prod.fst e
    refine ⟨r⁻¹ • u, subset_closure ⟨r⁻¹ • σ • q.2, ?_, ?_, ?_⟩, by simp only [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]⟩
    · rw [← e1]; exact G.smul_mem r⁻¹ (Converse.mem_singularSpace.1 hq).1
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr0, mul_one]; exact h1.trans (le_max_left _ _)
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hσ.le, inv_mul_le_iff₀ hr0, mul_one, hn q hq, e1]
      exact (mul_le_of_le_one_right hσ.le h1).trans (le_max_right _ _)
  have := hT.finiteDimensional_ker
  let f : S →ₗ[ℝ] graphKer T := LinearMap.codRestrict _ ((LinearMap.fst ℝ H H).comp S.subtype) fun q => ⟨q, q.2, rfl⟩
  refine FiniteDimensional.of_injective f ((injective_iff_map_eq_zero f).2 fun q hq => ?_)
  have h1 : (q : H × H).1 = 0 := congrArg Subtype.val hq
  have h2 := hn q q.2
  rw [h1, norm_zero, norm_eq_zero] at h2
  exact Subtype.ext (Prod.ext h1 h2)

/-- **Every wave separates.** -/
theorem singularSpace_eq (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) (hσ : 0 < σ) :
    singularSpace (stripGraph m (dn / 2) lam c (Even dn)) σ = Submodule.span ℝ {q | ∃ E : ℂ, 4 * E.im = σ ∧ IsProductPair m dn lam (c ^ 2) E q} := by
  set W := Submodule.span ℝ {q | ∃ E : ℂ, 4 * E.im = σ ∧ IsProductPair m dn lam (c ^ 2) E q} with hW
  have hle : W ≤ singularSpace (stripGraph m (dn / 2) lam c (Even dn)) σ := by
    refine Submodule.span_le.2 ?_
    rintro q ⟨E, rfl, hq⟩
    exact Converse.mem_of_test hc hq
  refine le_antisymm (fun q hq => ?_) hle
  have := finite_dim (m := m) (dn := dn) hpar hc hσ
  have hfW : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le hle
  let P : Submodule ℝ H := W.map (LinearMap.fst ℝ H H)
  obtain ⟨w, hw, hwe⟩ : P.starProjection q.1 ∈ P := P.starProjection_apply_mem q.1
  have hwe : w.1 = P.starProjection q.1 := hwe
  have hd := Submodule.sub_mem _ hq (hle hw)
  have horth : ∀ p ∈ P, inner ℝ p (q - w).1 = 0 := fun p hp => by
    have := P.sub_starProjection_mem_orthogonal q.1
    rw [Prod.fst_sub, hwe]; exact this p hp
  by_cases h0 : (q - w).1 = 0
  · obtain ⟨h1, -⟩ := Converse.mem_singularSpace.1 hd
    rw [h0] at h1
    have h2 := stripGraph_closable _ _ _ _ _ h1
    have h3 : q - w = 0 := Prod.ext h0 ((smul_eq_zero.1 h2).resolve_left hσ.ne')
    rw [sub_eq_zero.1 h3]; exact hw
  · exfalso
    obtain ⟨x, y, μ, a1, a2, -, a4, a5⟩ := exists_joint hpar hc h0 hd
    obtain ⟨E, e1, e2⟩ := pair_of_joint hc hσ a1 a2 a5
    exact a4 (horth x ⟨_, Submodule.subset_span ⟨E, e1, e2⟩, rfl⟩)

end Separation.Forward
