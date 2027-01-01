/-
The finite operators of a pattern with `m = 0` are injective ("The Spectrum on the Half-Strip", `strip.tex`, Section 2: the triangular minor),
so the strip operator is injective and bounded below.
-/
import HalfStrip.Uniform

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology Matrix

variable {dn : ℕ} {lam : ℤ} {c : ℝ}

/-- For `m = 0` each source `(ℓ, k)` has the output `(ℓ - 1, k)`, and the other three sources at this output have a smaller `ℓ`. -/
theorem srcKer_eq_bot {S o₂ o₃ o₄ o₅ : ℕ} (h : IsFamily 0 dn lam S o₂ o₃ o₄ o₅) :
    SquareRootGrowth.Diam.srcKer (gridMatrix 2 2 S o₂ o₃ o₄ o₅) (Op.siteCol S o₂ o₃ o₄ o₅) = ⊥ := by
  have ho : (o₂ : ℤ) - o₃ = 0 := by simpa using h.2.2.1
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hx1, hx2⟩ := Op.mem_srcKer.1 hx
  have key : ∀ N : ℕ, ∀ q : gridSite S o₂ o₃ o₄ o₅, q.1.1 < N → x q = 0 := by
    intro N
    induction N with
    | zero => intro q hq; have := mem_gridSite.1 q.2; omega
    | succ N ih =>
      intro q hq
      by_cases hs : Op.siteCol S o₂ o₃ o₄ o₅ q = true
      · exact Op.mem_srcVec.1 hx1 q hs
      have hq' := mem_gridSite.1 q.2
      have hsrc : (q.1.1 + q.1.2 - S) / 2 % 2 = 1 := by simpa [Op.siteCol, isSource] using hs
      have hp : (q.1.1 - 2, q.1.2) ∈ gridSite S o₂ o₃ o₄ o₅ := by rw [mem_gridSite]; dsimp only; omega
      have h1 : (gridMatrix 2 2 S o₂ o₃ o₄ o₅ *ᵥ x) ⟨_, hp⟩ = 0 := congrFun hx2 _
      rw [mulVec, dotProduct, Finset.sum_eq_single q (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ q) h)] at h1
      · refine (mul_eq_zero.1 h1).resolve_left (ne_of_gt ?_)
        have h2 : gridMatrix 2 2 S o₂ o₃ o₄ o₅ ⟨_, hp⟩ q = |(2 : ℝ)| * gridX S o₂ o₃ q.1 := by
          unfold gridMatrix gridEntry linkKernel
          rw [ite_eq_left ⟨by dsimp only; ring, rfl⟩]
        rw [h2]
        exact mul_pos (by norm_num) (gridX_pos_of_mem q.2 hp)
      · by_cases hr1 : r.1.1 < N
        · rw [ih r hr1, mul_zero]
        · refine mul_eq_zero_of_left ?_ _
          have hne : ¬(r.1.1 = q.1.1 ∧ r.1.2 = q.1.2) := fun h => hr (Subtype.ext (Prod.ext h.1 h.2))
          unfold gridMatrix gridEntry linkKernel
          dsimp only
          split_ifs <;> first | rfl | omega
  funext q
  exact key (q.1.1.toNat + 1) q (by have := mem_gridSite.1 q.2; omega)

theorem finiteSub_ker {S : ℕ} {o : Fin 4 → ℕ} (h : IsFamily 0 dn lam S (o 0) (o 1) (o 2) (o 3)) :
    Module.finrank ℝ (graphKer (finiteSub S o)) = 0 := by
  rw [(Op.finite_isImage S (o 0) (o 1) (o 2) (o 3)).finrank_ker (mul_pos two_pos (Op.pairSum_pos _ _)), srcKer_eq_bot h, finrank_bot]

/-- The strip operator of a pattern with `m = 0` is injective. -/
theorem stripGraph_ker (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) : Module.finrank ℝ (graphKer (stripGraph (0 : ℕ) (dn / 2) lam c (Even dn))) = 0 := by
  obtain ⟨S, o, h⟩ := exists_grids 0 dn lam hpar hc
  obtain ⟨k, hk⟩ := (h.limits hpar hc).1.exists
  rw [← hk, finiteSub_ker (h.family k)]

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The lowest min-max value is a lower bound of the operator. -/
theorem minMaxValue_zero_le {G : Submodule ℝ (E × F)} {p : E × F} (hp : p ∈ G) : minMaxValue G 0 * ‖p.1‖ ≤ ‖p.2‖ := by
  rcases eq_or_ne p.1 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero]; exact norm_nonneg _
  have h1 : 0 < ‖p.1‖ := norm_pos_iff.2 h0
  have h2 : p ≠ 0 := fun h => h0 (by rw [h]; rfl)
  rw [← le_div_iff₀ h1]
  refine minMaxValue_le (div_nonneg (norm_nonneg _) h1.le) ((Submodule.span_singleton_le_iff_mem p G).2 hp) ?_ fun q hq => ?_
  · rw [zero_add]; exact finrank_span_singleton h2
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hq
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, mul_left_comm, div_mul_cancel₀ _ h1.ne']

theorem graphKer_eq_bot [CompleteSpace E] [CompleteSpace F] {G : Submodule ℝ (E × F)} (hG : CompactDomain G)
    (h : Module.finrank ℝ (graphKer G) = 0) : graphKer G = ⊥ := by
  have := hG.finiteDimensional_ker
  exact Submodule.finrank_eq_zero.1 h

end Abstract

/-- The strip operator of a pattern with `m = 0` is bounded below in norm. -/
theorem stripGraph_below (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) :
    ∃ κ > 0, ∀ p ∈ stripGraph (0 : ℕ) (dn / 2) lam c (Even dn), κ * ‖p.1‖ ≤ ‖p.2‖ := by
  have hcomp := stripGraph_compactDomain (m := 0) hpar hc
  obtain ⟨κ, hκ, h⟩ := exists_norm_snd_ge (stripGraph_isClosed _ _ _ _ _) hcomp
  refine ⟨κ, hκ, fun p hp => h p hp fun k hk => ?_⟩
  rw [graphKer_eq_bot hcomp (stripGraph_ker hpar hc), Submodule.mem_bot] at hk
  rw [hk, inner_zero_left]

/-- The finite operators with `m = 0` have a common lower bound. -/
theorem finite_below (dn : ℕ) (lam : ℤ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) : ∃ κ > 0, ∃ a₀ : ℝ, ∀ (S : ℕ) (o : Fin 4 → ℕ),
    IsFamily 0 dn lam S (o 0) (o 1) (o 2) (o 3) → a₀ ≤ pairSum (o 0) (o 1) → ratio S (o 0) (o 1) ∈ Icc c₀ c₁ →
      ∀ p ∈ finiteSub S o, κ * ‖p.1‖ ≤ ‖p.2‖ := by
  obtain ⟨κ, hκ, a₀, hgap⟩ := finite_gap 0 dn lam (c₁ := c₁) h0 0
  refine ⟨κ, hκ, a₀, fun S o hf ha hr p hp => ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hW : ∃ W : Submodule ℝ (H × H), W ≤ finiteSub S o ∧ Module.finrank ℝ W = 0 + 1 :=
    ⟨_, (Submodule.span_singleton_le_iff_mem p _).2 hp, by rw [zero_add]; exact finrank_span_singleton hp0⟩
  have hpos : 0 < minMaxValue (finiteSub S o) 0 := minMaxValue_pos (finiteSub S o).closed_of_finiteDimensional
    (fun g hg => finiteGraph_closable hg) (compactDomain_of_finiteDimensional _) hW (finiteSub_ker hf).le
  rcases finiteSub_gap hf (hgap _ _ _ _ _ hf ha hr).2 0 with h1 | h1
  · exact absurd h1 hpos.ne'
  · exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (minMaxValue_zero_le hp)

end HalfStrip
