/-
The limits of the levels: "Four Outer Spins at Fixed Differences" (`patterns.tex`), Theorems 1.1 and 6.1, from the convergence of the
graphs.
-/
import HalfStrip.Domain

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology

variable {m dn : ℕ} {lam : ℤ} {c : ℝ}

/-- The graph of the finite operator as a subspace. -/
noncomputable abbrev finiteSub (S : ℕ) (o : Fin 4 → ℕ) : Submodule ℝ (H × H) := Submodule.span ℝ (finiteGraph S (o 0) (o 1) (o 2) (o 3))

/-- The matrix `8T` of the spins `o`. -/
noncomputable abbrev spinMatrix (S : ℕ) (o : Fin 4 → ℕ) := gridMatrix 2 2 S (o 0) (o 1) (o 2) (o 3)

theorem stripGraph_isClosed (m n lam c : ℝ) (closed : Prop) : IsClosed (stripGraph m n lam c closed : Set (H × H)) :=
  Submodule.isClosed_topologicalClosure _

/-- The graph domain of the strip operator embeds compactly. -/
theorem stripGraph_compactDomain (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) : CompactDomain (stripGraph m (dn / 2) lam c (Even dn)) := by
  obtain ⟨S, o, h⟩ := exists_grids m dn lam hpar hc
  exact (graphConverges hpar hc h).compactDomain

/-- The numbers `σ_i` are the positive singular values of the strip operator. -/
theorem sigma_isSingularList (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) :
    IsSingularList (stripGraph m (dn / 2) lam c (Even dn)) (sigma m (dn / 2) lam (Even dn) c) :=
  exists_isSingularList (stripGraph_isClosed _ _ _ _ _) (fun _ hg => stripGraph_closable _ _ _ _ _ hg) (stripGraph_compactDomain hpar hc)
    (stripGraph_infinite (stripGraph_compactDomain hpar hc))

theorem stripGraph_exists_finrank (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) (j : ℕ) :
    ∃ W : Submodule ℝ (H × H), W ≤ stripGraph m (dn / 2) lam c (Even dn) ∧ Module.finrank ℝ W = j :=
  exists_finrank_eq_of_not_finite
    (fun _ => stripGraph_infinite (m := m) (n := dn / 2) (lam := lam) (stripGraph_compactDomain hpar hc) inferInstance) j

/-- The min-max values of a finite operator are zero or at least the gap. -/
theorem finiteSub_gap {S : ℕ} {o : Fin 4 → ℕ} (h : IsFamily m dn lam S (o 0) (o 1) (o 2) (o 3)) {κ : ℝ}
    (hκ : ∀ i, (∃ x, i < SquareRootGrowth.levelCount (spinMatrix S o) x) → κ ≤ level (spinMatrix S o) i / (2 * pairSum (o 0) (o 1))) (j : ℕ) :
    minMaxValue (finiteSub S o) j = 0 ∨ κ ≤ minMaxValue (finiteSub S o) j := by
  have h0 : ∀ g, ((0 : H), g) ∈ finiteSub S o → g = 0 := fun g hg => finiteGraph_closable hg
  rcases lt_or_ge j (Module.finrank ℝ (graphKer (finiteSub S o))) with hj | hj
  · exact .inl (minMaxValue_eq_zero h0 hj)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  by_cases hW : ∃ W ≤ finiteSub S o, Module.finrank ℝ W = Module.finrank ℝ (graphKer (finiteSub S o)) + i + 1
  · have hi := exists_levelCount h i hW
    exact .inr ((hκ i hi).trans_eq (minMaxValue_finite h i hi).symm)
  · refine .inl ?_
    have he : {x | 0 ≤ x ∧ ∃ W : Submodule ℝ (H × H), W ≤ finiteSub S o ∧
        Module.finrank ℝ W = Module.finrank ℝ (graphKer (finiteSub S o)) + i + 1 ∧ ∀ q ∈ W, ‖q.2‖ ≤ x * ‖q.1‖} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hW ⟨hx.2.choose, hx.2.choose_spec.1, hx.2.choose_spec.2.1⟩
    rw [minMaxValue, he, Real.sInf_empty]

variable {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ}

/-- Along a sequence of grids the kernels have eventually the dimension of the limit, and the levels converge. -/
theorem Grids.limits (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) (h : Grids m dn lam c S o) :
    (∀ᶠ k in atTop, Module.finrank ℝ (graphKer (finiteSub (S k) (o k))) =
        Module.finrank ℝ (graphKer (stripGraph m (dn / 2) lam c (Even dn)))) ∧
      ∀ i, Tendsto (fun k => level (spinMatrix (S k) (o k)) i / (2 * pairSum (o k 0) (o k 1))) atTop
        (𝓝 (sigma m (dn / 2) lam (Even dn) c i)) := by
  have hwin : ∀ᶠ k in atTop, HalfStrip.ratio (S k) (o k 0) (o k 1) ∈ Icc (c / 2) (2 * c) :=
    h.ratio (Icc_mem_nhds (half_lt_self hc) (lt_two_mul_self hc))
  have h0 : ∀ g, ((0 : H), g) ∈ stripGraph m (dn / 2) lam c (Even dn) → g = 0 := fun g hg => stripGraph_closable _ _ _ _ _ hg
  have hker : ∀ᶠ k in atTop, Module.finrank ℝ (graphKer (finiteSub (S k) (o k))) =
      Module.finrank ℝ (graphKer (stripGraph m (dn / 2) lam c (Even dn))) := by
    obtain ⟨κ, hκ, a₀, hgap⟩ := finite_gap m dn lam (c₀ := c / 2) (c₁ := 2 * c) (half_pos hc) 0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hwin.and (h.large.eventually_ge_atTop a₀))
    have hs : StrictMono fun k => k + N := fun a b hab => Nat.add_lt_add_right hab N
    have h1 := (graphConverges hpar hc (h.comp hs)).finrank_ker (fun k => inferInstance) (stripGraph_isClosed _ _ _ _ _)
      (fun k g hg => finiteGraph_closable hg) h0 (stripGraph_infinite (stripGraph_compactDomain hpar hc)) hκ
      fun k j => finiteSub_gap (h.family (k + N)) (hgap _ _ _ _ _ (h.family (k + N)) (hN _ (Nat.le_add_left N k)).2
        (hN _ (Nat.le_add_left N k)).1).2 j
    obtain ⟨N', hN'⟩ := eventually_atTop.1 h1
    refine eventually_atTop.2 ⟨N' + N, fun k hk => ?_⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left N N') hk)
    exact hN' l (Nat.le_of_add_le_add_right hk)
  refine ⟨hker, fun i => ?_⟩
  obtain ⟨-, hval, -⟩ := minMaxValue_eq (stripGraph_isClosed _ _ _ _ _) h0 (stripGraph_compactDomain hpar hc)
    (sigma_isSingularList (m := m) hpar hc)
  have h2 := (graphConverges hpar hc h).tendsto_minMaxValue (fun k => (finiteSub (S k) (o k)).closed_of_finiteDimensional)
    (stripGraph_isClosed _ _ _ _ _) (fun k g hg => finiteGraph_closable hg) h0
    (stripGraph_exists_finrank hpar hc (Module.finrank ℝ (graphKer (stripGraph m (dn / 2) lam c (Even dn))) + i + 1))
  rw [hval i] at h2
  refine h2.congr' ?_
  obtain ⟨κ, -, a₀, hgap⟩ := finite_gap m dn lam (c₀ := c / 2) (c₁ := 2 * c) (half_pos hc) (i + 1)
  filter_upwards [hker, hwin, h.large.eventually_ge_atTop a₀] with k h3 h4 h5
  obtain ⟨x, hx⟩ := (hgap _ _ _ _ _ (h.family k) h5 h4).1
  rw [← h3]
  exact minMaxValue_finite (h.family k) i ⟨x, hx⟩

end HalfStrip
