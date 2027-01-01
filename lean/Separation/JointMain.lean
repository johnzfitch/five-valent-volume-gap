/-
The forward half of "Completeness of Separation", the joint limit: a vector of the singular space is not orthogonal to all pairs of the domain that are eigenvectors of both limits.
-/
import Separation.JointLim
import Separation.Converse
import HalfStrip.Domain
import HalfStrip.Sampling

namespace Separation.JointLim

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Op Separation.Cons Separation.Tst PhaseRule PhaseRule.LinearTest VolumeGap UniformGap Separation.Copy

variable {m dn : ℕ} {lam : ℤ} {c σ : ℝ}

/-- **The joint limit.** -/
theorem exists_joint (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) {u v : H} (hu : u ≠ 0) (h : (u, v) ∈ singularSpace (stripGraph m (dn / 2) lam c (Even dn)) σ) :
    ∃ x y : H, ∃ μ : ℝ, InDomain m (dn / 2) lam c (Even dn) (x, y) ∧ (∀ p ∈ stripGraph m (dn / 2) lam c (Even dn), inner ℝ p.2 y = σ ^ 2 * inner ℝ p.1 x) ∧ ‖x‖ = 1 ∧
      inner ℝ x u ≠ 0 ∧ ∀ φ, IsTst φ → (∫ p in strip, x p * aOp m (dn / 2) lam c φ p = μ * ∫ p in strip, x p * φ p) ∧
        ∫ p in strip, y p * aOp m (dn / 2) lam c φ p = μ * ∫ p in strip, y p * φ p := by
  obtain ⟨h1, h2⟩ := Converse.mem_singularSpace.1 h
  obtain ⟨S, o, hg⟩ := exists_grids m dn lam hpar hc
  choose N ξ s ν hsys e1 e2 using fun k => Joint.exists_sys (S k) (o k 0) (o k 1) (o k 2) (o k 3)
  have hfin : ∀ k, IsClosed (Submodule.span ℝ (finiteGraph (S k) (o k 0) (o k 1) (o k 2) (o k 3)) : Set (H × H)) := fun k => by
    -- the finite graph is the range of a map from a finite dimensional space
    have : FiniteDimensional ℝ (Submodule.span ℝ (finiteGraph (S k) (o k 0) (o k 1) (o k 2) (o k 3))) := by
      refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range ((stepCls (S k) (gr (S k) (o k)) true).comp (Joint.ext (S k) (o k 0) (o k 1) (o k 2) (o k 3) true) |>.prodMap
        ((stepCls (S k) (gr (S k) (o k)) false).comp (Joint.ext (S k) (o k 0) (o k 1) (o k 2) (o k 3) false)))) fun q hq => ?_
      obtain ⟨η, rfl⟩ := mem_finiteGraph.1 (mem_span_finiteGraph.1 hq)
      exact ⟨(Joint.res _ _ _ _ _ true η, Joint.res _ _ _ _ _ false (finiteOp _ _ _ _ _ η)), Prod.ext (Joint.em_res η) (Joint.em_res _)⟩
    exact Submodule.closed_of_finiteDimensional _
  obtain ⟨φ, hφ, j, x, y, -, k2, k3, k4, l1, l2⟩ := Pick.exists_limit (graphConverges hpar hc hg) hfin (Submodule.isClosed_topologicalClosure _) hsys hu h1 h2
  have hg' := hg.comp hφ
  -- the limit is in the domain
  have hdom : InDomain m (dn / 2) lam c (Even dn) (x, y) := by
    obtain ⟨χ, hχ, p, hp, a1, a2⟩ := compactness hc hg' (fun k => mem_span_finiteGraph.1 ((hsys (φ k)).mem (j k))) (by
      obtain ⟨C, hC⟩ := (l1.prodMk_nhds l2).norm.bddAbove_range
      exact ⟨C, fun k => hC ⟨k, rfl⟩⟩)
    have b1 : p.1 = x := tendsto_nhds_unique a1 (l1.comp hχ.tendsto_atTop)
    have b2 : p.2 = y := ext_inner_right ℝ fun z => tendsto_nhds_unique (a2 z) ((l2.comp hχ.tendsto_atTop).inner tendsto_const_nhds)
    rwa [show (x, y) = p from Prod.ext b1.symm b2.symm]
  -- the relation of the limits for a test function
  set t : ℕ → ℝ := fun k => 8 / pairSum (o (φ k) 0) (o (φ k) 1) ^ 2 * ν (φ k) (j k) - sh (HalfStrip.Sampling.kk (S (φ k))) (pairSum (o (φ k) 0) (o (φ k) 1)) (pairSum (o (φ k) 2) (o (φ k) 3)) m (dn / 2) with ht
  have key : ∀ f, IsTst f → ∃ q₀ q₁ : H, q₀ =ᵐ[volume.restrict strip] f ∧ q₁ =ᵐ[volume.restrict strip] aOp m (dn / 2) lam c f ∧
      (∃ A B : ℕ → ℝ, Tendsto A atTop (𝓝 (inner ℝ x q₀)) ∧ Tendsto B atTop (𝓝 (inner ℝ x q₁)) ∧ ∀ k, B k = t k * A k) ∧
      ∃ A B : ℕ → ℝ, Tendsto A atTop (𝓝 (inner ℝ y q₀)) ∧ Tendsto B atTop (𝓝 (inner ℝ y q₁)) ∧ ∀ k, B k = t k * A k := fun f hf => by
    obtain ⟨ψ, p1, p11, p2, p22, δ, X, hj, hcore, hψ⟩ := exists_psi hf.smooth hf.cpt hf.sub (m := m) (n := dn / 2) (lam := lam) hc.ne'
    obtain ⟨q₀, hq0⟩ := exists_cls hf.smooth.continuous hf.cpt
    obtain ⟨q₁, hq1⟩ := exists_cls (aOp_cont (m := m) (n := dn / 2) (lam := lam) (c := c) hf) (aOp_supp hf)
    have m0 : q₀ =ᵐ[volume.restrict strip] fun x => √(Real.sinh x.1 * Real.sin x.2) * ψ (Real.cosh x.1, Real.cos x.2) :=
      hq0.trans ((ae_restrict_mem Tst.isOpen_strip.measurableSet).mono fun x hx => (hψ x hx).1)
    have m1 : q₁ =ᵐ[volume.restrict strip] fun x => √(Real.sinh x.1 * Real.sin x.2) * dLim m (dn / 2) lam c ψ p1 p11 p2 p22 (Real.cosh x.1, Real.cos x.2) :=
      hq1.trans ((ae_restrict_mem Tst.isOpen_strip.measurableSet).mono fun x hx => (hψ x hx).2)
    obtain ⟨c1, c2⟩ := consistency hc hg' hj hcore m0 m1 (ε := 1) le_rfl
    obtain ⟨c3, c4⟩ := consistency hc hg' hj hcore m0 m1 (ε := 0) zero_le_one
    refine ⟨q₀, q₁, hq0, hq1, ⟨_, _, l1.inner c1, l1.inner c2, fun k => ?_⟩, _, _, l2.inner c3, l2.inner c4, fun k => ?_⟩
    · exact inner_sc (o := o (φ k)) (b := true) (e1 (φ k) (j k)) ψ
    · exact inner_sc (o := o (φ k)) (b := false) (e2 (φ k) (j k)) ψ
  obtain ⟨f₀, hf0, hne⟩ := exists_tst (x := x) (by intro h0; rw [h0, norm_zero] at k3; exact zero_ne_one k3)
  obtain ⟨q₀, q₁, hq0, hq1, ⟨A, B, hA, hB, hAB⟩, -⟩ := key f₀ hf0
  rw [← inner_eq x q₀ EventuallyEq.rfl hq0] at hne
  have hlim : Tendsto t atTop (𝓝 (inner ℝ x q₁ / inner ℝ x q₀)) := by
    refine (hB.div hA hne).congr' ?_
    filter_upwards [hA.eventually_ne hne] with k hk
    rw [Pi.div_apply, hAB, mul_div_cancel_right₀ _ hk]
  refine ⟨x, y, inner ℝ x q₁ / inner ℝ x q₀, hdom, k2, k3, k4, fun f hf => ?_⟩
  obtain ⟨r₀, r₁, hr0, hr1, ⟨A₁, B₁, hA1, hB1, hAB1⟩, A₂, B₂, hA2, hB2, hAB2⟩ := key f hf
  constructor
  · rw [← inner_eq x r₀ EventuallyEq.rfl hr0, ← inner_eq x r₁ EventuallyEq.rfl hr1]
    exact tendsto_nhds_unique hB1 ((hlim.mul hA1).congr fun k => (hAB1 k).symm)
  · rw [← inner_eq y r₀ EventuallyEq.rfl hr0, ← inner_eq y r₁ EventuallyEq.rfl hr1]
    exact tendsto_nhds_unique hB2 ((hlim.mul hA2).congr fun k => (hAB2 k).symm)

end Separation.JointLim
