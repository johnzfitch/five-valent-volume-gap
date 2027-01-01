/-
The strip operator has infinite rank once its graph domain is compact: the functions `P(s) φ(s, t)` with polynomials `P` and one bump function
`φ` are test functions, and their classes are linearly independent.
-/
import HalfStrip.OperatorTest
import HalfStrip.AbstractBasic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

namespace HalfStrip.Op

open MeasureTheory Set Filter Topology Polynomial
open scoped ContDiff

/-- A smooth function with compact support in the open half-strip is a test function. -/
theorem IsInner.core {φ : ℝ × ℝ → ℝ} (h : IsInner φ) (closed : Prop) : IsCore closed φ := by
  have hn : ∀ p : ℝ × ℝ, p ∉ strip → ∃ r > 0, ∀ x, dist x p < r → φ x = 0 := fun p hp => by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_tsupport φ).isOpen_compl p fun h' => hp (h.subset h')
    exact ⟨r, hr, fun x hx => image_eq_zero_of_notMem_tsupport (hb hx)⟩
  obtain ⟨R, hR⟩ := h.compact.isBounded.subset_closedBall 0
  obtain ⟨r, hr, h1⟩ := hn (0, 0) fun h' => lt_irrefl (0 : ℝ) h'.1
  obtain ⟨r', hr', h2⟩ := hn (0, Real.pi) fun h' => lt_irrefl (0 : ℝ) h'.1
  refine ⟨h.smooth, ⟨R + 1, fun p _ hp => image_eq_zero_of_notMem_tsupport fun h' => ?_⟩, ⟨min r r', lt_min hr hr', fun p _ hp => ?_⟩,
    fun t _ => h.zero fun h' => lt_irrefl (0 : ℝ) h'.1, fun s _ => h.zero fun h' => lt_irrefl (0 : ℝ) h'.2.1,
    fun _ s _ => h.zero fun h' => lt_irrefl Real.pi h'.2.2⟩
  · have h3 := mem_closedBall_zero_iff.1 (hR h')
    have h4 : p.1 ≤ ‖p‖ := (Real.le_norm_self _).trans (norm_fst_le p)
    linarith
  · exact hp.elim (fun h' => h1 p (h'.trans_le (min_le_left _ _))) fun h' => h2 p (h'.trans_le (min_le_right _ _))

/-- One bump function. -/
theorem exists_inner : ∃ φ, IsInner φ ∧ φ (2, 1) = 1 := by
  let f : ContDiffBump ((2 : ℝ), (1 : ℝ)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport, ?_⟩, f.one_of_mem_closedBall (by simp [f])⟩
  rw [f.tsupport_eq]
  intro p hp
  have hp' : dist p (2, 1) ≤ 1 / 2 := hp
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hp'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp'
  dsimp only at h1 h2 h3 h4
  exact ⟨show 0 < p.1 by linarith, show 0 < p.2 by linarith, show p.2 < Real.pi by linarith [Real.pi_gt_three]⟩

lemma IsInner.poly {φ : ℝ × ℝ → ℝ} (h : IsInner φ) (P : ℝ[X]) : IsInner fun p => P.eval p.1 * φ p :=
  ⟨((show ContDiff ℝ ∞ fun x : ℝ => P.eval x by
    have h1 := P.contDiff_aeval (𝕜 := ℝ) ∞
    simp only [Polynomial.coe_aeval_eq_eval] at h1
    exact h1).comp contDiff_fst).mul h.smooth, h.compact.mul_left, tsupport_mul_subset_right.trans h.subset⟩

/-- The classes of the functions `P(s) φ`. -/
noncomputable def polyCls {φ : ℝ × ℝ → ℝ} (h : IsInner φ) : ℝ[X] →ₗ[ℝ] H where
  toFun P := (inner_memLp (h.poly P)).toLp _
  map_add' P Q := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ ((inner_memLp (h.poly P)).add (inner_memLp (h.poly Q))) (Eventually.of_forall fun p => by simp [add_mul])
  map_smul' r P := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ ((inner_memLp (h.poly P)).const_smul r) (Eventually.of_forall fun p => by simp [mul_assoc])

lemma polyCls_injective {φ : ℝ × ℝ → ℝ} (h : IsInner φ) (h1 : φ (2, 1) = 1) : Function.Injective (polyCls h) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro P hP
  have h2 : (fun p : ℝ × ℝ => P.eval p.1 * φ p) =ᵐ[volume.restrict strip] fun _ => 0 :=
    (MemLp.coeFn_toLp (inner_memLp (h.poly P))).symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 (LinearMap.mem_ker.1 hP))
  have h3 := Measure.eqOn_open_of_ae_eq h2 isOpen_strip (h.poly P).smooth.continuous.continuousOn continuousOn_const
  have hU : ∀ᶠ s in 𝓝 (2 : ℝ), (s, (1 : ℝ)) ∈ strip ∧ φ (s, 1) ≠ 0 := by
    have hc : ContinuousAt (fun s : ℝ => (s, (1 : ℝ))) 2 := by fun_prop
    refine (hc.eventually_mem (isOpen_strip.mem_nhds ?_)).and
      ((h.smooth.continuous.continuousAt.comp hc).eventually_ne (by simp [h1]))
    exact h.subset (subset_tsupport _ (by simp [h1]))
  refine Polynomial.eq_zero_of_infinite_isRoot P ((infinite_of_mem_nhds (2 : ℝ) hU).mono fun s hs => ?_)
  exact (mul_eq_zero.1 (h3 hs.1)).resolve_right hs.2

theorem stripGraph_infinite' {m n lam c : ℝ} {closed : Prop} (hc : CompactDomain (stripGraph m n lam c closed)) :
    ¬ FiniteDimensional ℝ ((stripGraph m n lam c closed).map (LinearMap.snd ℝ H H)) := by
  intro hfin
  set G := stripGraph m n lam c closed
  have hK : FiniteDimensional ℝ (graphKer G) := hc.finiteDimensional_ker
  have hG : G.FG := by
    refine Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.snd ℝ H H) (Module.Finite.iff_fg.1 hfin) ?_
    have e : G ⊓ LinearMap.ker (LinearMap.snd ℝ H H) = (graphKer G).map (LinearMap.inl ℝ H H) := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨h1, h2⟩
        obtain rfl : y = 0 := h2
        exact ⟨x, h1, rfl⟩
      · rintro ⟨z, h1, h2⟩
        rw [← h2]
        exact ⟨h1, rfl⟩
    rw [e]
    exact (Module.Finite.iff_fg.1 hK).map _
  obtain ⟨φ, h, h1⟩ := exists_inner
  have hU : FiniteDimensional ℝ (G.map (LinearMap.fst ℝ H H)) := Module.Finite.iff_fg.2 (hG.map _)
  have hr : ∀ P, polyCls h P ∈ G.map (LinearMap.fst ℝ H H) := fun P => by
    refine ⟨(polyCls h P, (stripL_inner m n lam c (h.poly P)).toLp _), ?_, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨_, (h.poly P).core closed, MemLp.coeFn_toLp (inner_memLp (h.poly P)),
        MemLp.coeFn_toLp (stripL_inner m n lam c (h.poly P))⟩)
  refine Polynomial.not_finite (R := ℝ) (Module.Finite.of_injective ((polyCls h).codRestrict _ hr) fun P Q hPQ => ?_)
  exact polyCls_injective h h1 (congrArg Subtype.val hPQ)

end HalfStrip.Op
