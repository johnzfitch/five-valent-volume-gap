/-
The multiplicities of the strip form an analytic family in `L` (`Global.Fam`).
-/
import Separation.FamGraph
import Separation.FamLoc
import Separation.Assemble

namespace Separation.Family

open Set Filter Topology HalfStrip MeasureTheory Module Separation.Alg Separation.Shift Separation.Pot Separation.Fam Separation.Assemble

variable {m dn : ℕ} {lam : ℤ}

/-- The graph for the length `L`. -/
noncomputable def Gr (m dn : ℕ) (lam : ℤ) (L : ℝ) : Submodule ℝ (H × H) := stripGraph m (dn / 2) lam (Real.exp (-L / 2)) (Even dn)

/-- The graph as a Hilbert space. -/
noncomputable abbrev Hi (m dn : ℕ) (lam : ℤ) (L : ℝ) : Submodule ℝ (WithLp 2 (H × H)) := (Gr m dn lam L).comap (WithLp.prodContinuousLinearEquiv 2 ℝ H H : WithLp 2 (H × H) →ₗ[ℝ] H × H)

instance (m dn : ℕ) (lam : ℤ) (L : ℝ) : CompleteSpace (Hi m dn lam L) := by
  have h1 : IsClosed (Hi m dn lam L : Set (WithLp 2 (H × H))) := (stripGraph_isClosed _ _ _ _ _).preimage (WithLp.prodContinuousLinearEquiv 2 ℝ H H).continuous
  exact h1.completeSpace_coe

/-- The two components. -/
noncomputable def Xc (m dn : ℕ) (lam : ℤ) (L : ℝ) : Hi m dn lam L →L[ℝ] H := (ContinuousLinearMap.fst ℝ H H).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ H H : WithLp 2 (H × H) →L[ℝ] H × H).comp (Hi m dn lam L).subtypeL)
noncomputable def Yc (m dn : ℕ) (lam : ℤ) (L : ℝ) : Hi m dn lam L →L[ℝ] H := (ContinuousLinearMap.snd ℝ H H).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ H H : WithLp 2 (H × H) →L[ℝ] H × H).comp (Hi m dn lam L).subtypeL)

lemma inn (L : ℝ) (g h : Hi m dn lam L) : inner ℝ g h = inner ℝ (Xc m dn lam L g) (Xc m dn lam L h) + inner ℝ (Yc m dn lam L g) (Yc m dn lam L h) :=
  WithLp.prod_inner_apply (𝕜 := ℝ) (g : WithLp 2 (H × H)) h

lemma mem (L : ℝ) (p : H × H) : p ∈ Gr m dn lam L ↔ ∃ g, (Xc m dn lam L g, Yc m dn lam L g) = p :=
  ⟨fun h => ⟨⟨WithLp.toLp 2 p, h⟩, rfl⟩, fun ⟨g, hg⟩ => by rw [← hg]; exact g.2⟩

lemma cpt (hpar : (lam - dn) % 2 = 0) (L : ℝ) : IsCompactOperator (Xc m dn lam L) := by
  refine ⟨_, stripGraph_compactDomain (m := m) hpar (Real.exp_pos (-L / 2)), ?_⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun g hg => subset_closure ⟨Yc m dn lam L g, g.2, ?_⟩
  have h1 := inn L g g
  simp only [real_inner_self_eq_norm_sq] at h1
  have h2 : ‖g‖ < 1 := by simpa using hg
  constructor <;> nlinarith [norm_nonneg g, norm_nonneg (Xc m dn lam L g), norm_nonneg (Yc m dn lam L g)]

/-- **The analytic family at the length `L`.** -/
theorem disp (hpar : (lam - dn) % 2 = 0) (L : ℝ) :
    Disp (Gr m dn lam) L (Xc m dn lam L) (Yc m dn lam L) (fun η => M (aF η)) (fun η => M (bI η)) (fun η => M (ww m (dn / 2) lam (Real.exp (-L)) η)) := by
  refine ⟨an_M an_one, an_M an_bI, an_M (an_ww _ _ _ _), ?_, ?_, ?_, Eventually.of_forall fun η => M_symm _, cpt hpar L, ?_⟩
  · rw [aF, zero_smul, add_zero, M_one]
  · rw [bI_zero, M_one]
  · rw [ww_zero, map_zero]
  · filter_upwards [good_ev] with η hg
    refine ⟨mv hg.small, inn L, mem L, ab hg, ba hg, fun x x' => ?_, fun x y => ?_⟩
    · rw [M_inner]; exact mv_inner hg.small x x'
    · refine mem_iff hg ?_ ?_ (x, y)
      · rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      · rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

/-- **The family of the multiplicities.** -/
theorem family (hpar : (lam - dn) % 2 = 0) : Global.Fam (mult m dn lam) := by
  refine ⟨fun t σ hσ => (disp (m := m) hpar t).loc hσ, fun a b => ?_⟩
  rcases lt_or_ge b a with hab | hab
  · exact ⟨0, fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hab)⟩
  -- the lower bound of the levels
  have cs : ContinuousOn (lev m dn lam 0) (Icc a b) := ((sigma_continuousOn hpar 0).comp_continuous (by fun_prop) fun L => Real.exp_pos _).continuousOn
  obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) cs
  have sl : ∀ L, IsSingularList (stripGraph m (dn / 2) lam (Real.exp (-L / 2)) (Even dn)) fun i => lev m dn lam i L := fun L => sigma_isSingularList hpar (Real.exp_pos _)
  have κ0 : 0 < lev m dn lam 0 t₀ := (sl t₀).2.1 0
  obtain ⟨C, hC⟩ := ww_bound m (dn / 2) lam (Real.exp (-a))
  refine ⟨_, fun t ht g hg => (disp (m := m) hpar t).speed (deriv_M an_one) (deriv_M an_bI) ((deriv_M (an_ww _ _ _ _)).trans (hC _ ?_)) κ0 hg ?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (by linarith [ht.1])
  · have h1 := hg.2.2.self_of_nhds
    have h2 := ListDim.finrank_eq (sl t) hg.2.1
    obtain ⟨i, hi⟩ := nonempty_of_ncard_ne_zero (fun hz => h1 (h2.2.trans hz))
    have hi : lev m dn lam i t = g t := hi
    rw [← hi]
    exact (hmin ht).trans ((sl t).1 (Nat.zero_le i))

end Separation.Family
