/-
The left end, part 34: the obstructions as combinations of `n` analytic functions, and the orders of their expansions at infinity.
-/
import PrescribedMean.LeftObs
import PrescribedMean.LeftTail

namespace PrescribedMean.LeftRep

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftCount LeftWhole LeftAna LeftGerm LeftObs

variable {m n : ℕ}

theorem rad_sq {K : Set ℝ} (f : Rad K) : ‖f‖ ^ 2 = ∫ s in K, f s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp [pow_two])

theorem rad_int {K : Set ℝ} (f : Rad K) : IntegrableOn (fun s => f s ^ 2) K := (Lp.memLp f).integrable_sq

/-- The obstructions as combinations. -/
theorem rep (hmn : m ≤ n) : ∃ (G : Fin n → ℝ → ℝ) (Λ : (Fin n → ℝ) ≃ₗ[ℝ] Nn m (2 * n)), (∀ j, ∀ z ∈ Ico (0 : ℝ) 1, AnalyticAt ℝ (G j) z) ∧ (∀ j, G j 0 = 0) ∧
    ∀ a, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), (Λ a : Rad (Ioi 0)) s = ga G a (Real.exp (-s)) := by
  obtain ⟨hf, hd⟩ := finrank_Nn hmn
  set b := Module.finBasisOfFinrankEq ℝ (Nn m (2 * n)) hd with hb
  choose G h1 h2 h3 using fun j => ana hmn (b j).2
  refine ⟨G, b.equivFun.symm, h1, h2, fun a => ?_⟩
  have e : ((b.equivFun.symm a : Nn m (2 * n)) : Rad (Ioi 0)) = ∑ j, a j • (b j : Rad (Ioi 0)) := by
    rw [Module.Basis.equivFun_symm_apply]; simp
  rw [e]
  have h4 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ j, (a j • (b j : Rad (Ioi 0)) : Rad (Ioi 0)) s = a j * G j (Real.exp (-s)) := ae_all_iff.2 fun j => by
    filter_upwards [Lp.coeFn_smul (a j) (b j : Rad (Ioi 0)), h3 j] with s a1 a2
    rw [a1, Pi.smul_apply, a2, smul_eq_mul]
  filter_upwards [h4, Lp.coeFn_finsetSum Finset.univ fun j => a j • (b j : Rad (Ioi 0))] with s a1 a2
  rw [a2, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => a1 j

section
variable {G : Fin n → ℝ → ℝ} {Λ : (Fin n → ℝ) ≃ₗ[ℝ] Nn m (2 * n)} (h1 : ∀ j, ∀ z ∈ Ico (0 : ℝ) 1, AnalyticAt ℝ (G j) z) (h2 : ∀ j, G j 0 = 0)
  (h3 : ∀ a, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), (Λ a : Rad (Ioi 0)) s = ga G a (Real.exp (-s)))
include h1

theorem ga_ana' (a : Fin n → ℝ) : ∀ z ∈ Ico (0 : ℝ) 1, AnalyticAt ℝ (ga G a) z := fun z hz =>
  Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (h1 j z hz)

theorem ga_cont (a : Fin n → ℝ) : ContinuousOn (fun s => ga G a (Real.exp (-s))) (Ioi 0) := fun _ hs =>
  (comp_ana (ga_ana' h1 a) hs).continuousAt.continuousWithinAt

include h3

theorem indep (a : Fin n → ℝ) (ha : ∀ᶠ z in 𝓝 (0 : ℝ), ga G a z = 0) : a = 0 := by
  have h7 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := ga G a) (U := Ico (0 : ℝ) 1) (ga_ana' h1 a) isPreconnected_Ico
    ⟨le_rfl, zero_lt_one⟩ ha
  have h8 : (Λ a : Rad (Ioi 0)) = 0 := by
    refine Lp.ext ?_
    filter_upwards [h3 a, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioi (0 : ℝ))), ae_restrict_mem measurableSet_Ioi] with s a1 a2 a3
    rw [a1, a2]; exact h7 (exp_neg_mem a3)
  exact Λ.map_eq_zero_iff.1 (Subtype.ext h8)

include h2 in
theorem isObs (a : Fin n → ℝ) : IsObstruction (Λ a : Rad (Ioi 0)) (ga G a) :=
  ⟨ga_ana' h1 a 0 ⟨le_rfl, zero_lt_one⟩, by simp [ga, h2], fun s => ga G a (Real.exp (-s)), h3 a, fun _ hs => comp_ana (ga_ana' h1 a) hs,
    Eventually.of_forall fun _ => rfl⟩

/-- The expansion at infinity is unique. -/
theorem obs_order (a : Fin n → ℝ) {g : ℝ → ℝ} (hg : IsObstruction (Λ a : Rad (Ioi 0)) g) : analyticOrderAt g 0 = analyticOrderAt (ga G a) 0 := by
  obtain ⟨g1, -, f, f1, f2, f3⟩ := hg
  have e1 : EqOn f (fun s => ga G a (Real.exp (-s))) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq (f1.symm.trans (h3 a)) isOpen_Ioi (fun s hs => (f2 s hs).continuousAt.continuousWithinAt) (ga_cont h1 a)
  refine analyticOrderAt_congr ?_
  refine (g1.frequently_eq_iff_eventually_eq (ga_ana' h1 a 0 ⟨le_rfl, zero_lt_one⟩)).1 ?_
  have h4 : ∀ᶠ z in 𝓝[>] (0 : ℝ), g z = ga G a z := by
    have hl : Tendsto (fun z => -Real.log z) (𝓝[>] (0 : ℝ)) atTop := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    filter_upwards [hl.eventually f3, hl.eventually (eventually_gt_atTop 0), self_mem_nhdsWithin] with z a1 a2 a3
    have a4 := e1 a2
    simp only [neg_neg] at a4 a1
    rw [Real.exp_log a3] at a1 a4
    rw [← a1, a4]
  exact h4.frequently.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_gt hz)

end

end PrescribedMean.LeftRep
