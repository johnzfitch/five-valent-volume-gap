/-
The left end, part 32: linear combinations of finitely many functions that are analytic at `0`, vanish there and are linearly independent there. The largest
order `D` of a nonzero combination is at least the number of the functions, and the first `D` derivatives at `0` determine the combination.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Algebra.BigOperators.Field

namespace PrescribedMean.LeftGerm

open Filter Topology Set Finset

variable {n : ℕ} {G : Fin n → ℝ → ℝ}

/-- The combination. -/
noncomputable def ga (G : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (z : ℝ) : ℝ := ∑ j, a j * G j z

/-- The Taylor coefficients. -/
noncomputable def cf (f : ℝ → ℝ) (i : ℕ) : ℝ := iteratedDeriv i f 0 / i.factorial

/-- The Taylor coefficients of the combination of the orders `1, …, d`. -/
noncomputable def T (G : Fin n → ℝ → ℝ) (d : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun a i := ∑ j, a j * cf (G j) (i + 1)
  map_add' a b := by ext i; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c a := by ext i; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, RingHom.id_apply]

theorem ga_ana (hG : ∀ j, AnalyticAt ℝ (G j) 0) (a : Fin n → ℝ) : AnalyticAt ℝ (ga G a) 0 :=
  Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hG j)

theorem cf_ga (hG : ∀ j, AnalyticAt ℝ (G j) 0) (a : Fin n → ℝ) (i : ℕ) : cf (ga G a) i = ∑ j, a j * cf (G j) i := by
  have h1 : iteratedDeriv i (ga G a) 0 = ∑ j, iteratedDeriv i (fun z => a j * G j z) 0 :=
    iteratedDeriv_fun_sum fun j _ => (analyticAt_const.mul (hG j)).contDiffAt
  rw [cf, h1, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_const_mul_field, cf]; ring

theorem cf_zero (h0 : ∀ j, G j 0 = 0) (a : Fin n → ℝ) : cf (ga G a) 0 = 0 := by simp [cf, ga, h0]

theorem mem_ker (hG : ∀ j, AnalyticAt ℝ (G j) 0) (h0 : ∀ j, G j 0 = 0) (d : ℕ) (a : Fin n → ℝ) :
    a ∈ LinearMap.ker (T G d) ↔ ((d + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (ga G a) 0 := by
  have hz : ∀ i, cf (ga G a) i = 0 ↔ iteratedDeriv i (ga G a) 0 = 0 := fun i => by
    rw [cf, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i))]
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ga_ana hG a), LinearMap.mem_ker]
  constructor
  · intro h i hi
    rw [← hz]
    rcases i with _ | i
    · exact cf_zero h0 a
    · rw [cf_ga hG]; exact congrFun h ⟨i, by omega⟩
  · intro h
    ext i
    have := (hz (i + 1)).2 (h _ (by omega))
    rw [cf_ga hG] at this; exact this

/-- **The largest order.** -/
theorem exists_D (hG : ∀ j, AnalyticAt ℝ (G j) 0) (h0 : ∀ j, G j 0 = 0) (hi : ∀ a, (∀ᶠ z in 𝓝 (0 : ℝ), ga G a z = 0) → a = 0) (hn : 0 < n) :
    ∃ D : ℕ, n ≤ D ∧ LinearMap.ker (T G D) = ⊥ ∧ (∃ a, a ≠ 0 ∧ analyticOrderAt (ga G a) 0 = D) ∧ ∀ a, a ≠ 0 → analyticOrderAt (ga G a) 0 ≤ D := by
  classical
  have hex : ∃ D, LinearMap.ker (T G D) = ⊥ := by
    have hm : Monotone fun d => OrderDual.toDual (LinearMap.ker (T G d)) := fun d e hde a ha => by
      have ha' : a ∈ LinearMap.ker (T G e) := ha
      change a ∈ LinearMap.ker (T G d)
      rw [mem_ker hG h0] at *
      exact le_trans (by exact_mod_cast Nat.succ_le_succ hde) ha'
    obtain ⟨D, hD⟩ := IsArtinian.monotone_stabilizes (R := ℝ) (M := Fin n → ℝ) ⟨_, hm⟩
    refine ⟨D, (Submodule.eq_bot_iff _).2 fun a ha => hi a (analyticOrderAt_eq_top.1 ?_)⟩
    refine ENat.eq_top_iff_forall_ge.2 fun m => ?_
    have h1 : LinearMap.ker (T G D) = LinearMap.ker (T G (max D m)) := hD _ (le_max_left _ _)
    rw [h1, mem_ker hG h0] at ha
    exact le_trans (by exact_mod_cast (le_max_right D m).trans (Nat.le_succ _)) ha
  set D := Nat.find hex with hDd
  have hD : LinearMap.ker (T G D) = ⊥ := Nat.find_spec hex
  have hnD : n ≤ D := by
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hD)
    simpa using this
  have hle : ∀ a, a ≠ 0 → analyticOrderAt (ga G a) 0 ≤ D := fun a ha => by
    by_contra hc
    refine ha ((Submodule.eq_bot_iff _).1 hD a ((mem_ker hG h0 _ _).2 ?_))
    exact Order.add_one_le_of_lt (not_le.1 hc)
  refine ⟨D, hnD, hD, ?_, hle⟩
  have h2 := Nat.find_min hex (show D - 1 < D by omega)
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 h2
  rw [mem_ker hG h0, Nat.sub_add_cancel (by omega)] at ha
  exact ⟨a, ha0, le_antisymm (hle a ha0) ha⟩

/-- Taylor's formula. -/
theorem taylor {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0) (d : ℕ) :
    ∃ C > 0, ∃ δ > 0, ∀ z, |z| < δ → |f z - ∑ i : Fin d, cf f (i + 1) * z ^ (i + 1 : ℕ)| ≤ C * |z| ^ (d + 1) := by
  obtain ⟨C, hC, h1⟩ := (hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (d + 1)).exists_pos
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1.bound
  refine ⟨C, hC, δ, hδ, fun z hz => ?_⟩
  have h3 := h2 (y := z) (by rwa [dist_zero_right])
  rw [zero_add, FormalMultilinearSeries.partialSum, sum_range_succ', norm_pow, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs] at h3
  convert h3 using 3
  rw [← Fin.sum_univ_eq_sum_range (fun k => (FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n f 0 / n.factorial)) (k + 1) fun _ => z)]
  simp [cf, h0, mul_comm]

/-- Taylor's formula for the combinations, uniformly. -/
theorem taylor_ga (hG : ∀ j, AnalyticAt ℝ (G j) 0) (h0 : ∀ j, G j 0 = 0) (d : ℕ) :
    ∃ C > 0, ∃ δ > 0, ∀ a z, |z| < δ → |ga G a z - ∑ i, T G d a i * z ^ (i + 1 : ℕ)| ≤ C * ‖a‖ * |z| ^ (d + 1) := by
  choose C hC δ hδ h using fun j => taylor (hG j) (h0 j) d
  obtain ⟨ε, hε, h1⟩ : ∃ ε > 0, ∀ j, ε ≤ δ j := by
    have : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ j, e ≤ δ j := Filter.eventually_all.2 fun j => (eventually_le_nhds (hδ j)).filter_mono nhdsWithin_le_nhds
    obtain ⟨e, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨e, h2, h1⟩
  refine ⟨∑ j, C j + 1, add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => (hC j).le) one_pos, ε, hε, fun a z hz => ?_⟩
  have e : ga G a z - ∑ i, T G d a i * z ^ (i + 1 : ℕ) = ∑ j, a j * (G j z - ∑ i : Fin d, cf (G j) (i + 1) * z ^ (i + 1 : ℕ)) := by
    simp only [mul_sub, sum_sub_distrib, ga]
    congr 1
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  calc _ ≤ ∑ j, ‖a‖ * (C j * |z| ^ (d + 1)) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm a j) (h j z (hz.trans_le (h1 j))) (abs_nonneg _) (norm_nonneg _))
    _ = (∑ j, C j) * ‖a‖ * |z| ^ (d + 1) := by rw [← mul_sum, ← sum_mul]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (by positivity)
      linarith

end PrescribedMean.LeftGerm
