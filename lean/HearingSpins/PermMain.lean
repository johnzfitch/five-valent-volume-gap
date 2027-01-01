/-
"Hearing the Four Outer Spins" (`phase/inverse.tex`), Proposition 4.1, first part: the trace over a period is a symmetric function of `u, v, k`.
-/
import HearingSpins.PermSol
import HearingSpins.PermLarge
import HearingSpins.PeriodDefs

namespace HearingSpins.Perm

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

/-- For `E = -κ²` with large `κ` the traces agree. -/
theorem trace_large {u v k : ℝ} (hvk : k < v) (ρ : ℝ) : ∃ K : ℝ, ∀ κ : ℝ, K ≤ κ →
    TR ((u + v) / 2) ((u - v) / 2) (2 * k) one_pos ρ (-(κ : ℂ) ^ 2) = TR ((u + k) / 2) ((u - k) / 2) (2 * v) one_pos ρ (-(κ : ℂ) ^ 2) := by
  have hs0 : 0 < (v - k) / 2 := by linarith
  obtain ⟨C, -, h1⟩ := sol_large ((u + v) / 2) ((u - v) / 2) (2 * k) ρ
  have hJ : Continuous fun θ => exp (Lam (pA u v) (pB u v) ((v - k) / 2 : ℝ) (ρ / 4) ((1 : ℝ) : ℂ) θ) := (JC.at Lam_jc one_mem).cexp
  obtain ⟨K, h2⟩ := laplace hs0 hJ (exp_ne_zero _) C
  refine ⟨max (max 1 C) K, fun κ hκ => ?_⟩
  have k1 : 1 ≤ κ := (le_max_left _ _).trans ((le_max_left _ _).trans hκ)
  have k2 : C ≤ κ := (le_max_right _ _).trans ((le_max_left _ _).trans hκ)
  have k3 : K ≤ κ := (le_max_right _ _).trans hκ
  obtain ⟨f, hf, f0, f1⟩ := exists_sol (qL_diff ((u + v) / 2) ((u - v) / 2) (2 * k) ρ (-(κ : ℂ) ^ 2)) one_mem 1 (-I * κ)
  refine trace_of_ne hvk hf one_mem ?_
  have cf : Continuous fun θ : ℝ => f (((1 : ℝ) : ℂ) + θ * I) := hf.1.continuousOn.comp_continuous (by fun_prop) (line_mem one_mem)
  have h3 := h2 κ k3 (fun θ => exp (-(κ * θ : ℝ)) * f (((1 : ℝ) : ℂ) + θ * I)) (Continuous.mul (by fun_prop) cf) (h1 κ (by linarith) k2 f hf f0 f1)
  convert h3 using 1
  unfold Tf
  congr 1; funext θ
  have : exp ((κ * θ : ℝ)) * exp (-(κ * θ : ℝ)) = 1 := by rw [← exp_add]; simp
  unfold G0
  rw [ofReal_exp]
  linear_combination (-(exp (Lam (pA u v) (pB u v) ((v - k) / 2 : ℝ) (ρ / 4) ((1 : ℝ) : ℂ) θ) * f (((1 : ℝ) : ℂ) + θ * I))) * this

theorem trace_lt {u v k : ℝ} (hvk : k < v) (ρ : ℝ) :
    TR ((u + v) / 2) ((u - v) / 2) (2 * k) one_pos ρ = TR ((u + k) / 2) ((u - k) / 2) (2 * v) one_pos ρ := by
  obtain ⟨K, hK⟩ := trace_large (u := u) hvk ρ
  have hA : ∀ m n lam : ℝ, AnalyticOnNhd ℂ (TR m n lam one_pos ρ) univ := fun m n lam => (trace_diff m n lam ρ).differentiableOn.analyticOnNhd isOpen_univ
  set c : ℝ := |K| + 1
  have hc : 0 < c := by positivity
  refine (hA _ _ _).eq_of_frequently_eq (hA _ _ _) (z₀ := -(c : ℂ) ^ 2) ?_
  have hl : Tendsto (fun κ : ℝ => -(κ : ℂ) ^ 2) (𝓝[>] c) (𝓝[≠] (-(c : ℂ) ^ 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun κ : ℝ => -(κ : ℂ) ^ 2).tendsto c).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with κ hκ h
    have h1 : κ ^ 2 = c ^ 2 := by exact_mod_cast neg_injective h
    have h2 : c < κ := hκ
    nlinarith
  refine hl.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have h2 : c < κ := hκ
  exact hK κ (by linarith [le_abs_self K])

/-- **Proposition 4.1**, first part: the trace is a symmetric function of the differences `u = m + n`, `v = m - n`, `k = λ / 2`. The exchange of `u` and
`v` changes only the sign of `n`; here is the exchange of `v` and `k`. -/
theorem trace_perm (u v k ρ : ℝ) (E : ℂ) :
    periodTrace ((u + v) / 2) ((u - v) / 2) (2 * k) ρ E = periodTrace ((u + k) / 2) ((u - k) / 2) (2 * v) ρ E := by
  unfold periodTrace
  rcases lt_trichotomy k v with h | rfl | h
  · exact congrFun (trace_lt h ρ) E
  · rfl
  · exact (congrFun (trace_lt h ρ) E).symm

end HearingSpins.Perm
