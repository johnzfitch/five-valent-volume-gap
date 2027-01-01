/-
"Hearing the Four Outer Spins" (`phase/inverse.tex`), Proposition 4.1, second part: solutions change by `O(ρ + |E - κ² / 4|)`, so the Wronskian of a solution
at `ρ` with one at `ρ = 0` gives the first order of a branch with an error `O(ρ²)`.
-/
import HearingSpins.PeriodFirst

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.Connection Asymptotics

variable {m n lam : ℝ} {E κ : ℂ}

/-- The distance of the parameters from `(0, E₀)`. -/
noncomputable def dist0 (E₀ : ℂ) (p : ℝ × ℂ) : ℝ := |p.1| + ‖p.2 - E₀‖

theorem dist0_nonneg (E₀ : ℂ) (p : ℝ × ℂ) : 0 ≤ dist0 E₀ p := by unfold dist0; positivity

theorem dist0_tendsto (E₀ : ℂ) : Tendsto (dist0 E₀) (𝓝 (0, E₀)) (𝓝 0) := by
  have : Continuous (dist0 E₀) := by unfold dist0; fun_prop
  simpa [dist0] using this.tendsto (0, E₀)

/-- The coefficient is Lipschitz in the parameters at `ρ = 0`. -/
theorem coeff_lip {K : Set ℂ} (hK : IsCompact K) (m n lam : ℝ) (E₀ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℂ, |p.1| ≤ 1 → ∀ w ∈ K, ‖qL m n lam p.1 p.2 w - qL m n lam 0 E₀ w‖ ≤ C * dist0 E₀ p := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun w : ℂ => cosh w) (by fun_prop)
  refine ⟨|lam| * |B| + |B| ^ 2 + 1, by positivity, fun p hp w hw => ?_⟩
  have h1 : ‖cosh w‖ ≤ |B| := (hB w hw).trans (le_abs_self B)
  have e : qL m n lam p.1 p.2 w - qL m n lam 0 E₀ w = (lam : ℂ) * p.1 * cosh w / 8 + (p.1 : ℂ) * p.1 * cosh w ^ 2 / 16 + (p.2 - E₀) := by
    unfold qL coeff; push_cast; ring
  have h2 : ‖(lam : ℂ) * p.1 * cosh w / 8‖ ≤ |lam| * |B| * |p.1| := by
    rw [norm_div, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, show ‖(8 : ℂ)‖ = 8 by simp]
    calc |lam| * |p.1| * ‖cosh w‖ / 8 ≤ |lam| * |p.1| * ‖cosh w‖ := div_le_self (by positivity) (by norm_num)
      _ ≤ |lam| * |p.1| * |B| := by gcongr
      _ = _ := by ring
  have h3 : ‖(p.1 : ℂ) * p.1 * cosh w ^ 2 / 16‖ ≤ |B| ^ 2 * |p.1| := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, show ‖(16 : ℂ)‖ = 16 by simp]
    calc |p.1| * |p.1| * ‖cosh w‖ ^ 2 / 16 ≤ |p.1| * |p.1| * ‖cosh w‖ ^ 2 := div_le_self (by positivity) (by norm_num)
      _ ≤ 1 * |p.1| * |B| ^ 2 := by gcongr
      _ = _ := by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add_left ((norm_add_le _ _).trans (add_le_add h2 h3)) _).trans ?_)
  unfold dist0
  have a1 : 0 ≤ (|lam| * |B| + |B| ^ 2) * ‖p.2 - E₀‖ := by positivity
  have a2 := abs_nonneg p.1
  nlinarith

/-- Solutions for parameters near `(0, E₀)` are close on compact convex sets, with an error that is linear in the parameters. -/
theorem sol_lip {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K) (hs : K ⊆ RH) (h1 : ((1 : ℝ) : ℂ) ∈ K) (m n lam : ℝ) (E₀ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℝ × ℂ in 𝓝 (0, E₀), ∀ f g : ℂ → ℂ, Sol (qL m n lam p.1 p.2) f → Sol (qL m n lam 0 E₀) g → ∀ w ∈ K,
      dat (fun w => f w - g w) w ≤ C * (dat (fun w => f w - g w) ((1 : ℝ) : ℂ) + dist0 E₀ p * dat g ((1 : ℝ) : ℂ)) := by
  obtain ⟨C, hC, hb⟩ := coeff_lip hK m n lam E₀
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((qL_diff m n lam 0 E₀).continuousOn.mono hs)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun w : ℂ => w - ((1 : ℝ) : ℂ)) (by fun_prop)
  set G := gc |R| (|M| + 1)
  have hG : 0 < G := gc_pos (abs_nonneg _)
  have l1 : Tendsto (fun p => C * dist0 E₀ p) (𝓝 (0, E₀)) (𝓝 0) := by simpa using (dist0_tendsto E₀).const_mul C
  refine ⟨G ^ 2 * (1 + C), by positivity, ?_⟩
  filter_upwards [l1.eventually (gt_mem_nhds one_pos), (dist0_tendsto E₀).eventually (gt_mem_nhds one_pos)] with p h2 h3 f g hf hg w hw
  have hp : |p.1| ≤ 1 := by unfold dist0 at h3; linarith [norm_nonneg (p.2 - E₀)]
  have hd := dist0_nonneg E₀ p
  have hseg : segment ℝ ((1 : ℝ) : ℂ) w ⊆ K := hc.segment_subset h1 hw
  have h4 : ∀ z ∈ segment ℝ ((1 : ℝ) : ℂ) w, ‖qL m n lam 0 E₀ z‖ ≤ |M| + 1 := fun z hz => (hM z (hseg hz)).trans (by linarith [le_abs_self M])
  have h5 : ∀ z ∈ segment ℝ ((1 : ℝ) : ℂ) w, ‖qL m n lam p.1 p.2 z‖ ≤ |M| + 1 := fun z hz => by
    have := norm_add_le (qL m n lam p.1 p.2 z - qL m n lam 0 E₀ z) (qL m n lam 0 E₀ z)
    rw [sub_add_cancel] at this
    linarith [hb p hp z (hseg hz), hM z (hseg hz), le_abs_self M]
  have h6 := sol_diff hf hg (hs h1) (hs hw) (by positivity) (mul_nonneg hC hd) h5 h4 (fun z hz => hb p hp z (hseg hz)) (right_mem_segment ℝ _ _)
  have h8 : gc ‖w - ((1 : ℝ) : ℂ)‖ (|M| + 1) ≤ G := by
    have := (hR w hw).trans (le_abs_self R)
    show (1 + _) * Real.exp _ ≤ (1 + |R|) * Real.exp (|R| * (1 + (|M| + 1)))
    gcongr
  have h9 := (gc_pos (l := ‖w - ((1 : ℝ) : ℂ)‖) (M := |M| + 1) (norm_nonneg _)).le
  set x := dat (fun w => f w - g w) ((1 : ℝ) : ℂ)
  set y := dat g ((1 : ℝ) : ℂ)
  have hx : 0 ≤ x := dat_nonneg _ _
  have hy : 0 ≤ y := dat_nonneg _ _
  have hdy := mul_nonneg hd hy
  calc _ ≤ gc ‖w - ((1 : ℝ) : ℂ)‖ (|M| + 1) ^ 2 * (x + C * dist0 E₀ p * y) := h6
    _ ≤ G ^ 2 * (x + C * dist0 E₀ p * y) := by
        have : 0 ≤ C * dist0 E₀ p * y := by positivity
        gcongr
    _ ≤ G ^ 2 * ((1 + C) * (x + dist0 E₀ p * y)) := by
        gcongr
        nlinarith [mul_nonneg hC hx]
    _ = _ := by ring

/-- The rectangle that contains `1`, `1 + 2πi` and the line of the averages. -/
def box : Set ℂ := Icc (1 : ℝ) 2 ×ℂ Icc (0 : ℝ) (2 * Real.pi)

theorem box_props : IsCompact box ∧ Convex ℝ box ∧ box ⊆ RH ∧ ((1 : ℝ) : ℂ) ∈ box ∧ ((1 : ℝ) : ℂ) + per ∈ box ∧ ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ((2 : ℝ) : ℂ) + t * I ∈ box := by
  have hπ := Real.pi_pos
  refine ⟨isCompact_Icc.reProdIm isCompact_Icc, ?_, fun w hw => ?_, ?_, ?_, fun t ht => ?_⟩
  · exact ((convex_Icc (1 : ℝ) 2).linear_preimage reLm).inter ((convex_Icc (0 : ℝ) (2 * Real.pi)).linear_preimage imLm)
  · exact lt_of_lt_of_le one_pos (mem_reProdIm.1 hw).1.1
  · rw [box, mem_reProdIm]; refine ⟨by constructor <;> simp, ⟨by simp, ?_⟩⟩; simp; positivity
  · rw [box, mem_reProdIm]; refine ⟨by constructor <;> simp [per], ⟨?_, by simp [per]⟩⟩; simp [per]; positivity
  · rw [box, mem_reProdIm]; refine ⟨by constructor <;> simp, ?_⟩; simpa using ht

/-- The solutions with a fixed multiplier are Lipschitz in the parameters at `ρ = 0`. -/
theorem eig_lip (m n lam : ℝ) (e : ℂ × ℂ) (E₀ μ' : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℝ × ℂ in 𝓝 (0, E₀), ∀ w ∈ box, ‖eig m n lam e (p, μ') w - eig m n lam e ((0, E₀), μ') w‖ ≤ C * dist0 E₀ p := by
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := box_props
  obtain ⟨C, hC, h⟩ := sol_lip b1 b2 b3 b4 m n lam E₀
  set D := dat (eig m n lam e ((0, E₀), μ')) ((1 : ℝ) : ℂ)
  have hD : 0 ≤ D := dat_nonneg _ _
  have hdat : ∀ a b : ℂ, dat (fund m n lam one_pos 0 E₀ a b) ((1 : ℝ) : ℂ) = ‖(a, b)‖ := fun a b => by
    obtain ⟨-, h2, h3⟩ := fund_spec m n lam one_pos 0 E₀ a b
    unfold dat; rw [h2, h3]
  refine ⟨C * (C * (‖e.1‖ + ‖e.2‖) + D), by positivity, h.mono fun p hp w hw => ?_⟩
  have hd := dist0_nonneg E₀ p
  have hf : ∀ a b : ℂ, ‖(a, b)‖ ≤ 1 → dat (fun w => fund m n lam one_pos p.1 p.2 a b w - fund m n lam one_pos 0 E₀ a b w) (((1 : ℝ) : ℂ) + per) ≤ C * dist0 E₀ p := fun a b hab => by
    obtain ⟨h1, h2, h3⟩ := fund_spec m n lam one_pos p.1 p.2 a b
    obtain ⟨k1, k2, k3⟩ := fund_spec m n lam one_pos 0 E₀ a b
    have h4 := hp _ _ h1 k1 _ b5
    have h5 : dat (fun w => fund m n lam one_pos p.1 p.2 a b w - fund m n lam one_pos 0 E₀ a b w) ((1 : ℝ) : ℂ) = 0 := by
      unfold dat; beta_reduce; rw [deriv_sub' h1.1 k1.1 (b3 b4), h2, h3, k2, k3]; simp
    rw [h5, zero_add, hdat] at h4
    refine h4.trans ?_
    calc C * (dist0 E₀ p * ‖(a, b)‖) ≤ C * (dist0 E₀ p * 1) := by gcongr
      _ = _ := by ring
  have f1 := hf 1 0 (by simp)
  have f2 := hf 0 1 (by simp)
  obtain ⟨d1, d2⟩ := eig_data (m := m) (n := n) (lam := lam) e (p, μ')
  obtain ⟨d3, d4⟩ := eig_data (m := m) (n := n) (lam := lam) e ((0, E₀), μ')
  have s1 := eig_sol (m := m) (n := n) (lam := lam) e (p, μ')
  have s2 := eig_sol (m := m) (n := n) (lam := lam) e ((0, E₀), μ')
  have hdiff : ∀ {u v : ℂ → ℂ}, Sol (qL m n lam p.1 p.2) u → Sol (qL m n lam 0 E₀) v → deriv (fun w => u w - v w) (((1 : ℝ) : ℂ) + per) = deriv u (((1 : ℝ) : ℂ) + per) - deriv v (((1 : ℝ) : ℂ) + per) :=
    fun hu hv => deriv_sub' hu.1 hv.1 (b3 b5)
  have h6 : dat (fun w => eig m n lam e (p, μ') w - eig m n lam e ((0, E₀), μ') w) ((1 : ℝ) : ℂ) ≤ C * dist0 E₀ p * (‖e.1‖ + ‖e.2‖) := by
    have c1 := (norm_le_dat _ _).trans f1
    have c2 := (norm_le_dat _ _).trans f2
    have c3 := (norm_deriv_le_dat _ _).trans f1
    have c4 := (norm_deriv_le_dat _ _).trans f2
    rw [hdiff (fund_spec m n lam one_pos p.1 p.2 1 0).1 (fund_spec m n lam one_pos 0 E₀ 1 0).1] at c3
    rw [hdiff (fund_spec m n lam one_pos p.1 p.2 0 1).1 (fund_spec m n lam one_pos 0 E₀ 0 1).1] at c4
    beta_reduce at c1 c2
    refine dat_le ?_ ?_
    · rw [d1, d3]
      unfold ex
      calc _ = ‖(fund m n lam one_pos p.1 p.2 1 0 (((1 : ℝ) : ℂ) + per) - fund m n lam one_pos 0 E₀ 1 0 (((1 : ℝ) : ℂ) + per)) * e.1 +
            (fund m n lam one_pos p.1 p.2 0 1 (((1 : ℝ) : ℂ) + per) - fund m n lam one_pos 0 E₀ 0 1 (((1 : ℝ) : ℂ) + per)) * e.2‖ := by congr 1; ring
        _ ≤ C * dist0 E₀ p * ‖e.1‖ + C * dist0 E₀ p * ‖e.2‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]; gcongr
        _ = _ := by ring
    · rw [deriv_sub' s1.1 s2.1 (b3 b4), d2, d4]
      unfold ey
      calc _ = ‖(deriv (fund m n lam one_pos p.1 p.2 1 0) (((1 : ℝ) : ℂ) + per) - deriv (fund m n lam one_pos 0 E₀ 1 0) (((1 : ℝ) : ℂ) + per)) * e.1 +
            (deriv (fund m n lam one_pos p.1 p.2 0 1) (((1 : ℝ) : ℂ) + per) - deriv (fund m n lam one_pos 0 E₀ 0 1) (((1 : ℝ) : ℂ) + per)) * e.2‖ := by congr 1; ring
        _ ≤ C * dist0 E₀ p * ‖e.1‖ + C * dist0 E₀ p * ‖e.2‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]; gcongr
        _ = _ := by ring
  refine (norm_le_dat (fun w => eig m n lam e (p, μ') w - eig m n lam e ((0, E₀), μ') w) w).trans ((hp _ _ s1 s2 w hw).trans ?_)
  calc _ ≤ C * (C * dist0 E₀ p * (‖e.1‖ + ‖e.2‖) + dist0 E₀ p * D) := by gcongr
    _ = _ := by ring

end HearingSpins.Period
