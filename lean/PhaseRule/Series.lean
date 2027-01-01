/-
"One Equation for the Five-Spin Strip" (`phase.tex`), Lemma 4.1: the connection coefficients of the Gauss series at `1` and of the Kummer series
at infinity, as limits along the real axis.
-/
import PhaseRule.SeriesGauss
import PhaseRule.SeriesKummer

namespace PhaseRule

open Complex Filter Topology

/-! ### FROZEN definitions -/

/-- The coefficients of `₂F₁(A, B; C; u)`. -/
noncomputable def gaussCoeff (A B C : ℂ) (n : ℕ) : ℂ :=
  (ascPochhammer ℂ n).eval A * (ascPochhammer ℂ n).eval B / ((ascPochhammer ℂ n).eval C * n.factorial)

/-- The coefficients of `₁F₁(A; C; v)`. -/
noncomputable def kummerCoeff (A C : ℂ) (n : ℕ) : ℂ := (ascPochhammer ℂ n).eval A / ((ascPochhammer ℂ n).eval C * n.factorial)

/-! ### FROZEN statements

`Complex.Gamma` is zero at its poles, so `1 / Γ` is the entire function in all formulas. -/

/-- `(1 - u)^m ₂F₁(A, B; C; u) → Γ(C) Γ(m) / (Γ(A) Γ(B))` as `u → 1`, for `A + B - C = m ≥ 1`. -/
theorem gauss_singular {A B C : ℂ} {m : ℕ} (hm : 1 ≤ m) (h : A + B - C = m) (hC : ∀ n : ℕ, C ≠ -n) :
    Tendsto (fun u : ℝ => ((1 - u : ℝ) : ℂ) ^ m * ∑' n, gaussCoeff A B C n * (u : ℂ) ^ n) (𝓝[<] 1)
      (𝓝 (Gamma C * Gamma m / (Gamma A * Gamma B))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hlt : ∀ᶠ u : ℝ in 𝓝[<] 1, u ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  have hu : Tendsto (fun u : ℝ => u) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine (Series.toeplitz (p := fun u n => (1 - u) ^ (k + 1) * ((n + k).choose k * u ^ n)) ?_ ?_ ?_
    (Series.tendsto_quotient (by linear_combination h) hC hm)).congr' ?_
  · filter_upwards [hlt] with u hu n
    have := hu.1.le
    have := sub_nonneg.2 hu.2.le
    positivity
  · filter_upwards [hlt] with u hu
    have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one k (r := u) (by rw [Real.norm_of_nonneg hu.1.le]; exact hu.2)).mul_left
      ((1 - u) ^ (k + 1))
    rwa [mul_one_div_cancel (pow_ne_zero _ (sub_pos.2 hu.2).ne')] at h1
  · intro n
    have h1 := ((hu.const_sub 1).pow (k + 1)).mul ((hu.pow n).const_mul ((n + k).choose k : ℝ))
    simpa using h1
  · filter_upwards with u
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have h1 := Series.choose_mul_factorial n k
    have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h3 := Series.ascPochhammer_ne_zero (Series.natCast_ne_neg hm) n
    have h4 := Series.ascPochhammer_ne_zero hC n
    rw [← h1] at h3 ⊢
    have h5 := left_ne_zero_of_mul h3
    rw [gaussCoeff]
    push_cast
    field_simp

/-- `₂F₁(A, B; A + B; u) / (-log (1 - u)) → Γ(A + B) / (Γ(A) Γ(B))` as `u → 1`. -/
theorem gauss_log {A B C : ℂ} (h : A + B = C) (hC : ∀ n : ℕ, C ≠ -n) :
    Tendsto (fun u : ℝ => (∑' n, gaussCoeff A B C n * (u : ℂ) ^ n) / ((-Real.log (1 - u) : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Gamma C / (Gamma A * Gamma B))) := by
  have hlt : ∀ᶠ u : ℝ in 𝓝[<] 1, u ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  have hu : Tendsto (fun u : ℝ => u) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlog : Tendsto (fun u : ℝ => -Real.log (1 - u)) (𝓝[<] 1) atTop := by
    refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · simpa using hu.const_sub 1
    · filter_upwards [hlt] with u hu using sub_pos.2 hu.2
  have hpos : ∀ᶠ u : ℝ in 𝓝[<] 1, 0 < -Real.log (1 - u) := hlog.eventually_gt_atTop 0
  have key := Series.toeplitz (p := fun u n => u ^ (n + 1) / (n + 1) / -Real.log (1 - u)) (l := 𝓝[<] 1) ?_ ?_ ?_
    (Series.tendsto_quotient_log h hC)
  · have h0 : Tendsto (fun u : ℝ => gaussCoeff A B C 0 / ((-Real.log (1 - u) : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp hlog.inv_tendsto_atTop
      simpa [div_eq_mul_inv] using h1.const_mul (gaussCoeff A B C 0)
    refine ((h0.add key).congr' ?_).trans_eq (by rw [zero_add])
    filter_upwards [hlt, hpos] with u hu hl
    have hl' : ((-Real.log (1 - u) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have hterm : ∀ n : ℕ, ((u ^ (n + 1) / (n + 1) / -Real.log (1 - u) : ℝ) : ℂ) * ((n + 1) *
        ((ascPochhammer ℂ (n + 1)).eval A * (ascPochhammer ℂ (n + 1)).eval B / ((ascPochhammer ℂ (n + 1)).eval C * (n + 1).factorial))) =
        gaussCoeff A B C (n + 1) * (u : ℂ) ^ (n + 1) / ((-Real.log (1 - u) : ℝ) : ℂ) := fun n => by
      have h3 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      rw [gaussCoeff, Complex.ofReal_div]
      push_cast
      field_simp
    have hs : Summable fun n : ℕ => gaussCoeff A B C (n + 1) * (u : ℂ) ^ (n + 1) := by
      obtain ⟨M, hM⟩ := (Series.tendsto_quotient_log h hC).norm.bddAbove_range
      refine Summable.of_norm_bounded (g := fun n => M * u ^ (n + 1)) ?_ fun n => ?_
      · exact ((summable_geometric_of_lt_one hu.1.le hu.2).comp_injective (add_left_injective 1)).mul_left M
      · have h1 : ‖(n + 1 : ℂ) * gaussCoeff A B C (n + 1)‖ ≤ M := by
          rw [gaussCoeff]
          exact hM (Set.mem_range_self n)
        rw [norm_mul] at h1
        have h2 : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
          rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg (by positivity)]
          linarith [n.cast_nonneg (α := ℝ)]
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg hu.1.le]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu.1.le _)
        exact (le_mul_of_one_le_left (norm_nonneg _) h2).trans h1
    have hs' : Summable fun n : ℕ => gaussCoeff A B C n * (u : ℂ) ^ n :=
      (summable_nat_add_iff (f := fun n : ℕ => gaussCoeff A B C n * (u : ℂ) ^ n) 1).1 hs
    rw [tsum_congr hterm, tsum_div_const, ← add_div, hs'.tsum_eq_zero_add, pow_zero, mul_one]
  · filter_upwards [hlt, hpos] with u hu hl n
    have := hu.1.le
    positivity
  · filter_upwards [hlt, hpos] with u hu hl
    have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hu.1]; exact hu.2)).div_const (-Real.log (1 - u))
    rwa [div_self hl.ne'] at h1
  · intro n
    have h1 := ((hu.pow (n + 1)).div_const (n + 1 : ℝ)).mul hlog.inv_tendsto_atTop
    simpa [div_eq_mul_inv] using h1

/-- `e^{-v} v^{C-A} ₁F₁(A; C; v) → Γ(C) / Γ(A)` as `v → ∞`. -/
theorem kummer_growth {A C : ℂ} (hC : ∀ n : ℕ, C ≠ -n) :
    Tendsto (fun v : ℝ => ((Real.exp (-v) : ℝ) : ℂ) * (v : ℂ) ^ (C - A) * ∑' n, kummerCoeff A C n * (v : ℂ) ^ n) atTop
      (𝓝 (Gamma C / Gamma A)) := by
  simpa only [kummerCoeff] using Series.kummer_tendsto (A := A) hC

end PhaseRule
