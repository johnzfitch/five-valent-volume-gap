/-
The outer part of a tail, 13: the symbol `μ(z) = (√z/(√z + iδ))³`, which is the conjugate of the symbol of the flattening operator on `x > 0`, `z = x² - w² > 0`,
and its smooth cut-offs, with bounds that do not depend on the cut-off.
-/
import HalfStrip.FreeTailOuterSlice

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable def mu (δ z : ℝ) : ℂ := ((√z : ℝ) / ((√z : ℝ) + Complex.I * δ)) ^ 3

/-- The cut-off: `0` for `z ≤ 1/n` and for `z ≥ 2n`, `1` for `2/n ≤ z ≤ n`. -/
noncomputable def chi (n z : ℝ) : ℝ := Real.smoothTransition (n * z - 1) * (1 - Real.smoothTransition (z / n - 1))

noncomputable def muc (δ n z : ℝ) : ℂ := mu δ z * chi n z

noncomputable def mu' (δ z : ℝ) : ℂ := 3 * ((√z : ℝ) / ((√z : ℝ) + Complex.I * δ)) ^ 2 * (Complex.I * δ / ((√z : ℝ) + Complex.I * δ) ^ 2 * (1 / (2 * √z) : ℝ))

noncomputable def chi' (n z : ℝ) : ℝ := deriv Real.smoothTransition (n * z - 1) * n * (1 - Real.smoothTransition (z / n - 1)) +
  Real.smoothTransition (n * z - 1) * -(deriv Real.smoothTransition (z / n - 1) * (1 / n))

noncomputable def muc' (δ n z : ℝ) : ℂ := mu' δ z * chi n z + mu δ z * chi' n z

theorem den_ne {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : (t : ℂ) + Complex.I * δ ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; exact hδ.ne' this

theorem norm_den {δ : ℝ} (z : ℝ) (hz : 0 ≤ z) : ‖((√z : ℝ) : ℂ) + Complex.I * δ‖ = √(z + δ ^ 2) := by
  rw [mul_comm, Complex.norm_add_mul_I, Real.sq_sqrt hz]

theorem hasDerivAt_mu {δ z : ℝ} (hδ : 0 < δ) (hz : 0 < z) : HasDerivAt (mu δ) (mu' δ z) z := by
  have h1 : HasDerivAt (fun z => ((√z : ℝ) : ℂ)) ((1 / (2 * √z) : ℝ) : ℂ) z := (Real.hasDerivAt_sqrt hz.ne').ofReal_comp
  have h2 := den_ne hδ (√z)
  refine ((h1.div (h1.add_const (Complex.I * δ)) h2).pow 3).congr_deriv ?_
  have h3 : ((√z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hz).ne'
  rw [mu']; simp only [Pi.div_apply]; push_cast; field_simp; norm_num

theorem hasDerivAt_chi (n z : ℝ) : HasDerivAt (chi n) (chi' n z) z := by
  have hd := fun x => (Real.smoothTransition.contDiff (n := ⊤).differentiable (by simp) x).hasDerivAt
  have h1 : HasDerivAt (fun z => n * z - 1) n z := by simpa using ((hasDerivAt_id z).const_mul n).sub_const 1
  have h2 : HasDerivAt (fun z => z / n - 1) (1 / n) z := by simpa using ((hasDerivAt_id z).div_const n).sub_const 1
  exact ((hd _).comp z h1).mul (((hd _).comp z h2).const_sub 1)

theorem hasDerivAt_muc {δ z : ℝ} (hδ : 0 < δ) (n : ℝ) (hz : 0 < z) : HasDerivAt (muc δ n) (muc' δ n z) z :=
  (hasDerivAt_mu hδ hz).mul (hasDerivAt_chi n z).ofReal_comp

theorem chi_mem (n z : ℝ) : chi n z ∈ Icc (0 : ℝ) 1 := by
  have h1 := Real.smoothTransition.nonneg (n * z - 1)
  have h2 := Real.smoothTransition.le_one (n * z - 1)
  have h3 := Real.smoothTransition.nonneg (z / n - 1)
  have h4 := Real.smoothTransition.le_one (z / n - 1)
  exact ⟨mul_nonneg h1 (by linarith), (mul_le_mul h2 (by linarith : _ ≤ (1 : ℝ)) (by linarith) zero_le_one).trans (by norm_num)⟩

theorem chi_zero {n : ℝ} (hn : 0 < n) {z : ℝ} (hz : z ∉ Icc (1 / n) (2 * n)) : chi n z = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hz
  rcases hz with hz | hz
  · rw [chi, Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [lt_div_iff₀ hn] at hz; linarith
  · rw [chi, Real.smoothTransition.one_of_one_le (x := z / n - 1)]
    · simp
    · have : 2 ≤ z / n := by rw [le_div_iff₀ hn]; exact hz.le
      linarith

theorem muc_zero {δ n : ℝ} (hn : 0 < n) : ∀ z, z ∉ Icc (1 / n) (2 * n) → muc δ n z = 0 := fun z hz => by rw [muc, chi_zero hn hz]; simp

theorem contDiffAt_mu {δ z : ℝ} (hδ : 0 < δ) (hz : 0 < z) : ContDiffAt ℝ ∞ (mu δ) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℝ => ((√z : ℝ) : ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_id.sqrt hz.ne')
  have h2 : ContDiffAt ℝ ∞ (fun z : ℝ => ((√z : ℝ) : ℂ) + Complex.I * δ) z := h1.add contDiffAt_const
  unfold mu; simp only [div_eq_mul_inv]
  exact (h1.mul (h2.inv (den_ne hδ _))).pow 3

theorem contDiff_chi (n : ℝ) : ContDiff ℝ ∞ (chi n) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const n).sub contDiff_const)))

/-- A function which is smooth for `z > 0` and vanishes for `z ∉ [η, N]` is smooth. -/
theorem contDiff_of_pos {F : ℝ → ℂ} {η N : ℝ} (hη : 0 < η) (h0 : ∀ z, z ∉ Icc η N → F z = 0) (h1 : ∀ z, 0 < z → ContDiffAt ℝ ∞ F z) : ContDiff ℝ ∞ F :=
  contDiff_iff_contDiffAt.mpr fun z => by
    rcases lt_or_ge z η with hz | hz
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hz] with x hx using h0 x fun hh => absurd hh.1 (not_le.mpr hx)
    · exact h1 z (hη.trans_le hz)

theorem contDiff_muc {δ n : ℝ} (hδ : 0 < δ) (hn : 0 < n) : ContDiff ℝ ∞ (muc δ n) :=
  contDiff_of_pos (by positivity) (muc_zero hn) fun _ hz => (contDiffAt_mu hδ hz).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiff_chi n).contDiffAt)

theorem smooth_deriv_bound : ∃ D, 0 ≤ D ∧ ∀ x, |deriv Real.smoothTransition x| ≤ D ∧ (x ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition x = 0) := by
  have hc : Continuous (deriv Real.smoothTransition) := (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  have h0 : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition x = 0 := by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq]; simp
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq]; simp
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|D|, abs_nonneg _, fun x => ⟨?_, h0 x⟩⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hD x hx).trans (le_abs_self _)
  · rw [h0 x hx, abs_zero]; positivity

theorem chi'_bound : ∃ D, 0 ≤ D ∧ ∀ n z, 0 < n → 0 < z → |chi' n z| ≤ D / z := by
  obtain ⟨D, hD, h⟩ := smooth_deriv_bound
  refine ⟨4 * D, by positivity, fun n z hn hz => ?_⟩
  have t1 : |deriv Real.smoothTransition (n * z - 1) * n| ≤ 2 * D / z := by
    rw [abs_mul, abs_of_pos hn]
    by_cases hx : n * z - 1 ∈ Icc (0 : ℝ) 1
    · rw [le_div_iff₀ hz]; nlinarith [(h (n * z - 1)).1, hx.2, abs_nonneg (deriv Real.smoothTransition (n * z - 1)), mul_pos hn hz]
    · rw [(h _).2 hx]; simp; positivity
  have t2 : |deriv Real.smoothTransition (z / n - 1) * (1 / n)| ≤ 2 * D / z := by
    rw [abs_mul, abs_of_pos (show 0 < 1 / n by positivity)]
    by_cases hx : z / n - 1 ∈ Icc (0 : ℝ) 1
    · have : z ≤ 2 * n := by have := hx.2; rw [sub_le_iff_le_add, div_le_iff₀ hn] at this; linarith
      rw [mul_one_div, div_le_div_iff₀ hn hz]; nlinarith [(h (z / n - 1)).1, abs_nonneg (deriv Real.smoothTransition (z / n - 1))]
    · rw [(h _).2 hx]; simp; positivity
  have h1 := Real.smoothTransition.nonneg (n * z - 1)
  have h2 := Real.smoothTransition.le_one (n * z - 1)
  have h3 := Real.smoothTransition.nonneg (z / n - 1)
  have h4 := Real.smoothTransition.le_one (z / n - 1)
  calc |chi' n z| ≤ 2 * D / z * 1 + 1 * (2 * D / z) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul t1 (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_neg]; exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) t2 (abs_nonneg _) zero_le_one
    _ = _ := by ring

/-- The uniform bounds. -/
theorem muc_bound (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ A, 0 ≤ A ∧ ∀ n, 0 < n → ∀ z, 0 < z → ‖muc δ n z‖ ≤ A ∧ ‖muc δ n z‖ * (1 + √(z + c ^ 2)) ≤ A * √z ^ 3 ∧
    ‖muc' δ n z‖ * (1 + √(z + c ^ 2)) ≤ A * √z := by
  obtain ⟨D, hD, hchi⟩ := chi'_bound
  set M := 1 / δ + 1 + |c| / δ with hM
  have hM0 : 0 < M := by positivity
  set A₀ := M / δ ^ 2 + 3 / 2 * (M / δ ^ 2) with hA₀
  have hA0 : 0 ≤ A₀ := by positivity
  have key : ∀ z, 0 < z → ‖mu δ z‖ ≤ 1 ∧ ‖mu δ z‖ * (1 + √(z + c ^ 2)) ≤ A₀ * √z ^ 3 ∧ ‖mu' δ z‖ * (1 + √(z + c ^ 2)) ≤ A₀ * √z := by
    intro z hz
    set t := √z
    set ρ := √(z + δ ^ 2) with hρ
    have t0 : 0 < t := Real.sqrt_pos.mpr hz
    have ρ0 : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
    have tρ : t ≤ ρ := Real.sqrt_le_sqrt (by nlinarith)
    have δρ : δ ≤ ρ := Real.le_sqrt_of_sq_le (by linarith)
    have ρ2 : ρ ^ 2 = z + δ ^ 2 := Real.sq_sqrt (by positivity)
    have hl : 1 + √(z + c ^ 2) ≤ M * ρ := by
      have h1 : √(z + c ^ 2) ≤ ρ + |c| := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have := sq_abs c; nlinarith [mul_nonneg ρ0.le (abs_nonneg c), sq_nonneg δ]
      have h2 : 1 ≤ 1 / δ * ρ := by rw [one_div, inv_mul_eq_div, one_le_div hδ]; exact δρ
      have h3 : |c| ≤ |c| / δ * ρ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; exact mul_le_mul_of_nonneg_left δρ (abs_nonneg c)
      rw [hM]; linarith
    have n1 : ‖mu δ z‖ = t ^ 3 / ρ ^ 3 := by
      rw [mu, norm_pow, norm_div, norm_den z hz.le, Complex.norm_real, Real.norm_of_nonneg t0.le, div_pow]
    have n2 : ‖mu' δ z‖ = 3 / 2 * (t * δ / ρ ^ 4) := by
      rw [mu', norm_mul, norm_mul, norm_mul, norm_pow, norm_div, norm_div, norm_pow, norm_den z hz.le, Complex.norm_real, Complex.norm_real, norm_mul,
        Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg t0.le, Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg (by positivity)]
      simp only [Complex.norm_ofNat]; field_simp
      change t * ρ ^ 4 = ρ ^ 4 * t; ring
    have hδρ2 : δ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hδ.le δρ 2
    refine ⟨?_, ?_, ?_⟩
    · rw [n1, div_le_one (by positivity)]; exact pow_le_pow_left₀ t0.le tρ 3
    · rw [n1]
      calc _ ≤ t ^ 3 / ρ ^ 3 * (M * ρ) := by gcongr
        _ = M / ρ ^ 2 * t ^ 3 := by field_simp
        _ ≤ M / δ ^ 2 * t ^ 3 := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hA₀]; linarith [show 0 ≤ 3 / 2 * (M / δ ^ 2) by positivity]) (by positivity)
    · rw [n2]
      calc _ ≤ 3 / 2 * (t * δ / ρ ^ 4) * (M * ρ) := by gcongr
        _ = 3 / 2 * (M / ρ ^ 2 * (δ / ρ)) * t := by field_simp
        _ ≤ 3 / 2 * (M / δ ^ 2 * 1) * t := by gcongr; rw [div_le_one ρ0]; exact δρ
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hA₀]; linarith [show 0 ≤ M / δ ^ 2 by positivity]) (by positivity)
  refine ⟨1 + A₀ + D * A₀, by positivity, fun n hn z hz => ?_⟩
  obtain ⟨k1, k2, k3⟩ := key z hz
  have t0 : 0 < √z := Real.sqrt_pos.mpr hz
  have hDA : 0 ≤ D * A₀ := by positivity
  have hle : ‖muc δ n z‖ ≤ ‖mu δ z‖ := by
    rw [muc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (chi_mem n z).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (chi_mem n z).2
  refine ⟨(hle.trans k1).trans (by linarith), ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans (k2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h1 : ‖muc' δ n z‖ ≤ ‖mu' δ z‖ + ‖mu δ z‖ * (D / z) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (chi_mem n z).1]
        exact mul_le_of_le_one_right (norm_nonneg _) (chi_mem n z).2
      · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_left (hchi n z hn hz) (norm_nonneg _)
    calc _ ≤ (‖mu' δ z‖ + ‖mu δ z‖ * (D / z)) * (1 + √(z + c ^ 2)) := by gcongr
      _ = ‖mu' δ z‖ * (1 + √(z + c ^ 2)) + ‖mu δ z‖ * (1 + √(z + c ^ 2)) * (D / z) := by ring
      _ ≤ A₀ * √z + A₀ * √z ^ 3 * (D / z) := by gcongr
      _ = (A₀ + D * A₀) * √z := by
          have : √z ^ 3 = z * √z := by rw [pow_succ, Real.sq_sqrt hz.le]
          rw [this]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) t0.le

end HalfStrip.FreeTail.Outer
