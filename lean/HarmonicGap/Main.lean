/-
"Harmonic Numbers in the Five-Spin Gap" (`uniform_gap/growth/strip/harmonic.tex`): Theorem 1.1, from the phase rule.
-/
import ThreeHarmonic.Main
import HalfStrip.Main
import HarmonicGap.MainLength

namespace HarmonicGap

open HalfStrip FreeEnd Filter Topology

/-! ### FROZEN statements -/

/-- **Theorem 1.1**: `L² (σ^(k)(c) - σ^(0)(c)) → (π / 2) H_k`, where `σ^(k)` is the first singular value for `λ = 2k + 1`. -/
theorem harmonic_difference (k : ℕ) :
    Tendsto (fun c => len c ^ 2 * (familySigma (2 * k + 1) c 0 - familySigma 1 c 0)) (𝓝[>] 0) (𝓝 (Real.pi / 2 * (harmonic k : ℝ))) := by
  have h := (MainLength.nat_length k).second.sub MainLength.one_length.second
  rw [show -(Real.pi / 2 * (PhaseRule.IntegralSorted.base - harmonic k)) - -(Real.pi / 2 * PhaseRule.IntegralSorted.base) =
    Real.pi / 2 * (harmonic k : ℝ) by ring] at h
  exact h.congr fun c => by ring

/-- For finitely many shifts the first singular values increase with `k` for all small `c`. -/
theorem gaps_increasing (N : ℕ) : ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, ∀ k < N, familySigma (2 * k + 1) c 0 < familySigma (2 * (k + 1 : ℕ) + 1) c 0 := by
  refine PhaseRule.Rule.exists_Ioo ((Filter.eventually_all_finite (Set.finite_Iio N)).2 fun k _ => ?_)
  refine (MainLength.nat_length k).lt (MainLength.nat_length (k + 1)) ?_
  rw [harmonic_succ]
  push_cast
  have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- For a negative odd shift the quotient with the level for `k = 0` tends to two. -/
theorem negative_ratio {lam : ℤ} (hl : Odd lam) (h0 : lam < 0) :
    Tendsto (fun c => familySigma lam c 0 / familySigma 1 c 0) (𝓝[>] 0) (𝓝 2) := by
  have h := MainLength.family_length hl
  rw [ite_eq_right (by omega)] at h
  have h1 := h.limit.div MainLength.one_length.limit (by positivity)
  rw [show Real.pi / (Real.pi / 2) = 2 by field_simp] at h1
  refine h1.congr' ?_
  filter_upwards [PhaseRule.Rule.len_atTop.eventually_gt_atTop 0] with c hc
  exact mul_div_mul_left _ _ hc.ne'

/-- The effective length `π / (2 σ^(k)) - L` tends to `4 - 5 log 2 - γ - H_k`. -/
theorem effective_length (k : ℕ) : Tendsto (fun c => Real.pi / (2 * familySigma (2 * k + 1) c 0) - len c) (𝓝[>] 0)
    (𝓝 (4 - 5 * Real.log 2 - Real.eulerMascheroniConstant - (harmonic k : ℝ))) := by
  have h := (MainLength.nat_length k).2
  rw [PhaseRule.IntegralSorted.base] at h
  exact h.congr fun c => by rw [div_div]

end HarmonicGap
