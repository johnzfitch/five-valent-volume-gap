/-
"Two Reflections at Fixed Common Spin", the low levels, part 14: the limit of a pairing of two families on one diagonal.
-/
import TwoReflections.LowMean

namespace TwoReflections.Low

open Finset Real Filter Topology MeasureTheory

variable {I : Type*} {U : Ultrafilter I} {S : ℕ} {M : I → ℝ}

/-- `u` has the limit `g` between the rows `M^η` and `M^(1-η)`. -/
def Lim (U : Ultrafilter I) (S : ℕ) (M : I → ℝ) (u : I → ℕ → ℝ) (g : ℝ → ℝ) : Prop := ∀ ε > 0, ∀ η > 0, ∀ᶠ i in U, ∀ k,
  η * log (M i) ≤ log (rk S k) → log (rk S k) ≤ (1 - η) * log (M i) → |u i k - g (log (rk S k) / log (M i))| ≤ ε

lemma Lim.mul {a b : I → ℕ → ℝ} {g h : ℝ → ℝ} (hM : Tendsto M U atTop) (ha : Lim U S M a g) (hb : Lim U S M b h) (hg : Continuous g) (hh : Continuous h) :
    Lim U S M (fun i k => a i k * b i k) fun t => g t * h t := fun ε hε η hη => by
  have hL : Tendsto (fun i => log (M i)) U atTop := tendsto_log_atTop.comp hM
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨H, hH⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hh.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨le_rfl, zero_le_one⟩)
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 ⟨le_rfl, zero_le_one⟩)
  set e := min 1 (ε / (G + H + 1)) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  have he1 : e * (G + H + 1) ≤ ε := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  filter_upwards [ha e he0 η hη, hb e he0 η hη, hL.eventually_gt_atTop 0] with i h1 h2 h3 k h4 h5
  have p1 := h1 k h4 h5
  have p2 := h2 k h4 h5
  set t := log (rk S k) / log (M i)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hη.le.trans ((le_div_iff₀ h3).2 h4), ((div_le_iff₀ h3).2 h5).trans (by linarith)⟩
  have q1 := hG t ht
  have q2 := hH t ht
  rw [Real.norm_eq_abs] at q1 q2
  have e1 : a i k * b i k - g t * h t = (a i k - g t) * (b i k - h t) + (a i k - g t) * h t + g t * (b i k - h t) := by ring
  rw [e1]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have m1 := mul_le_mul p1 (p2.trans (min_le_left _ _)) (abs_nonneg _) he0.le
  have m2 := mul_le_mul p1 q2 (abs_nonneg _) he0.le
  have m3 := mul_le_mul q1 p2 (abs_nonneg _) hG0
  linarith

/-- **The limit of a pairing.** -/
theorem pair_limit {a b : I → ℕ → ℝ} {g h : ℝ → ℝ} {K N : I → ℕ} (hM : Tendsto M U atTop) (hK : ∀ᶠ i in U, M i / 2 ≤ rk S (K i) ∧ rk S (K i) ≤ M i)
    (hKN : ∀ᶠ i in U, K i ≤ N i) {C B : ℝ} (ha1 : ∀ᶠ i in U, ∀ k < K i, |a i k| ≤ C) (hb1 : ∀ᶠ i in U, ∀ k < K i, |b i k| ≤ C) (ha : Lim U S M a g) (hb : Lim U S M b h)
    (hg : Continuous g) (hh : Continuous h) (ha2 : ∀ᶠ i in U, ∑ k ∈ Ico (K i) (N i), a i k ^ 2 / rk S k ≤ B) (hb2 : ∀ᶠ i in U, ∑ k ∈ Ico (K i) (N i), b i k ^ 2 / rk S k ≤ B) :
    Tendsto (fun i => ∑ k ∈ range (N i), a i k * b i k / (rk S k * log (M i))) U (𝓝 (∫ t in (0 : ℝ)..1, g t * h t)) := by
  have hL : Tendsto (fun i => log (M i)) U atTop := tendsto_log_atTop.comp hM
  have h1 := mean hM hK (C := C * C) (u := fun i k => a i k * b i k) (by
    filter_upwards [ha1, hb1] with i h2 h3 k hk
    rw [abs_mul]; exact mul_le_mul (h2 k hk) (h3 k hk) (abs_nonneg _) ((abs_nonneg _).trans (h2 k hk))) (hg.mul hh) (ha.mul hM hb hg hh)
  have h2 : Tendsto (fun i => ∑ k ∈ Ico (K i) (N i), a i k * b i k / (rk S k * log (M i))) U (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hL : Tendsto (fun i => B / log (M i)) U (𝓝 0))
    filter_upwards [ha2, hb2, hL.eventually_gt_atTop 0] with i h3 h4 h5
    rw [Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h6 : ∀ k ∈ Ico (K i) (N i), |a i k * b i k / (rk S k * log (M i))| ≤ (a i k ^ 2 / rk S k + b i k ^ 2 / rk S k) / 2 / log (M i) := fun k _ => by
      have hr := rk_pos S k
      rw [abs_div, abs_of_pos (mul_pos hr h5), ← div_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ h5.le
      rw [div_right_comm]
      refine div_le_div_of_nonneg_right ?_ hr.le
      rw [abs_mul, ← sq_abs (a i k), ← sq_abs (b i k)]
      nlinarith [sq_nonneg (|a i k| - |b i k|)]
    refine (sum_le_sum h6).trans ?_
    rw [← sum_div, ← sum_div, sum_add_distrib]
    exact div_le_div_of_nonneg_right (by linarith) h5.le
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hKN] with i h4
  exact sum_range_add_sum_Ico _ h4

end TwoReflections.Low
