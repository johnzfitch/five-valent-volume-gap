/-
Tools for the connection coefficients in `PhaseRule/Series.lean`: the growth of the Pochhammer symbols, from the limit formula for `Γ`, and an
Abelian (Toeplitz) lemma for averages with positive weights.
-/
import Mathlib

namespace PhaseRule.Series

open Complex Filter Topology

/-- The scaled Pochhammer symbol `(s)_{n+1} / (n^s n!)`. -/
noncomputable def scaled (s : ℂ) (n : ℕ) : ℂ := (ascPochhammer ℂ (n + 1)).eval s / ((n : ℂ) ^ s * n.factorial)

lemma ascPochhammer_eval_eq_prod (s : ℂ) (n : ℕ) : (ascPochhammer ℂ n).eval s = ∏ j ∈ Finset.range n, (s + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

lemma ascPochhammer_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (n : ℕ) : (ascPochhammer ℂ n).eval s ≠ 0 := by
  rw [ascPochhammer_eval_eq_prod]
  exact Finset.prod_ne_zero_iff.2 fun j _ h => hs j (eq_neg_of_add_eq_zero_left h)

/-- `(s)_{n+1} / (n^s n!) → 1 / Γ(s)` for every `s`. -/
lemma tendsto_scaled (s : ℂ) : Tendsto (scaled s) atTop (𝓝 (Gamma s)⁻¹) := by
  by_cases hs : ∀ n : ℕ, s ≠ -n
  · refine ((GammaSeq_tendsto_Gamma s).inv₀ (Gamma_ne_zero hs)).congr fun n => ?_
    rw [GammaSeq, scaled, ascPochhammer_eval_eq_prod, inv_div]
  · push Not at hs
    obtain ⟨k, hk⟩ := hs
    rw [hk, Gamma_neg_nat_eq_zero, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [scaled, ascPochhammer_eval_eq_prod, Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) (by simp), zero_div]

lemma eval_eq_scaled (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    (ascPochhammer ℂ (n + 1)).eval s = scaled s n * ((n : ℂ) ^ s * n.factorial) := by
  have h1 : (n : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff, hn]
  have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [scaled, div_mul_cancel₀ _ (mul_ne_zero h1 h2)]

/-- Averages with positive weights of total mass one, whose mass moves to infinity, of a convergent sequence. -/
lemma toeplitz {ι : Type*} {l : Filter ι} {p : ι → ℕ → ℝ} {f : ℕ → ℂ} {K : ℂ} (h0 : ∀ᶠ x in l, ∀ n, 0 ≤ p x n)
    (h1 : ∀ᶠ x in l, HasSum (p x) 1) (hp : ∀ n, Tendsto (fun x => p x n) l (𝓝 0)) (hf : Tendsto f atTop (𝓝 K)) :
    Tendsto (fun x => ∑' n, (p x n : ℂ) * f n) l (𝓝 K) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hf (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ : ∃ B, ∀ n, ‖f n - K‖ ≤ B := by
    obtain ⟨B, hB⟩ := (hf.sub_const K).norm.bddAbove_range
    exact ⟨B, fun n => hB ⟨n, rfl⟩⟩
  have hfin : Tendsto (fun x => ∑ n ∈ Finset.range N, p x n * B) l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range N) fun n _ => (hp n).mul_const B
  filter_upwards [h0, h1, hfin.eventually (gt_mem_nhds (half_pos hε))] with x hx0 hx1 hx2
  have hs : Summable fun n => (p x n : ℂ) * (f n - K) :=
    Summable.of_norm_bounded (hx1.summable.mul_right B) fun n => by
      rw [norm_mul, Complex.norm_of_nonneg (hx0 n)]; exact mul_le_mul_of_nonneg_left (hB n) (hx0 n)
  have hK : HasSum (fun n => (p x n : ℂ) * K) K := by simpa using (Complex.hasSum_ofReal.2 hx1).mul_right K
  have hsum : ∑' n, (p x n : ℂ) * f n = ∑' n, (p x n : ℂ) * (f n - K) + K := by
    have := (hs.hasSum.add hK).tsum_eq
    rw [← this]
    exact tsum_congr fun n => by ring
  have hind : HasSum (fun n => if n ∈ Finset.range N then p x n * B else 0) (∑ n ∈ Finset.range N, p x n * B) := by
    convert hasSum_sum_of_ne_finset_zero (f := fun n => if n ∈ Finset.range N then p x n * B else 0) (s := Finset.range N)
      (fun n hn => ite_eq_right hn) using 1
    · exact Finset.sum_congr rfl fun n hn => (ite_eq_left hn).symm
    · infer_instance
  have hb := tsum_of_norm_bounded (hind.add (hx1.mul_right (ε / 2))) (f := fun n => (p x n : ℂ) * (f n - K)) fun n => by
    rw [norm_mul, Complex.norm_of_nonneg (hx0 n)]
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left (hB n) (hx0 n)
      have := mul_nonneg (hx0 n) (half_pos hε).le
      linarith
    · have h3 := (hN n (by simpa using h)).le
      rw [dist_eq_norm] at h3
      have := mul_le_mul_of_nonneg_left h3 (hx0 n)
      linarith
  rw [hsum, dist_eq_norm, add_sub_cancel_right]
  linarith

end PhaseRule.Series
