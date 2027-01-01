/-
The Poisson weights `e^{-v} v^n / n!` for `v → ∞`: moments, a bound for the powers of `(n + 1) / v` of either sign, and the concentration
at `n ≈ v` in the form that the Kummer series needs.
-/
import Mathlib

namespace PhaseRule.Series

open Filter Topology

/-- The Poisson weight. -/
noncomputable def poi (v : ℝ) (n : ℕ) : ℝ := Real.exp (-v) * (v ^ n / n.factorial)

lemma poi_nonneg {v : ℝ} (hv : 0 ≤ v) (n : ℕ) : 0 ≤ poi v n := by unfold poi; positivity

lemma hasSum_exp_real (v : ℝ) : HasSum (fun n : ℕ => v ^ n / n.factorial) (Real.exp v) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp v

lemma hasSum_poi (v : ℝ) : HasSum (poi v) 1 := by
  have := (hasSum_exp_real v).mul_left (Real.exp (-v))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this

lemma poi_succ (v : ℝ) (n : ℕ) : poi v (n + 1) * (n + 1) = v * poi v n := by
  have h : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [poi, poi, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma hasSum_poi_mean (v : ℝ) : HasSum (fun n => poi v n * n) v := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [poi_succ] using (hasSum_poi v).mul_left v

lemma hasSum_poi_two (v : ℝ) : HasSum (fun n => poi v n * (n * (n - 1))) (v ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  have h : ∀ n : ℕ, poi v (n + 1) * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) = v * (poi v n * n) := fun n => by
    rw [← mul_assoc v, ← poi_succ]
    push_cast
    ring
  simp only [h]
  simpa [sq] using (hasSum_poi_mean v).mul_left v

/-- The variance. -/
lemma hasSum_poi_var (v : ℝ) : HasSum (fun n => poi v n * (n - v) ^ 2) v := by
  convert ((hasSum_poi_two v).add ((hasSum_poi_mean v).mul_left (1 - 2 * v))).add ((hasSum_poi v).mul_left (v ^ 2)) using 1
  · ext n; ring
  · ring

lemma hasSum_poi_exp (v t : ℝ) : HasSum (fun n : ℕ => poi v n * Real.exp (n * t)) (Real.exp (v * (Real.exp t - 1))) := by
  convert (hasSum_exp_real (v * Real.exp t)).mul_left (Real.exp (-v)) using 1
  · ext n
    rw [poi, mul_pow, Real.exp_nat_mul]
    ring
  · rw [← Real.exp_add]
    ring_nf

/-- The dominating function of the powers of `(n + 1) / v`. -/
noncomputable def dom (k : ℕ) (v : ℝ) (n : ℕ) : ℝ := 1 + ((n + 1) / v) ^ k + (v / (n + 1)) ^ k

lemma pow_pos_le {k n : ℕ} {v : ℝ} (hv : 1 ≤ v) : ((n + 1) / v) ^ k ≤ k.factorial * Real.exp 1 * Real.exp (n * (1 / v)) := by
  have hv0 : 0 < v := by linarith
  have h1 : ((n + 1) / v) ^ k / k.factorial ≤ Real.exp ((n + 1) / v) := Real.pow_div_factorial_le_exp _ (by positivity) k
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : Real.exp ((n + 1) / v) ≤ Real.exp 1 * Real.exp (n * (1 / v)) := by
    rw [← Real.exp_add, Real.exp_le_exp, add_div, add_comm, mul_one_div]
    have : 1 / v ≤ 1 := by rw [div_le_one hv0]; exact hv
    linarith
  calc _ ≤ _ := h1
    _ ≤ (Real.exp 1 * Real.exp (n * (1 / v))) * k.factorial := by gcongr
    _ = _ := by ring

lemma poi_pow_neg_le {k n : ℕ} {v : ℝ} (hk : 1 ≤ k) (hv : 1 ≤ v) : poi v n * (v / (n + 1)) ^ k ≤ (k : ℝ) ^ k * poi v (n + k) := by
  have hv0 : 0 < v := by linarith
  have h1 : (n + k).factorial ≤ n.factorial * (k * (n + 1)) ^ k := by
    rw [← Nat.factorial_mul_ascFactorial]
    refine Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add n k).trans (Nat.pow_le_pow_left ?_ k))
    nlinarith
  have h2 : ((n + k).factorial : ℝ) ≤ n.factorial * (k * (n + 1)) ^ k := by exact_mod_cast h1
  have h3 : (1 : ℝ) / (n.factorial * (n + 1) ^ k) ≤ k ^ k / (n + k).factorial := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc _ ≤ _ := h2
      _ = _ := by rw [mul_pow]; ring
  calc poi v n * (v / (n + 1)) ^ k = Real.exp (-v) * v ^ (n + k) * (1 / (n.factorial * (n + 1) ^ k)) := by
        rw [poi, div_pow, pow_add]; field_simp
    _ ≤ Real.exp (-v) * v ^ (n + k) * (k ^ k / (n + k).factorial) := by gcongr
    _ = _ := by rw [poi]; ring

/-- The averages of the dominating function are bounded for `v ≥ 1`. -/
lemma dom_bound {k : ℕ} (hk : 1 ≤ k) : ∃ B > 0, ∀ v ≥ 1, Summable (fun n => poi v n * dom k v n) ∧ ∑' n, poi v n * dom k v n ≤ B := by
  refine ⟨1 + k.factorial * Real.exp 1 * Real.exp 2 + (k : ℝ) ^ k, by positivity, fun v hv => ?_⟩
  have hv0 : 0 < v := by linarith
  have hp := hasSum_poi v
  have hsh : Summable fun n => poi v (n + k) := (summable_nat_add_iff k).2 hp.summable
  have hsh1 : ∑' n, poi v (n + k) ≤ 1 := by
    have := hp.summable.sum_add_tsum_nat_add k
    have h2 := Finset.sum_nonneg fun n (_ : n ∈ Finset.range k) => poi_nonneg hv0.le n
    rw [hp.tsum_eq] at this
    linarith
  have hmaj := (hp.add ((hasSum_poi_exp v (1 / v)).mul_left (k.factorial * Real.exp 1))).add (hsh.hasSum.mul_left ((k : ℝ) ^ k))
  have hle : ∀ n, poi v n * dom k v n ≤
      poi v n + k.factorial * Real.exp 1 * (poi v n * Real.exp (n * (1 / v))) + (k : ℝ) ^ k * poi v (n + k) := fun n => by
    have h1 := mul_le_mul_of_nonneg_left (pow_pos_le (k := k) (n := n) hv) (poi_nonneg hv0.le n)
    have h2 := poi_pow_neg_le (n := n) hk hv
    rw [dom]
    linarith
  have hnn : ∀ n, 0 ≤ poi v n * dom k v n := fun n => mul_nonneg (poi_nonneg hv0.le n) (by unfold dom; positivity)
  have hs := Summable.of_nonneg_of_le hnn hle hmaj.summable
  refine ⟨hs, (hs.tsum_le_tsum hle hmaj.summable).trans ?_⟩
  rw [hmaj.tsum_eq]
  have h3 : v * (Real.exp (1 / v) - 1) ≤ 2 := by
    have h4 := Real.abs_exp_sub_one_le (x := 1 / v) (by rw [abs_of_pos (by positivity), div_le_one hv0]; exact hv)
    rw [abs_of_pos (by positivity : 0 < 1 / v)] at h4
    calc _ ≤ v * (2 * (1 / v)) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h4) hv0.le
      _ = 2 := by field_simp
  have h5 := Real.exp_le_exp.2 h3
  have h6 : (k : ℝ) ^ k * ∑' n, poi v (n + k) ≤ (k : ℝ) ^ k := mul_le_of_le_one_right (by positivity) hsh1
  gcongr

/-- Concentration: a function that is small for `n ≈ v` and at most a power of `n / v` elsewhere has a small average. -/
lemma tendsto_poi_average {g : ℝ → ℕ → ℂ} {k : ℕ} {M : ℝ} (hk : 1 ≤ k) (hM : 0 ≤ M)
    (hbd : ∀ᶠ v in atTop, ∀ n, ‖g v n‖ ^ 2 ≤ M * dom k v n)
    (hloc : ∀ δ > 0, ∃ η > 0, ∀ᶠ v : ℝ in atTop, ∀ n : ℕ, |n - v| ≤ η * v → ‖g v n‖ ≤ δ) :
    (∀ᶠ v in atTop, Summable fun n => (poi v n : ℂ) * g v n) ∧ Tendsto (fun v => ∑' n, (poi v n : ℂ) * g v n) atTop (𝓝 0) := by
  obtain ⟨B, hB, hdom⟩ := dom_bound hk
  constructor
  · filter_upwards [hbd, eventually_ge_atTop 1] with v h1 hv
    have hv0 : 0 < v := by linarith
    refine Summable.of_norm_bounded ((hasSum_poi v).summable.add ((hdom v hv).1.mul_left M)) fun n => ?_
    have hp := poi_nonneg hv0.le n
    rw [norm_mul, Complex.norm_of_nonneg hp]
    have h2 : ‖g v n‖ ≤ 1 + M * dom k v n := by nlinarith [h1 n, sq_nonneg (‖g v n‖ - 1), sq_nonneg ‖g v n‖]
    nlinarith [mul_le_mul_of_nonneg_left h2 hp]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hη'⟩ := hloc (ε / 4) (by positivity)
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ > 0, θ * M * B ≤ ε / 4 :=
    ⟨ε / 4 / (M * B + 1), by positivity, by
      rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hM hB.le]⟩
  have hlim : Tendsto (fun v : ℝ => 1 / (4 * θ * η ^ 2) * v⁻¹) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.const_mul (1 / (4 * θ * η ^ 2))
    rwa [mul_zero] at this
  filter_upwards [hbd, hη', eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with v h1 h2 hv h3
  have hv0 : 0 < v := by linarith
  have hsum := (((hasSum_poi v).mul_left (ε / 4)).add ((hdom v hv).1.hasSum.mul_left (θ * M))).add
    ((hasSum_poi_var v).mul_left (1 / (4 * θ * η ^ 2) * (v⁻¹) ^ 2))
  have hb := tsum_of_norm_bounded hsum (f := fun n => (poi v n : ℂ) * g v n) fun n => by
    have hp := poi_nonneg hv0.le n
    rw [norm_mul, Complex.norm_of_nonneg hp]
    have hd : 0 ≤ dom k v n := by unfold dom; positivity
    have h4 : ‖g v n‖ ≤ ε / 4 + θ * M * dom k v n + 1 / (4 * θ * η ^ 2) * (v⁻¹) ^ 2 * (n - v) ^ 2 := by
      by_cases hn : |n - v| ≤ η * v
      · have := h2 n hn
        have : 0 ≤ θ * M * dom k v n := by positivity
        have : 0 ≤ 1 / (4 * θ * η ^ 2) * (v⁻¹) ^ 2 * (n - v) ^ 2 := by positivity
        linarith
      · push Not at hn
        have h5 : (η * v) ^ 2 ≤ (n - v) ^ 2 := by
          rw [← sq_abs (n - v)]
          exact pow_le_pow_left₀ (by positivity) hn.le 2
        have h6 : 1 / (4 * θ) ≤ 1 / (4 * θ * η ^ 2) * (v⁻¹) ^ 2 * (n - v) ^ 2 :=
          calc 1 / (4 * θ) = 1 / (4 * θ * η ^ 2) * (v⁻¹) ^ 2 * (η * v) ^ 2 := by field_simp
            _ ≤ _ := by gcongr
        have h7 : ‖g v n‖ ≤ θ * ‖g v n‖ ^ 2 + 1 / (4 * θ) := by
          have : θ * ‖g v n‖ ^ 2 + 1 / (4 * θ) - ‖g v n‖ = (2 * θ * ‖g v n‖ - 1) ^ 2 / (4 * θ) := by field_simp; ring
          have : 0 ≤ (2 * θ * ‖g v n‖ - 1) ^ 2 / (4 * θ) := by positivity
          linarith
        have h8 := mul_le_mul_of_nonneg_left (h1 n) hθ.le
        linarith
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h4 hp
      _ = _ := by ring
  rw [dist_zero_right]
  refine hb.trans_lt ?_
  have h9 : 1 / (4 * θ * η ^ 2) * (v⁻¹) ^ 2 * v = 1 / (4 * θ * η ^ 2) * v⁻¹ := by field_simp
  have h10 := mul_le_mul_of_nonneg_left (hdom v hv).2 (mul_nonneg hθ.le hM)
  rw [h9]
  linarith

end PhaseRule.Series
