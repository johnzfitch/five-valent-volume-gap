/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.2: sums over the labels with the weight `1 / (1 + i)` are integrals in `log (1 + i) / L` (`sum_int`), and the overlap of two
directions changes little under small errors (`ang_near`).
-/
import PairingMeasurements.SpecLower

namespace PairingMeasurements.Spec

open Finset

/-- **Sums and integrals.** -/
theorem sum_int {f : ℝ → ℂ} {K M c L : ℝ} {n : ℕ} (hf : Continuous f) (hM : ∀ u, ‖f u‖ ≤ M) (hK : ∀ u v, ‖f u - f v‖ ≤ K * |u - v|) (hK0 : 0 ≤ K) (hL : 1 ≤ L) (hn : 1 ≤ n) (hLn : |L - Real.log n| ≤ c) :
    ‖∑ i ∈ range n, (((1 + (i : ℝ))⁻¹ : ℝ) : ℂ) * f (Real.log (1 + i) / L) - L * ∫ u in (0 : ℝ)..1, f u‖ ≤ 2 * (M + K) + (c + 1) * M := by
  have hL0 : 0 < L := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, x = fun i : ℕ => Real.log (1 + (i : ℝ)) / L := ⟨_, rfl⟩
  have hint : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b := fun a b => hf.intervalIntegrable a b
  have x0 : x 0 = 0 := by rw [hx]; simp
  have step : ∀ i ∈ range n, ‖(((1 + (i : ℝ))⁻¹ : ℝ) : ℂ) * f (x i) - L * ∫ u in (x i)..(x (i + 1)), f u‖ ≤ (M + K) * (1 / ((i : ℝ) + 1) ^ 2) := fun i _ => by
    have hi : (0 : ℝ) < 1 + i := by positivity
    obtain ⟨a, ha⟩ : ∃ a, a = (1 + (i : ℝ))⁻¹ := ⟨_, rfl⟩
    have ha0 : 0 < a := by rw [ha]; positivity
    have ha1 : a ≤ 1 := by rw [ha]; exact inv_le_one_of_one_le₀ (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.log (1 + a) := ⟨_, rfl⟩
    have d1 : δ ≤ a := by rw [hδ]; linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + a by linarith)]
    have d2 : a - a ^ 2 ≤ δ := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + a by linarith)
      have h2 : a - a ^ 2 ≤ 1 - (1 + a)⁻¹ := by
        have h3 : 1 - (1 + a)⁻¹ = a / (1 + a) := by field_simp; ring
        rw [h3, le_div_iff₀ (by linarith)]
        nlinarith [pow_pos ha0 3]
      rw [hδ]; linarith
    have d0 : 0 ≤ δ := by nlinarith
    have hdx : x (i + 1) - x i = δ / L := by
      rw [hx, hδ]
      change Real.log (1 + ((i + 1 : ℕ) : ℝ)) / L - Real.log (1 + i) / L = _
      rw [← sub_div, ← Real.log_div (by positivity) hi.ne']
      congr 2
      rw [ha]; push_cast; field_simp; ring
    have h1 : ‖(∫ u in (x i)..(x (i + 1)), f u) - ((δ / L : ℝ) : ℂ) * f (x i)‖ ≤ K * (δ / L) * (δ / L) := by
      have e : (∫ u in (x i)..(x (i + 1)), f u) - ((δ / L : ℝ) : ℂ) * f (x i) = ∫ u in (x i)..(x (i + 1)), (f u - f (x i)) := by
        rw [intervalIntegral.integral_sub (hint _ _) intervalIntegrable_const, intervalIntegral.integral_const, hdx, Complex.real_smul]
      rw [e]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * (δ / L)) fun u hu => ?_).trans (by rw [hdx, abs_of_nonneg (by positivity)])
      rw [Set.uIoc_of_le (by have : 0 ≤ δ / L := by positivity
                             linarith)] at hu
      refine (hK _ _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.2]
    have e2 : ((a : ℝ) : ℂ) * f (x i) - L * ∫ u in (x i)..(x (i + 1)), f u = ((a - δ : ℝ) : ℂ) * f (x i) - L * ((∫ u in (x i)..(x (i + 1)), f u) - ((δ / L : ℝ) : ℂ) * f (x i)) := by
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
      push_cast; field_simp; ring
    rw [← ha, e2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hL0.le]
    have h2 : (a - δ) * ‖f (x i)‖ ≤ a ^ 2 * M := mul_le_mul (by linarith) (hM _) (norm_nonneg _) (sq_nonneg _)
    have h3 : L * ‖(∫ u in (x i)..(x (i + 1)), f u) - ((δ / L : ℝ) : ℂ) * f (x i)‖ ≤ K * a ^ 2 := by
      refine (mul_le_mul_of_nonneg_left h1 hL0.le).trans ?_
      have h4 : L * (K * (δ / L) * (δ / L)) = K * (δ ^ 2 / L) := by field_simp
      rw [h4]
      refine mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg _) hL).trans (pow_le_pow_left₀ d0 d1 2)) hK0
    have h5 : 1 / ((i : ℝ) + 1) ^ 2 = a ^ 2 := by rw [ha, inv_pow, one_div, add_comm]
    rw [h5]; linarith
  have tel : ∑ i ∈ range n, ∫ u in (x i)..(x (i + 1)), f u = ∫ u in (0 : ℝ)..(x n), f u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => hint _ _, x0]
  have h1 : ‖∑ i ∈ range n, (((1 + (i : ℝ))⁻¹ : ℝ) : ℂ) * f (x i) - L * ∫ u in (0 : ℝ)..(x n), f u‖ ≤ 2 * (M + K) := by
    rw [← tel, mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum step).trans ?_)
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_left (Box.sum_sq n) (add_nonneg hM0 hK0)
    linarith
  have h2 : ‖(L : ℂ) * (∫ u in (0 : ℝ)..(x n), f u) - L * ∫ u in (0 : ℝ)..1, f u‖ ≤ (c + 1) * M := by
    rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _), norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0.le]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hM u) hL0.le).trans ?_
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : |Real.log (1 + n) - Real.log n| ≤ 1 := by
      rw [← Real.log_div (by positivity) (by positivity), abs_of_nonneg (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith))]
      have h4 := Real.log_le_sub_one_of_pos (show 0 < (1 + (n : ℝ)) / n by positivity)
      have h5 : (1 + (n : ℝ)) / n - 1 = 1 / n := by field_simp; ring
      rw [h5] at h4
      exact h4.trans ((div_le_one (by positivity)).2 hn0)
    have h6 : L * |x n - 1| ≤ c + 1 := by
      have e0 : L * |x n - 1| = |L * (x n - 1)| := by rw [abs_mul, abs_of_pos hL0]
      rw [e0, hx]
      have e : L * (Real.log (1 + n) / L - 1) = (Real.log (1 + n) - Real.log n) - (L - Real.log n) := by field_simp; ring
      change |L * (Real.log (1 + n) / L - 1)| ≤ _
      rw [e]; refine (abs_sub _ _).trans ?_; linarith
    calc L * (M * |x n - 1|) = L * |x n - 1| * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 hM0
  have h3 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
  rw [hx] at h3
  exact h3

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The cosine of the angle of two directions. -/
noncomputable def ang (u v : V) : ℝ := ‖inner ℂ u v‖ / (‖u‖ * ‖v‖)

lemma ang_symm (u v : V) : ang u v = ang v u := by unfold ang; rw [norm_inner_symm, mul_comm]

lemma ang_bounds (u v : V) : 0 ≤ ang u v ∧ ang u v ≤ 1 := by
  unfold ang
  exact ⟨by positivity, div_le_one_of_le₀ (norm_inner_le_norm _ _) (by positivity)⟩

/-- A small error changes the angle little. -/
lemma ang_near {u A r : V} {a : ℂ} (v : V) (hu : u = a • A + r) (hu0 : 0 < ‖u‖) (hA0 : 0 < ‖A‖) (hv0 : 0 < ‖v‖) : |ang u v - ang A v| ≤ 2 * ‖r‖ / ‖u‖ := by
  have h1 : |‖inner ℂ u v‖ - ‖a‖ * ‖inner ℂ A v‖| ≤ ‖r‖ * ‖v‖ := by
    have e : inner ℂ u v - inner ℂ (a • A) v = inner ℂ r v := by rw [← inner_sub_left, hu, add_sub_cancel_left]
    have h := abs_norm_sub_norm_le (inner ℂ u v) (inner ℂ (a • A) v)
    rw [e, inner_smul_left, norm_mul, RCLike.norm_conj] at h
    exact h.trans (norm_inner_le_norm _ _)
  have h2 : |‖u‖ - ‖a‖ * ‖A‖| ≤ ‖r‖ := by
    have h := abs_norm_sub_norm_le u (a • A)
    rwa [hu, add_sub_cancel_left, ← hu, norm_smul] at h
  obtain ⟨b0, b1⟩ := ang_bounds A v
  have h3 : ‖inner ℂ A v‖ = ang A v * (‖A‖ * ‖v‖) := by unfold ang; field_simp
  have h4 : ‖inner ℂ u v‖ = ang u v * (‖u‖ * ‖v‖) := by unfold ang; field_simp
  rw [h3, h4] at h1
  generalize ang A v = x at *
  generalize ang u v = y at *
  have h5 : |(y - x) * (‖u‖ * ‖v‖)| ≤ 2 * ‖r‖ * ‖v‖ := by
    have e : (y - x) * (‖u‖ * ‖v‖) = (y * (‖u‖ * ‖v‖) - ‖a‖ * (x * (‖A‖ * ‖v‖))) - x * ‖v‖ * (‖u‖ - ‖a‖ * ‖A‖) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (x * ‖v‖), abs_of_nonneg (show 0 ≤ x * ‖v‖ by positivity)]
    have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ x * ‖v‖ by positivity)
    have h7 : x * ‖v‖ * ‖r‖ ≤ 1 * ‖v‖ * ‖r‖ := by gcongr
    linarith
  rw [abs_mul, abs_of_pos (show 0 < ‖u‖ * ‖v‖ by positivity)] at h5
  rw [le_div_iff₀ hu0]
  refine le_of_mul_le_mul_right ?_ hv0
  linarith

/-- A large component. -/
lemma ang_proj {u φ : V} (v : V) {ε : ℝ} (hφ : ‖φ‖ = 1) (hu0 : 0 < ‖u‖) (hv0 : 0 < ‖v‖) (h : (1 - ε) * ‖u‖ ^ 2 ≤ ‖inner ℂ u φ‖ ^ 2) : |ang φ v - ang u v| ≤ 2 * √ε := by
  have hu2 : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hu0 2).ne'
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = inner ℂ u φ := ⟨_, rfl⟩
  have huu : inner ℂ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  obtain ⟨r, hr⟩ : ∃ r, r = φ - (z / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u := ⟨_, rfl⟩
  have hort : inner ℂ u r = (0 : ℂ) := by rw [hr, inner_sub_right, inner_smul_right, huu, ← hz, div_mul_cancel₀ _ hu2, sub_self]
  have hφr : φ = (z / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u + r := by rw [hr]; abel
  have hpy : ‖φ‖ ^ 2 = ‖(z / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u‖ ^ 2 + ‖r‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) ((z / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u) r
    rw [inner_smul_left, hort, mul_zero, map_zero, mul_zero, add_zero, ← hφr] at this
    exact this
  rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖u‖), hφ] at hpy
  have hr2 : ‖r‖ ^ 2 ≤ ε := by
    have e : (‖z‖ / ‖u‖ ^ 2 * ‖u‖) ^ 2 = ‖z‖ ^ 2 / ‖u‖ ^ 2 := by field_simp
    rw [← hz] at h
    rw [e] at hpy
    have : 1 - ε ≤ ‖z‖ ^ 2 / ‖u‖ ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact h
    linarith
  refine (ang_near v hφr (by rw [hφ]; exact one_pos) hu0 hv0).trans ?_
  rw [hφ, div_one]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hr2) zero_le_two

end

end PairingMeasurements.Spec
