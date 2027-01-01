/-
"Two Reflections at Fixed Common Spin", the low levels, part 11: the mean of a sequence over the rows with the weight `1 / N` is an integral on the scale
`log N / log M`.
-/
import TwoReflections.LowSlow

namespace TwoReflections.Low

open Finset Real Filter Topology MeasureTheory

/-- One interval of the sum. -/
lemma riem_one {g : ℝ → ℝ} (hg : Continuous g) {B ω L a b r : ℝ} (hL : 0 < L) (hr : 1 ≤ r) (hB : |g a| ≤ B) (hab : b - a = log ((r + 1) / r) / L)
    (h : ∀ t, a ≤ t → t ≤ b → |g t - g a| ≤ ω) : |g a / (r * L) - ∫ t in a..b, g t| ≤ ω * (b - a) + B * (1 / r ^ 2 / L) := by
  have hr0 : 0 < r := by linarith
  have e : (r + 1) / r = 1 + 1 / r := by field_simp
  have h1 : log ((r + 1) / r) ≤ 1 / r := by rw [e]; have := log_le_sub_one_of_pos (show 0 < 1 + 1 / r by positivity); linarith
  have h2 : 1 / r - 1 / r ^ 2 ≤ log ((r + 1) / r) := by
    have h3 := one_sub_inv_le_log_of_pos (show 0 < (r + 1) / r by positivity)
    refine le_trans ?_ h3
    rw [inv_div, one_sub_div (by positivity), show r + 1 - r = 1 by ring, div_sub_div _ _ hr0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hr0 2, pow_pos hr0 3]
  have hba : a ≤ b := by
    have : 0 ≤ log ((r + 1) / r) / L := div_nonneg (log_nonneg (by rw [e]; linarith [show 0 < 1 / r by positivity])) hL.le
    linarith
  have h3 : |∫ t in a..b, (g t - g a)| ≤ ω * (b - a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun t => g t - g a) (C := ω) fun t ht => by
      rw [Set.uIoc_of_le hba] at ht; exact h t ht.1.le ht.2
    rwa [abs_of_nonneg (sub_nonneg.2 hba)] at this
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (by simp), intervalIntegral.integral_const, smul_eq_mul] at h3
  have h4 : |g a * (1 / (r * L) - (b - a))| ≤ B * (1 / r ^ 2 / L) := by
    rw [abs_mul]
    refine mul_le_mul hB ?_ (abs_nonneg _) ((abs_nonneg _).trans hB)
    rw [hab, show 1 / (r * L) - log ((r + 1) / r) / L = (1 / r - log ((r + 1) / r)) / L by field_simp, abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [show 0 ≤ 1 / r ^ 2 by positivity], by linarith⟩) hL.le
  have h5 : g a / (r * L) - ∫ t in a..b, g t = g a * (1 / (r * L) - (b - a)) - ((∫ t in a..b, g t) - (b - a) * g a) := by ring
  rw [h5]
  exact (abs_sub _ _).trans (by linarith)

/-- The sum of a continuous function of `log N / log M`. -/
theorem riem (S : ℕ) {g : ℝ → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℝ, ∀ (M : ℝ) (K : ℕ), 1 ≤ M → L₀ ≤ log M → M / 2 ≤ rk S K → rk S K ≤ M →
    |∑ k ∈ range K, g (log (rk S k) / log M) / (rk S k * log M) - ∫ t in (0 : ℝ)..1, g t| ≤ ε := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hls : 0 ≤ log (S / 4 + 1 : ℝ) := log_nonneg (by linarith [show (0 : ℝ) ≤ S / 4 by positivity])
  refine ⟨1 + 1 / δ + 2 * (B * (3 + log (S / 4 + 1) + 1)) / ε, fun M K hM hL hK1 hK2 => ?_⟩
  have p1 : 0 < 1 / δ := by positivity
  have p2 : 0 ≤ 2 * (B * (3 + log (S / 4 + 1 : ℝ) + 1)) / ε := by positivity
  set L := log M with hLdef
  have hL0 : 0 < L := by linarith
  have hLd : 1 / L < δ := by
    have : 1 / δ < L := by linarith
    rwa [div_lt_iff₀ hδ, mul_comm, ← div_lt_iff₀ hL0] at this
  have hLe : B * (3 + log (S / 4 + 1 : ℝ) + 1) / L ≤ ε / 2 := by
    have : 2 * (B * (3 + log (S / 4 + 1 : ℝ) + 1)) / ε ≤ L := by linarith
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hL0]; linarith
  set X : ℕ → ℝ := fun k => log (rk S k) / L with hX
  have hrk1 : ∀ k, 1 ≤ rk S k := fun k => by linarith [rk_ge S k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hsucc : ∀ k, rk S (k + 1) = rk S k + 1 := fun k => by unfold rk; push_cast; ring
  have hmono : ∀ {a b : ℕ}, a ≤ b → X a ≤ X b := fun {a b} hab => by
    refine div_le_div_of_nonneg_right (log_le_log (rk_pos S a) ?_) hL0.le
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    unfold rk; linarith
  have hX0 : ∀ k, 0 ≤ X k := fun k => div_nonneg (log_nonneg (hrk1 k)) hL0.le
  have hXK : X K ≤ 1 := (div_le_one hL0).2 (log_le_log (rk_pos S K) hK2)
  have hstep : ∀ k, X (k + 1) - X k = log ((rk S k + 1) / rk S k) / L := fun k => by
    simp only [hX]; rw [hsucc, ← sub_div, log_div (by linarith [hrk1 k]) (by linarith [hrk1 k])]
  have hsmall : ∀ k, X (k + 1) - X k ≤ 1 / L := fun k => by
    rw [hstep]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have h2 := log_le_sub_one_of_pos (show 0 < (rk S k + 1) / rk S k by have := rk_pos S k; positivity)
    have h3 : (rk S k + 1) / rk S k - 1 = 1 / rk S k := by have := (rk_pos S k).ne'; field_simp; ring
    have h4 : 1 / rk S k ≤ 1 := (div_le_one (rk_pos S k)).2 (hrk1 k)
    linarith
  have main : |∑ k ∈ range K, g (X k) / (rk S k * L) - ∫ t in X 0..X K, g t| ≤ ε / 2 + B * (3 / L) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (a := X) (f := g) (fun k _ => hg.intervalIntegrable _ _), ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have one : ∀ k ∈ range K, |g (X k) / (rk S k * L) - ∫ t in X k..X (k + 1), g t| ≤ ε / 2 * (X (k + 1) - X k) + B * (1 / rk S k ^ 2 / L) := fun k hk => by
      have hk' := mem_range.1 hk
      have m1 : X k ∈ Set.Icc (0 : ℝ) 1 := ⟨hX0 k, (hmono hk'.le).trans hXK⟩
      refine riem_one hg hL0 (hrk1 k) (hB _ m1) (hstep k) fun t h2 h3 => ?_
      have m2 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hX0 k).trans h2, h3.trans ((hmono hk').trans hXK)⟩
      refine (h1 t m2 _ m1 ?_).le
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [hsmall k]
    refine (sum_le_sum one).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub X, ← sum_div]
    have h2 : ε / 2 * (X K - X 0) ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left (by linarith [hX0 0]) (by positivity)
    have h3 : B * ((∑ k ∈ range K, 1 / rk S k ^ 2) / L) ≤ B * (3 / L) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sq_harm S K) hL0.le) hB0
    linarith
  have ends : |(∫ t in X 0..X K, g t) - ∫ t in (0 : ℝ)..1, g t| ≤ B * (log (S / 4 + 1) / L) + B * (1 / L) := by
    have e : (∫ t in X 0..X K, g t) - ∫ t in (0 : ℝ)..1, g t = -(∫ t in (0 : ℝ)..X 0, g t) - ∫ t in X K..1, g t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (X 0)) (hg.intervalIntegrable (X 0) 1),
        ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (X 0) (X K)) (hg.intervalIntegrable (X K) 1)]
      ring
    have b : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → |∫ t in a..b, g t| ≤ B * (b - a) := fun {a b} h2 h3 h4 => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := g) (C := B) fun t ht => by
        rw [Set.uIoc_of_le h3] at ht; exact hB t ⟨h2.trans ht.1.le, ht.2.trans h4⟩
      rwa [abs_of_nonneg (sub_nonneg.2 h3)] at this
    have h2 := b le_rfl (hX0 0) ((hmono (Nat.zero_le K)).trans hXK)
    have h3 := b (hX0 K) hXK le_rfl
    have h4 : X 0 = log (S / 4 + 1) / L := by simp only [hX]; unfold rk; simp
    have h5 : 1 - X K ≤ 1 / L := by
      have h6 : log (M / 2) ≤ log (rk S K) := log_le_log (by linarith) hK1
      rw [log_div (by linarith) two_ne_zero] at h6
      have h7 : log 2 ≤ 1 := by have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      simp only [hX]
      rw [one_sub_div hL0.ne']; exact div_le_div_of_nonneg_right (by linarith) hL0.le
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have h6 := mul_le_mul_of_nonneg_left h5 hB0
    have h7 : B * (X 0 - 0) = B * (log (S / 4 + 1) / L) := by rw [h4, sub_zero]
    linarith
  refine (abs_sub_le _ _ _).trans ((add_le_add main ends).trans ?_)
  have h3 : B * (3 / L) + (B * (log (S / 4 + 1) / L) + B * (1 / L)) = B * (3 + log (S / 4 + 1 : ℝ) + 1) / L := by field_simp; ring
  linarith

variable {I : Type*} {U : Ultrafilter I} {S : ℕ} {M : I → ℝ}

/-- **The mean over the rows.** -/
theorem mean {u : I → ℕ → ℝ} {g : ℝ → ℝ} {K : I → ℕ} (hM : Tendsto M U atTop) (hK : ∀ᶠ i in U, M i / 2 ≤ rk S (K i) ∧ rk S (K i) ≤ M i) {C : ℝ}
    (hC : ∀ᶠ i in U, ∀ k < K i, |u i k| ≤ C) (hg : Continuous g)
    (h : ∀ ε > 0, ∀ η > 0, ∀ᶠ i in U, ∀ k, η * log (M i) ≤ log (rk S k) → log (rk S k) ≤ (1 - η) * log (M i) → |u i k - g (log (rk S k) / log (M i))| ≤ ε) :
    Tendsto (fun i => ∑ k ∈ range (K i), u i k / (rk S k * log (M i))) U (𝓝 (∫ t in (0 : ℝ)..1, g t)) := by
  have hL : Tendsto (fun i => log (M i)) U atTop := tendsto_log_atTop.comp hM
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set A := |C| + B + 1 with hA
  have hA0 : 0 < A := by have := abs_nonneg C; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * A / ε + 1)
  have hn1 : (1 : ℝ) < n := by have : 0 < 16 * A / ε := by positivity
                               linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnA : 4 * A / (n + 1) ≤ ε / 4 := by
    have : 16 * A / ε < n := by linarith
    rw [div_lt_iff₀ hε] at this
    rw [div_le_iff₀ (by positivity)]; nlinarith
  -- a continuous majorant of the difference
  let ψ : ℝ → ℝ := fun x => ε / 4 + A * (2 * ((1 - x) ^ n + x ^ n))
  have hψc : Continuous ψ := by fun_prop
  have hψi : ∫ t in (0 : ℝ)..1, ψ t = ε / 4 + 4 * A / (n + 1) := by
    have e1 : ∫ t in (0 : ℝ)..1, (1 - t) ^ n = 1 / (n + 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun t => t ^ n)]; simp [integral_pow]
    simp only [ψ]
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), e1, integral_pow]
    simp; ring
  obtain ⟨L₁, h1⟩ := riem S hg (show 0 < ε / 8 by positivity)
  obtain ⟨L₂, h2⟩ := riem S hψc (show 0 < ε / 8 by positivity)
  have hη : (0 : ℝ) < 1 / (2 * n) := by positivity
  filter_upwards [h (ε / 4) (by positivity) _ hη, hC, hK, hL.eventually_ge_atTop L₁, hL.eventually_ge_atTop L₂, hL.eventually_gt_atTop 0, hM.eventually_ge_atTop 1]
    with i h3 h4 h5 h6 h7 h8 h9
  have r1 := h1 (M i) (K i) h9 h6 h5.1 h5.2
  have r2 := h2 (M i) (K i) h9 h7 h5.1 h5.2
  have rk1 : ∀ k, 1 ≤ rk S k := fun k => by linarith [rk_ge S k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hd : |∑ k ∈ range (K i), u i k / (rk S k * log (M i)) - ∑ k ∈ range (K i), g (log (rk S k) / log (M i)) / (rk S k * log (M i))| ≤
      ∑ k ∈ range (K i), ψ (log (rk S k) / log (M i)) / (rk S k * log (M i)) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    have hk' := mem_range.1 hk
    have hw : 0 < rk S k * log (M i) := mul_pos (rk_pos S k) h8
    rw [← sub_div, abs_div, abs_of_pos hw]
    refine div_le_div_of_nonneg_right ?_ hw.le
    set x := log (rk S k) / log (M i) with hx
    have x0 : 0 ≤ x := div_nonneg (log_nonneg (rk1 k)) h8.le
    have x1 : x ≤ 1 := (div_le_one h8).2 (log_le_log (rk_pos S k) (le_trans (by have : (k : ℝ) ≤ K i := by exact_mod_cast hk'.le
                                                                                unfold rk; linarith) h5.2))
    have y0 : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) _
    have y1 : 0 ≤ x ^ n := pow_nonneg x0 _
    have big : |u i k - g x| ≤ A := by
      have b1 := h4 k hk'
      have b2 := hB x ⟨x0, x1⟩
      rw [Real.norm_eq_abs] at b2
      exact (abs_sub _ _).trans (by linarith [le_abs_self C])
    have bern : ∀ t : ℝ, 1 - 1 / (2 * n) ≤ t → 1 ≤ 2 * t ^ n := fun t ht => by
      have q1 : 1 / (2 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have q2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ t - 1 by linarith) n
      rw [show 1 + (t - 1) = t by ring] at q2
      have q3 : (n : ℝ) * (1 / (2 * n)) = 1 / 2 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left (show -(1 / (2 * (n : ℝ))) ≤ t - 1 by linarith) hn0.le]
    simp only [ψ]
    by_cases c1 : x < 1 / (2 * n)
    · have := bern (1 - x) (by linarith)
      nlinarith
    by_cases c2 : 1 - 1 / (2 * n) < x
    · have := bern x c2.le
      nlinarith
    · have := h3 k ((le_div_iff₀ h8).1 (not_lt.1 c1)) ((div_le_iff₀ h8).1 (not_lt.1 c2))
      have : 0 ≤ A * (2 * ((1 - x) ^ n + x ^ n)) := by positivity
      linarith
  rw [hψi] at r2
  have a1 := abs_le.1 r1
  have a2 := abs_le.1 r2
  have a3 := abs_le.1 hd
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end TwoReflections.Low
