/-
"Two Reflections at Fixed Common Spin", the wave: the norm of the explicit wave is `(2 κ log M + O(1))^{1/2}`.
-/
import TwoReflections.ModeShape
import TwoReflections.ModeOrth

namespace TwoReflections.Mode

open Finset Real VolumeGap PhaseRule

section

variable {S a dn R x y z w : ℕ} {lam : ℤ}

/-- The lowest second coordinate on a diagonal. -/
lemma low_end (S a dn n : ℕ) (hpar : dn % 2 = S % 2) : ∃ m : ℤ, (dn : ℤ) ≤ m ∧ 2 * a - 2 * n + S ≤ m ∧ (S : ℤ) - n ≤ m ∧ m % 2 = S % 2 ∧
    (m = dn ∨ m = 2 * a - 2 * n + S ∨ m = S - n ∨ m = S - n + 1) := by
  rcases le_total (dn : ℤ) (2 * a - 2 * n + S) with c1 | c1
  · by_cases c3 : (S : ℤ) - n ≤ 2 * a - 2 * n + S
    · exact ⟨2 * a - 2 * n + S, by omega, le_rfl, c3, by omega, by omega⟩
    · by_cases c2 : (n : ℤ) % 2 = 0
      · exact ⟨S - n, by omega, by omega, le_rfl, by omega, by omega⟩
      · exact ⟨S - n + 1, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases c3 : (S : ℤ) - n ≤ dn
    · exact ⟨dn, le_rfl, c1, c3, by omega, by omega⟩
    · by_cases c2 : (n : ℤ) % 2 = 0
      · exact ⟨S - n, by omega, by omega, le_rfl, by omega, by omega⟩
      · exact ⟨S - n + 1, by omega, by omega, by omega, by omega, by omega⟩

/-- The sum over a diagonal between its two ends. -/
lemma diag_sum (hS : 0 < S) {m : ℤ} {n k : ℕ} (hn : n ≤ S) (p1 : |(x : ℤ) - y| = 2 * a) (p2 : |(z : ℤ) - w| = dn)
    (m1 : (dn : ℤ) ≤ m) (m2 : 2 * (a : ℤ) - 2 * n + S ≤ m) (m3 : (S : ℤ) - n ≤ m) (m4 : m % 2 = S % 2)
    (m5 : m = dn ∨ m = 2 * a - 2 * n + S ∨ m = S - n ∨ m = S - n + 1) (hpar : dn % 2 = S % 2)
    (t1 : m + 2 * k ≤ z + w) (t2 : m + 2 * k ≤ x + y - 2 * n + S) (t4 : m + 2 * k = z + w ∨ m + 2 * k = x + y - 2 * n + S) (G : ℝ → ℝ) :
    ∑ q ∈ (gridSite S x y z w).filter (fun q => dia S q = n), G (row q) =
      ∑ i ∈ range (k + 1), G (((2 * m + 2 * n - S : ℤ) : ℝ) / 4 + 1 / 2 + i) := by
  rw [abs_eq (by omega)] at p1 p2
  symm
  refine sum_bij (fun i _ => (m + 2 * i + 2 * n - S, m + 2 * i)) (fun i hi => ?_) (fun i _ j _ h => ?_) (fun q hq => ?_) fun i _ => ?_
  · rw [mem_range] at hi
    rw [mem_filter, mem_gridSite]
    unfold dia
    dsimp only
    constructor <;> omega
  · simp only [Prod.mk.injEq] at h; omega
  · rw [mem_filter] at hq
    obtain ⟨hq1, hq2⟩ := hq
    have f := site_facts hS hq1
    rw [mem_gridSite] at hq1
    rw [hq2] at f
    obtain ⟨f1, -, -, -, -⟩ := f
    refine ⟨((q.2 - m) / 2).toNat, ?_, ?_⟩
    · rw [mem_range]; omega
    · refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  · congr 1
    unfold row; push_cast; ring

/-- The sites of a diagonal form a progression of rows from a bounded row to `M + O(1)`. -/
lemma diagonal (hpar : dn % 2 = S % 2) (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M D : ℝ} (P : Pat S lam x y z w M D) (hM : 10 * D + 2 * a + dn ≤ M) {n : ℕ}
    (hn : n ≤ S) : ∃ (N₀ : ℝ) (k : ℕ), 1 / 2 ≤ N₀ ∧ N₀ ≤ 2 * a + dn + 2 * S + 2 ∧ |N₀ + k - M| ≤ 2 * a + dn + 2 * S + 2 + 2 * D ∧
      ∀ G : ℝ → ℝ, ∑ q ∈ (gridSite S x y z w).filter (fun q => dia S q = n), G (row q) = ∑ i ∈ range k, G (N₀ + i) := by
  have h1 := abs_le.1 P.left
  have h2 := abs_le.1 P.right
  have h5 := P.spin
  have h6 := P.one
  have h7 := abs_le.1 P.lam
  obtain ⟨p1, p2, p3⟩ := hp
  obtain ⟨m, m1, m2, m3, m4, m5⟩ := low_end S a dn n hpar
  -- the highest one
  obtain ⟨t, t1, t2, t3, t4⟩ : ∃ t : ℤ, t ≤ z + w ∧ t ≤ x + y - 2 * n + S ∧ t % 2 = S % 2 ∧ (t = z + w ∨ t = x + y - 2 * n + S) := by
    rw [abs_eq (by omega)] at p1 p2
    rcases le_total ((z : ℤ) + w) (x + y - 2 * n + S) with c | c
    · exact ⟨z + w, le_rfl, c, by omega, .inl rfl⟩
    · exact ⟨x + y - 2 * n + S, c, le_rfl, by omega, .inr rfl⟩
  have hnR : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have mR : (m : ℝ) ≤ 2 * a + dn + S + 1 ∧ (S : ℝ) - n ≤ m := by
    refine ⟨?_, by exact_mod_cast m3⟩
    have : m ≤ 2 * a + dn + S + 1 := by omega
    exact_mod_cast this
  have tR : 2 * M - 4 * D - 2 - S ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 * M + 2 * D := by
    rcases t4 with h | h
    · rw [h]; push_cast; exact ⟨by linarith, by linarith⟩
    · have h' : (t : ℝ) ≤ z + w := by exact_mod_cast t1
      refine ⟨?_, by linarith⟩
      rw [h]; push_cast; linarith
  have hmt : m ≤ t := by
    have : (m : ℝ) ≤ t := by linarith
    exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t = m + 2 * k := ⟨((t - m) / 2).toNat, by omega⟩
  have hkR : (t : ℝ) = m + 2 * k := by exact_mod_cast hk
  refine ⟨((2 * m + 2 * n - S : ℤ) : ℝ) / 4 + 1 / 2, k + 1, ?_, ?_, ?_, fun G => ?_⟩
  · have : (0 : ℝ) ≤ ((2 * m + 2 * n - S : ℤ) : ℝ) := by push_cast; linarith
    linarith
  · push_cast; linarith
  · push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact diag_sum hS hn p1 p2 m1 m2 m3 m4 m5 hpar (by omega) (by omega) (by omega) G

/-- The square of the wave: a constant and an oscillation. -/
lemma sq_wave {p Y : ℝ} {ρ : ℂ} (hρ : ‖ρ‖ = 1) (hY : 0 < Y) (n : ℕ) :
    ‖ρ * (Y : ℂ) ^ (-(p * Complex.I)) + (-1) ^ (n + 1) * (Y : ℂ) ^ (p * Complex.I)‖ ^ 2 =
      2 - (-1) ^ n * (2 * (ρ * Complex.exp (-(2 * p * Real.log Y : ℝ) * Complex.I)).re) := by
  have hyC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have e1 : (Y : ℂ) ^ (-(p * Complex.I)) = Complex.exp (-(2 * p * Real.log Y : ℝ) * Complex.I) * (Y : ℂ) ^ (p * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hyC, Complex.cpow_def_of_ne_zero hyC, ← Complex.ofReal_log hY.le, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e1, ← mul_assoc, ← add_mul, norm_mul, (norm_pow_I hY p).1, mul_one]
  have e2 : ‖ρ * Complex.exp (-(2 * p * Real.log Y : ℝ) * Complex.I)‖ = 1 := by
    rw [norm_mul, hρ, one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  generalize ρ * Complex.exp (-(2 * p * Real.log Y : ℝ) * Complex.I) = v at *
  have e3 : v.re ^ 2 + v.im ^ 2 = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [e2]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  rcases Nat.even_or_odd n with h | h
  · rw [pow_succ, h.neg_one_pow, h.neg_one_pow]; simp; linarith
  · rw [pow_succ, h.neg_one_pow, h.neg_one_pow]; simp; linarith

/-- The oscillating part of the square of the wave. -/
noncomputable def osc (ρ : ℂ) (p M t : ℝ) : ℝ := 2 * (ρ * Complex.exp (-(2 * p * Real.log (t / M) : ℝ) * Complex.I)).re

lemma osc_eq (ρ : ℂ) (p M t : ℝ) : osc ρ p M t = 2 * (ρ.re * cos (2 * p * Real.log (t / M)) + ρ.im * sin (2 * p * Real.log (t / M))) := by
  unfold osc
  generalize 2 * p * Real.log (t / M) = θ
  rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma osc_bounds {ρ : ℂ} (hρ : ‖ρ‖ = 1) {p M : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    |osc ρ p M t| ≤ 4 ∧ ∃ d, HasDerivAt (osc ρ p M) d t ∧ |d| ≤ 8 / t := by
  have h1 : |ρ.re| ≤ 1 := hρ ▸ Complex.abs_re_le_norm ρ
  have h2 : |ρ.im| ≤ 1 := hρ ▸ Complex.abs_im_le_norm ρ
  have comb : ∀ θ, |ρ.re * cos θ + ρ.im * sin θ| ≤ 2 := fun θ => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_one₀ h1 (abs_nonneg _) (abs_cos_le_one θ), mul_le_one₀ h2 (abs_nonneg _) (abs_sin_le_one θ)]
  have comb' : ∀ θ, |ρ.im * cos θ - ρ.re * sin θ| ≤ 2 := fun θ => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_one₀ h2 (abs_nonneg _) (abs_cos_le_one θ), mul_le_one₀ h1 (abs_nonneg _) (abs_sin_le_one θ)]
  refine ⟨?_, 2 * ((ρ.im * cos (2 * p * Real.log (t / M)) - ρ.re * sin (2 * p * Real.log (t / M))) * (2 * p * (1 / t))), ?_, ?_⟩
  · rw [osc_eq, abs_mul, abs_two]; linarith [comb (2 * p * Real.log (t / M))]
  · have e : osc ρ p M = fun t => 2 * (ρ.re * cos (2 * p * Real.log (t / M)) + ρ.im * sin (2 * p * Real.log (t / M))) := funext (osc_eq ρ p M)
    have l : HasDerivAt (fun t => 2 * p * Real.log (t / M)) (2 * p * (1 / t)) t := by
      have := (((hasDerivAt_id t).div_const M).log (by simp only [id]; positivity)).const_mul (2 * p)
      convert this using 1
      simp only [id]; field_simp [ht.ne']; rfl
    rw [e]
    convert ((l.cos.const_mul ρ.re).add (l.sin.const_mul ρ.im)).const_mul 2 using 1
    ring
  · rw [abs_mul, abs_mul, abs_two, abs_of_pos (show 0 < 2 * p * (1 / t) by positivity)]
    have h3 : 2 * p * (1 / t) ≤ 2 / t := by rw [mul_one_div]; gcongr; linarith
    calc _ ≤ 2 * (2 * (2 / t)) := by gcongr; exact comb' _
      _ = 8 / t := by ring

/-- The sum over one diagonal. -/
lemma diag_wave {ρ : ℂ} (hρ : ‖ρ‖ = 1) {p M : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hM : 1 ≤ M) (n : ℕ) {N₀ c : ℝ} (hN : 1 / 2 ≤ N₀) (hNc : N₀ ≤ c) (hc1 : 1 ≤ c)
    (k : ℕ) (hk : |N₀ + k - M| ≤ c) :
    |∑ i ∈ range k, (2 - (-1) ^ n * osc ρ p M (N₀ + i)) / (N₀ + i) - (2 * Real.log M - (-1) ^ n * ∫ t in (1 : ℝ)..M, osc ρ p M t / t)| ≤ 12 * c * 14 := by
  have hM0 : 0 < M := by linarith
  choose! d hd1 hd2 using fun t (ht : 0 < t) => (osc_bounds hρ hp hp1 hM0 ht).2
  have h0 := fun t (ht : 0 < t) => (osc_bounds hρ hp hp1 hM0 ht).1
  have sg : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have sgm : ∀ v : ℝ, |2 - (-1) ^ n * v| ≤ 2 + |v| := fun v => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, sg, one_mul, abs_two]
  have der : ∀ t > 0, HasDerivAt (fun t => (2 - (-1) ^ n * osc ρ p M t) / t) ((-((-1) ^ n * d t) * t - (2 - (-1) ^ n * osc ρ p M t) * 1) / t ^ 2) t := fun t ht =>
    (((hd1 t ht).const_mul ((-1) ^ n)).const_sub 2).div (hasDerivAt_id t) ht.ne'
  have key := sum_integral_ends (A := 14) (by norm_num) der (fun t ht => by
      rw [abs_div, abs_of_pos ht]; gcongr; linarith [sgm (osc ρ p M t), h0 t ht]) (fun t ht => by
      rw [abs_div, abs_of_pos (pow_pos ht 2)]; gcongr
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_neg, abs_mul, sg, one_mul, mul_one, abs_of_pos ht]
      have := (le_div_iff₀ ht).1 (hd2 t ht)
      linarith [sgm (osc ρ p M t), h0 t ht]) hN hNc hc1 hM k hk
  have c1 : IntervalIntegrable (fun t => 2 * (1 / t)) MeasureTheory.volume 1 M := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hM] at ht
    exact (continuousAt_const.mul (continuousAt_const.div continuousAt_id (show t ≠ 0 by linarith [ht.1]))).continuousWithinAt
  have c2 : IntervalIntegrable (fun t => (-1) ^ n * (osc ρ p M t / t)) MeasureTheory.volume 1 M := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hM] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    exact (continuousAt_const.mul ((hd1 t ht0).continuousAt.div continuousAt_id ht0.ne')).continuousWithinAt
  have e : ∫ t in (1 : ℝ)..M, (2 - (-1) ^ n * osc ρ p M t) / t = 2 * Real.log M - (-1) ^ n * ∫ t in (1 : ℝ)..M, osc ρ p M t / t := by
    rw [show (fun t => (2 - (-1) ^ n * osc ρ p M t) / t) = fun t => 2 * (1 / t) - (-1) ^ n * (osc ρ p M t / t) from funext fun t => by ring,
      intervalIntegral.integral_sub c1 c2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_one_div_of_pos one_pos hM0, div_one]
  rw [← e]; exact key

/-- **The norm of the wave.** -/
theorem flat_norm (hpar : dn % 2 = S % 2) (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M D p : ℝ} (P : Pat S lam x y z w M D) (hM : 10 * D + 2 * a + dn ≤ M)
    (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    |∑ q : gridSite S x y z w, ‖flat S R lam p M q‖ ^ 2 - 2 * kappa S R * Real.log M| ≤ kappa S R * (168 * (2 * a + dn + 2 * S + 2 + 2 * D)) := by
  have hD := P.one
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  set ρ := Right.reflRight S lam R p with hρd
  have hρ : ‖ρ‖ = 1 := norm_reflRight _ _ _ hp0
  set c : ℕ → ℝ := fun n => (Left.profile S R n : ℝ) ^ 2 / S.choose n with hc
  have c0 : ∀ n, 0 ≤ c n := fun n => by rw [hc]; positivity
  have e1 : ∀ q ∈ gridSite S x y z w, ‖flat S R lam p M q‖ ^ 2 = c (dia S q) * ((2 - (-1) ^ dia S q * osc ρ p M (row q)) / row q) := fun q hq => by
    obtain ⟨-, hdS, -, -, -, -, -, hr⟩ := site_facts hS hq
    have hN0 : 0 < row q := by linarith
    have hch : (0 : ℝ) < S.choose (dia S q) := by exact_mod_cast Nat.choose_pos hdS
    unfold flat midAmp
    rw [norm_mul, norm_mul, norm_I_zpow, one_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _), norm_mul, mul_pow, mul_pow,
      sq_wave hρ (show 0 < row q / M by positivity), Complex.norm_intCast, sq_abs]
    have : wt S (dia S q) (row q) ^ 2 = 1 / (row q * S.choose (dia S q)) := by
      unfold wt; rw [mul_pow, inv_pow, inv_pow, sq_sqrt hN0.le, sq_sqrt hch.le, one_div, mul_inv]
    rw [this]
    simp only [hc, osc]
    field_simp
  rw [sum_coe_sort (gridSite S x y z w) fun q => ‖flat S R lam p M q‖ ^ 2, sum_congr rfl e1,
    ← sum_fiberwise_of_maps_to (t := range (S + 1)) (g := dia S) fun q hq => mem_range.2 (Nat.lt_succ_of_le (site_facts hS hq).2.1)]
  set J := ∫ t in (1 : ℝ)..M, osc ρ p M t / t with hJ
  have e2 : 2 * kappa S R * Real.log M = ∑ n ∈ range (S + 1), c n * (2 * Real.log M - (-1) ^ n * J) := by
    have o := profile_orth hR0 hRS hR
    simp only [mul_sub, sum_sub_distrib]
    have o2 : ∑ n ∈ range (S + 1), c n * ((-1) ^ n * J) = 0 := by
      rw [← zero_mul J, ← o, sum_mul]
      exact sum_congr rfl fun n _ => by simp only [hc]; ring
    rw [o2, sub_zero, ← sum_mul, kappa]; ring
  rw [e2, ← sum_sub_distrib, kappa, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  obtain ⟨N₀, k, k1, k2, k3, k4⟩ := diagonal hpar hS hp P hM (Nat.lt_succ_iff.1 (mem_range.1 hn))
  have e3 : ∑ q ∈ (gridSite S x y z w).filter (fun q => dia S q = n), c (dia S q) * ((2 - (-1) ^ dia S q * osc ρ p M (row q)) / row q) =
      c n * ∑ i ∈ range k, (2 - (-1) ^ n * osc ρ p M (N₀ + i)) / (N₀ + i) := by
    rw [mul_sum, ← k4 fun t => c n * ((2 - (-1) ^ n * osc ρ p M t) / t)]
    exact sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).2]
  rw [e3, ← mul_sub, abs_mul, abs_of_nonneg (c0 n)]
  refine mul_le_mul_of_nonneg_left ?_ (c0 n)
  have := diag_wave hρ hp0 hp1 hM1 n k1 (k2.trans (by linarith : _ ≤ (2 * a + dn + 2 * S + 2 + 2 * D : ℝ))) (by linarith) k k3
  linarith

end

end TwoReflections.Mode
