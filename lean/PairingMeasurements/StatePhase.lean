/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the constant `c_q(t) = lim (∑_{j < n} arctan (t / (q + j)) - t log (1 + n))` and
`Γ(q + i t) / Γ(q - i t) = exp (-2 i c_q(t))`.
-/
import PairingMeasurements.WaveBounds

namespace PairingMeasurements.State

open Finset Filter Topology Wave

/-- The sum of the angles. -/
noncomputable def arcs (q t : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, Real.arctan (t / (q + j))

lemma arctan_diff {x T : ℝ} (hx : 1 / 2 ≤ x) {t t' : ℝ} (ht : |t| ≤ T) (ht' : |t'| ≤ T) (j : ℕ) :
    |(Real.arctan (t / (x + j)) - Real.arctan (t' / (x + j))) - (t - t') / (j + 1)| ≤ (2 * |1 - x| + 8 * T ^ 2) * |t - t'| / (j + 1) ^ 2 := by
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hX : 0 < x + j := by linarith
  have hd : ∀ u ∈ Set.Icc (-T) T, HasDerivWithinAt (fun u => Real.arctan (u / (x + j)) - u / (j + 1)) (1 / (1 + (u / (x + j)) ^ 2) * (1 / (x + j)) - 1 / (j + 1)) (Set.Icc (-T) T) u := fun u _ =>
    ((((hasDerivAt_id u).div_const (x + j)).arctan).sub ((hasDerivAt_id u).div_const ((j : ℝ) + 1))).hasDerivWithinAt
  have hb : ∀ u ∈ Set.Icc (-T) T, ‖1 / (1 + (u / (x + j)) ^ 2) * (1 / (x + j)) - 1 / ((j : ℝ) + 1)‖ ≤ (2 * |1 - x| + 8 * T ^ 2) / (j + 1) ^ 2 := fun u hu => by
    have h1 : (j : ℝ) + 1 ≤ 2 * (x + j) := by linarith
    have e : 1 / (1 + (u / (x + j)) ^ 2) * (1 / (x + j)) - 1 / ((j : ℝ) + 1) = ((x + j) * (1 - x) - u ^ 2) / (((x + j) ^ 2 + u ^ 2) * (j + 1)) := by
      field_simp; ring
    have hu2 : u ^ 2 ≤ T ^ 2 := sq_le_sq' hu.1 hu.2
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ((x + j) ^ 2 + u ^ 2) * ((j : ℝ) + 1)), div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : |(x + j) * (1 - x) - u ^ 2| ≤ (x + j) * |1 - x| + T ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hX, abs_of_nonneg (sq_nonneg u)]; linarith
    have h3 : (x + j) * |1 - x| * (j + 1) ≤ 2 * |1 - x| * ((x + j) ^ 2 + u ^ 2) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hX.le (abs_nonneg (1 - x)))
      nlinarith [mul_nonneg (abs_nonneg (1 - x)) (sq_nonneg u)]
    have h4 : T ^ 2 * (j + 1) ≤ 8 * T ^ 2 * ((x + j) ^ 2 + u ^ 2) := by
      have h5 : (j : ℝ) + 1 ≤ 8 * ((x + j) ^ 2 + u ^ 2) := by nlinarith [sq_nonneg u, sq_nonneg (x + j - 1 / 2)]
      nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg T)]
    have h6 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ((j : ℝ) + 1) ^ 2)
    refine h6.trans ?_
    have h7 := mul_le_mul_of_nonneg_right (add_le_add h3 h4) (by positivity : 0 ≤ (j : ℝ) + 1)
    linarith
  have h := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (abs_le.1 ht') (abs_le.1 ht)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine le_of_eq_of_le (congrArg _ (by ring)) (h.trans (le_of_eq (by ring)))

/-- The angles up to their constant: existence of the limit, with the rate. -/
theorem exists_phase {q : ℝ} (hq : 1 / 2 ≤ q) : ∃ c : ℝ → ℝ, (∀ T : ℝ, 0 ≤ T → ∃ K : ℝ, 0 ≤ K ∧
      (∀ t, |t| ≤ T → ∀ n : ℕ, |arcs q t n - t * Real.log (1 + n) - c t| ≤ K * |t| / (n + 1)) ∧
      ∀ t t', |t| ≤ T → |t'| ≤ T → |c t - c t'| ≤ K * |t - t'|) ∧
    ∀ t : ℝ, Complex.Gamma (q + Complex.I * t) / Complex.Gamma (q - Complex.I * t) = Complex.exp (-(2 * Complex.I * c t)) := by
  set X : ℝ → ℕ → ℝ := fun t n => arcs q t n - t * Real.log (1 + n) with hX
  have step : ∀ T : ℝ, 0 ≤ T → ∀ t t', |t| ≤ T → |t'| ≤ T → ∀ m n : ℕ, m ≤ n → |(X t n - X t' n) - (X t m - X t' m)| ≤ 2 * ((2 * |1 - q| + 8 * T ^ 2) * |t - t'| + |t - t'|) / (m + 1) := by
    intro T hT t t' ht ht' m n hmn
    have h := incr' (X := fun n => arcs q t n - arcs q t' n) (θ := t - t') (K := (2 * |1 - q| + 8 * T ^ 2) * |t - t'|) (by positivity) hmn fun j _ _ => by
      have h1 := arctan_diff hq ht ht' j
      unfold arcs
      rw [sum_range_succ, sum_range_succ]
      refine le_of_eq_of_le (congrArg _ (by ring)) h1
    refine le_of_eq_of_le (congrArg _ ?_) h
    rw [hX]; ring
  have cau : ∀ t, CauchySeq (X t) := fun t => by
    refine cauchySeq_of_le_tendsto_0 (fun m : ℕ => 2 * (2 * ((2 * |1 - q| + 8 * |t| ^ 2) * |t - 0| + |t - 0|)) / ((m : ℝ) + 1)) ?_ ?_
    · intro n m N hn hm
      have h0 : ∀ n, X 0 n = 0 := fun n => by simp [hX, arcs]
      have h1 := step |t| (abs_nonneg _) t 0 le_rfl (by simp) N n hn
      have h2 := step |t| (abs_nonneg _) t 0 le_rfl (by simp) N m hm
      rw [h0, h0, sub_zero, sub_zero] at h1 h2
      rw [Real.dist_eq, show X t n - X t m = (X t n - X t N) - (X t m - X t N) by ring]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
    · exact (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  choose c hc using fun t => cauchySeq_tendsto_of_complete (cau t)
  have c0 : c 0 = 0 := by
    refine tendsto_nhds_unique (hc 0) ?_
    have : X 0 = fun _ => 0 := funext fun n => by simp [hX, arcs]
    rw [this]; exact tendsto_const_nhds
  have lim : ∀ T : ℝ, 0 ≤ T → ∀ t t', |t| ≤ T → |t'| ≤ T → ∀ m : ℕ, |(c t - c t') - (X t m - X t' m)| ≤ 2 * ((2 * |1 - q| + 8 * T ^ 2) * |t - t'| + |t - t'|) / (m + 1) := by
    intro T hT t t' ht ht' m
    refine le_of_tendsto ((((hc t).sub (hc t')).sub_const _).abs) ?_
    filter_upwards [eventually_ge_atTop m] with n hn using step T hT t t' ht ht' m n hn
  refine ⟨c, fun T hT => ⟨2 * ((2 * |1 - q| + 8 * T ^ 2) + 1), by positivity, fun t ht n => ?_, fun t t' ht ht' => ?_⟩, fun t => ?_⟩
  · have h := lim T hT t 0 ht (by simpa using hT) n
    have h0 : X 0 n = 0 := by simp [hX, arcs]
    rw [c0, h0, sub_zero, sub_zero, sub_zero, abs_sub_comm] at h
    exact h.trans (le_of_eq (by ring))
  · have h := lim T hT t t' ht ht' 0
    have h0 : ∀ t, X t 0 = 0 := fun t => by simp [hX, arcs]
    rw [h0, h0, sub_zero, sub_zero] at h
    exact h.trans (le_of_eq (by simp; ring))
  · have hq0 : 0 < q := by linarith
    set z : ℂ := q + Complex.I * t with hz
    set z' : ℂ := q - Complex.I * t with hz'
    have re1 : z.re = q := by simp [hz]
    have re2 : z'.re = q := by simp [hz']
    have g1 := Complex.GammaSeq_tendsto_Gamma z
    have g2 := Complex.GammaSeq_tendsto_Gamma z'
    have g3 := g1.div g2 (Complex.Gamma_ne_zero_of_re_pos (by rw [re2]; exact hq0))
    refine tendsto_nhds_unique g3 ?_
    have e1 : ∀ᶠ n : ℕ in atTop, Complex.exp (-(2 * Complex.I * ((X t (n + 1) + t * (Real.log (1 + ((n + 1 : ℕ) : ℝ)) - Real.log n) : ℝ) : ℂ))) = (Complex.GammaSeq z / Complex.GammaSeq z') n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have f1 : ∀ j : ℕ, z + j ≠ 0 := fun j h => by
        have := congrArg Complex.re h
        rw [Complex.add_re, re1, Complex.natCast_re, Complex.zero_re] at this
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have f2 : ∀ j : ℕ, z' + j ≠ 0 := fun j h => by
        have := congrArg Complex.re h
        rw [Complex.add_re, re2, Complex.natCast_re, Complex.zero_re] at this
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have f3 : ∀ j : ℕ, (z' + j) / (z + j) = Complex.exp (-(2 * Complex.I * Real.arctan (t / (q + j)))) := fun j => by
        have hx : 0 < q + j := by positivity
        have h1 := polar hx t
        have h2 := polar_neg hx t
        have e2 : z + j = ((q + j : ℝ) : ℂ) + Complex.I * t := by rw [hz]; push_cast; ring
        have e3 : z' + j = ((q + j : ℝ) : ℂ) - Complex.I * t := by rw [hz']; push_cast; ring
        rw [e2, e3, h1, h2]
        have h3 : (((q + j : ℝ) : ℂ) * (Real.exp (lm (q + j) t) : ℂ)) ≠ 0 := by
          rw [← Complex.ofReal_mul]; exact_mod_cast (mul_pos hx (Real.exp_pos _)).ne'
        rw [mul_div_mul_left _ _ h3, ← Complex.exp_sub]; congr 1; ring
      have f4 : ∏ j ∈ range (n + 1), ((z' + j) / (z + j)) = Complex.exp (-(2 * Complex.I * (arcs q t (n + 1) : ℝ))) := by
        rw [prod_congr rfl fun j _ => f3 j, ← Complex.exp_sum]
        congr 1; unfold arcs; push_cast; rw [mul_sum, sum_neg_distrib]
      have f5 : (n : ℂ) ^ z / (n : ℂ) ^ z' = Complex.exp (2 * Complex.I * t * Real.log n) := by
        have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [← Complex.cpow_sub _ _ hn0, Complex.cpow_def_of_ne_zero hn0, Complex.natCast_log, hz, hz']; congr 1; ring
      simp only [Pi.div_apply]
      unfold Complex.GammaSeq
      have hp : ∏ j ∈ range (n + 1), (z + j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => f1 j
      have hp' : ∏ j ∈ range (n + 1), (z' + j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => f2 j
      have hc0 : (n : ℂ) ^ z' ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne')]; exact Complex.exp_ne_zero _
      have hf : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have e4 : ((n : ℂ) ^ z * (n.factorial : ℂ) / ∏ j ∈ range (n + 1), (z + j)) / ((n : ℂ) ^ z' * (n.factorial : ℂ) / ∏ j ∈ range (n + 1), (z' + j)) =
          ((n : ℂ) ^ z / (n : ℂ) ^ z') * ∏ j ∈ range (n + 1), ((z' + j) / (z + j)) := by
        rw [prod_div_distrib]; field_simp
      rw [e4, f4, f5, ← Complex.exp_add]
      congr 1; rw [hX]; push_cast; ring
    refine Tendsto.congr' e1 ?_
    have l1 : Tendsto (fun n : ℕ => X t (n + 1) + t * (Real.log (1 + ((n + 1 : ℕ) : ℝ)) - Real.log n)) atTop (𝓝 (c t + t * 0)) := by
      refine ((hc t).comp (tendsto_add_atTop_nat 1)).add (Tendsto.const_mul t ?_)
      have l2 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero' ?_ ?_ l2
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        exact sub_nonneg.2 (Real.log_le_log hn' (by push_cast; linarith))
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [← Real.log_div (by positivity) hn'.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        push_cast; field_simp; ring
    rw [mul_zero, add_zero] at l1
    exact (Complex.continuous_exp.tendsto _).comp ((((Complex.continuous_ofReal.tendsto _).comp l1).const_mul _).neg)

end PairingMeasurements.State
