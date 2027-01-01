/-
The digamma function on a vertical line, as a series, and the multiplier `m(p) = Re ψ(q + ip/2)`.
-/
import PairingMeasurements.RadialGround
import PhaseRule.PhaseDigamma

namespace PairingMeasurements.Wave

open Filter Topology Radial

/-- The terms of `ψ(x + iy) - ψ(x)`. -/
noncomputable def trm (x y : ℝ) (n : ℕ) : ℂ := Complex.I * y / ((x + n) * (x + n + Complex.I * y))

lemma den_ne {x : ℝ} (hx : 0 < x) (y : ℝ) (n : ℕ) : ((x : ℂ) + n + Complex.I * y) ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this
  linarith [n.cast_nonneg (α := ℝ)]

lemma le_norm_den (x y : ℝ) (n : ℕ) : x + n ≤ ‖(x : ℂ) + n + Complex.I * y‖ := by
  refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
  simp

lemma norm_trm {x : ℝ} (hx : 0 < x) (y : ℝ) (n : ℕ) : ‖trm x y n‖ ≤ |y| * (1 / (x + n) ^ 2) := by
  have h0 : 0 < x + n := by positivity
  have h1 := le_norm_den x y n
  have h2 : ‖(x : ℂ) + n‖ = x + n := by
    rw [show (x : ℂ) + n = ((x + n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg h0.le]
  unfold trm
  rw [norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, one_mul, Real.norm_eq_abs, h2, mul_one_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_left h1 h0.le)

lemma sum_inv_sq {x : ℝ} (hx : 0 < x) : Summable (fun n : ℕ => 1 / (x + n) ^ 2) ∧ ∑' n : ℕ, 1 / (x + n) ^ 2 ≤ 1 / x ^ 2 + 1 / x := by
  have h : ∀ m : ℕ, ∑ n ∈ Finset.range m, 1 / (x + n) ^ 2 ≤ 1 / x ^ 2 + 1 / x := fun m => by
    rcases m with - | m
    · simp; positivity
    · have h1 : ∀ m : ℕ, ∑ n ∈ Finset.range (m + 1), 1 / (x + n) ^ 2 ≤ 1 / x ^ 2 + 1 / x - 1 / (x + m) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have h2 : 1 / (x + (m + 1 : ℕ)) ^ 2 ≤ 1 / (x + m) - 1 / (x + (m + 1 : ℕ)) := by
            push_cast
            have h3 : 0 < x + m := by positivity
            have : 1 / (x + m) - 1 / (x + (m + 1)) = 1 / ((x + m) * (x + (m + 1))) := by field_simp; ring
            rw [this]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          linarith
      have := h1 m
      have h3 : 0 ≤ 1 / (x + m) := by positivity
      linarith
  have hs : Summable (fun n : ℕ => 1 / (x + n) ^ 2) := summable_of_sum_range_le (fun n => by positivity) h
  exact ⟨hs, hs.tsum_le_of_sum_range_le h⟩

lemma summable_trm {x : ℝ} (hx : 0 < x) (y : ℝ) : Summable (trm x y) :=
  Summable.of_norm_bounded ((sum_inv_sq hx).1.mul_left |y|) (norm_trm hx y)

/-- `ψ(x + iy) - ψ(x)`. -/
noncomputable def dgi (x y : ℝ) : ℂ := ∑' n, trm x y n

lemma norm_dgi {x : ℝ} (hx : 0 < x) (y : ℝ) : ‖dgi x y‖ ≤ |y| * (1 / x ^ 2 + 1 / x) := by
  have h1 := (sum_inv_sq hx).1.mul_left |y|
  refine (tsum_of_norm_bounded h1.hasSum (norm_trm hx y)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (sum_inv_sq hx).2 (abs_nonneg _)

lemma dgi_succ {x : ℝ} (hx : 0 < x) (y : ℝ) : dgi x y = trm x y 0 + dgi (x + 1) y := by
  unfold dgi
  rw [(summable_trm hx y).tsum_eq_zero_add]
  congr 1
  refine tsum_congr fun n => ?_
  unfold trm; push_cast; ring_nf

lemma line_ne {x : ℝ} (hx : 0 < x) (y : ℝ) (m : ℕ) : (x : ℂ) + Complex.I * y ≠ -m := fun h => by
  have := congrArg Complex.re h
  simp at this
  linarith [m.cast_nonneg (α := ℝ)]

open PhaseRule.PhaseAux in
/-- **The digamma function on a vertical line.** -/
theorem digamma_line {x : ℝ} (hx : 0 < x) (y : ℝ) : Complex.digamma (x + Complex.I * y) = dg x + dgi x y := by
  let G : ℕ → ℂ := fun n => Complex.digamma (((x + n : ℝ) : ℂ) + Complex.I * y) - dg (x + n) - dgi (x + n) y
  have h1 : ∀ n, G (n + 1) = G n := fun n => by
    have hn : 0 < x + n := by positivity
    have e1 := Complex.digamma_apply_add_one _ (line_ne hn y)
    have e2 := dg_succ hn
    have e3 := dgi_succ hn y
    have e4 : (((x + (n + 1 : ℕ) : ℝ)) : ℂ) + Complex.I * y = ((x + n : ℝ) : ℂ) + Complex.I * y + 1 := by push_cast; ring
    have e5 : x + ((n + 1 : ℕ) : ℝ) = x + n + 1 := by push_cast; ring
    have a1 : (((x + n : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have a2 := line_ne hn y 0
    simp only [Nat.cast_zero, neg_zero] at a2
    change Complex.digamma _ - ((dg (x + (n + 1 : ℕ)) : ℝ) : ℂ) - dgi (x + (n + 1 : ℕ)) y = Complex.digamma _ - ((dg (x + n) : ℝ) : ℂ) - dgi (x + n) y
    rw [e4, e1, e5, e2, e3]
    have e6 : ((dg (x + n) + 1 / (x + n) : ℝ) : ℂ) = (dg (x + n) : ℂ) + 1 / ((x + n : ℝ) : ℂ) := by push_cast; rfl
    rw [e6]
    unfold trm
    rw [Nat.cast_zero, add_zero]
    generalize (((x + n : ℝ)) : ℂ) = z at *
    field_simp
    ring
  have h2 : ∀ n, G n = G 0 := fun n => by induction n with | zero => rfl | succ n ih => rw [h1, ih]
  have t1 : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hre : ∀ᶠ n : ℕ in atTop, 2 < (((x + n : ℝ) : ℂ) + Complex.I * y).re := by
    filter_upwards [t1.eventually_gt_atTop 2] with n hn
    simpa using hn
  have hinv : ∀ (k : ℕ), Tendsto (fun n : ℕ => ‖(((x + n : ℝ) : ℂ) + Complex.I * y + k)⁻¹‖) atTop (𝓝 0) := fun k => by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_inv_atTop_zero.comp t1)
    have hn : 0 < x + (n : ℝ) := by positivity
    rw [norm_inv]
    refine inv_anti₀ hn ?_
    refine le_trans ?_ (Complex.re_le_norm _)
    simp
  have h3 : Tendsto G atTop (𝓝 0) := by
    have a1 := tendsto_tail hre hinv
    have a2 := tendsto_psi_sub_log.comp t1
    have a3 : Tendsto (fun n : ℕ => dgi (x + n) y) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => norm_dgi (by positivity) y) ?_
      have b1 := tendsto_inv_atTop_zero.comp t1
      have := ((b1.pow 2).add b1).const_mul |y|
      simpa [Function.comp_def] using this
    have a4 : Tendsto (fun n : ℕ => Complex.log (1 + Complex.I * y * (((x + n : ℝ) : ℂ))⁻¹)) atTop (𝓝 0) := by
      have b1 : Tendsto (fun n : ℕ => (((x + n : ℝ) : ℂ))⁻¹) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp t1)
        simpa [Function.comp_def] using this
      have b2 : Tendsto (fun n : ℕ => 1 + Complex.I * y * (((x + n : ℝ) : ℂ))⁻¹) atTop (𝓝 1) := by
        simpa using (b1.const_mul (Complex.I * y)).const_add 1
      have b3 := (continuousAt_clog (x := 1) (by simp)).tendsto.comp b2
      simpa [Function.comp_def] using b3
    have a5 := ((a4.add a1).sub ((Complex.continuous_ofReal.tendsto 0).comp a2)).sub a3
    simp only [Complex.ofReal_zero, sub_zero, add_zero] at a5
    refine a5.congr' ?_
    filter_upwards [hre] with n hn
    have hp : 0 < x + (n : ℝ) := by positivity
    have e1 := digamma_eq_log_add_tail hn
    have e2 : Complex.log (((x + n : ℝ) : ℂ) + Complex.I * y) = Real.log (x + n) + Complex.log (1 + Complex.I * y * (((x + n : ℝ) : ℂ))⁻¹) := by
      have hz : (((x + n : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      have hw : 1 + Complex.I * y * (((x + n : ℝ) : ℂ))⁻¹ ≠ 0 := fun h => by
        have := line_ne hp y 0
        simp only [Nat.cast_zero, neg_zero] at this
        apply this
        have h' := congrArg (fun w => w * (((x + n : ℝ)) : ℂ)) h
        simp only [zero_mul] at h'
        rw [← h', add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hz, mul_one]
      rw [← Complex.log_ofReal_mul hp hw, mul_add, mul_one, mul_comm (Complex.I * (y : ℂ)), ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    simp only [Function.comp]
    change _ = Complex.digamma _ - ((dg (x + n) : ℝ) : ℂ) - dgi (x + n) y
    rw [e1, e2]; unfold dg; push_cast; ring
  have h4 : G 0 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (h2 n).symm) h3
  have h5 : Complex.digamma (((x + (0 : ℕ) : ℝ) : ℂ) + Complex.I * y) - ((dg (x + (0 : ℕ)) : ℝ) : ℂ) - dgi (x + (0 : ℕ)) y = 0 := h4
  simp only [Nat.cast_zero, add_zero] at h5
  linear_combination h5

/-- The multiplier. -/
noncomputable def mm (q p : ℝ) : ℝ := (Complex.digamma (q + Complex.I * (p / 2 : ℝ))).re

lemma trm_re {x : ℝ} (hx : 0 < x) (y : ℝ) (n : ℕ) : (trm x y n).re = y ^ 2 / ((x + n) * ((x + n) ^ 2 + y ^ 2)) := by
  have h0 : 0 < x + n := by positivity
  have e : trm x y n = ((y ^ 2 / ((x + n) * ((x + n) ^ 2 + y ^ 2)) : ℝ) : ℂ) + ((y / ((x + n) ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I := by
    have h1 := den_ne hx y n
    have h2 : ((x : ℂ) + n) ≠ 0 := by exact_mod_cast h0.ne'
    have h3 : (((x : ℂ) + n) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (x + n) ^ 2 + y ^ 2).ne'
    unfold trm; push_cast
    field_simp
    linear_combination (-(y : ℂ) ^ 2 * (x + n)) * Complex.I_sq
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

/-- The terms of the multiplier. -/
noncomputable def mt (q p : ℝ) (n : ℕ) : ℝ := (p / 2) ^ 2 / ((q + n) * ((q + n) ^ 2 + (p / 2) ^ 2))

lemma mm_hasSum {q : ℝ} (hq : 0 < q) (p : ℝ) : HasSum (mt q p) (mm q p - dg q) := by
  have h := Complex.hasSum_re (summable_trm hq (p / 2)).hasSum
  unfold mm
  rw [digamma_line hq, Complex.add_re, Complex.ofReal_re, add_sub_cancel_left]
  refine h.congr_fun ?_ |> id
  intro n; exact (trm_re hq _ n).symm

lemma mt_nonneg {q : ℝ} (hq : 0 < q) (p : ℝ) (n : ℕ) : 0 ≤ mt q p n := by unfold mt; positivity

lemma mt_mono {q p p' : ℝ} (hq : 0 < q) (h0 : 0 ≤ p) (h : p ≤ p') (n : ℕ) : mt q p n ≤ mt q p' n := by
  have hx : 0 < q + n := by positivity
  have h2 : (p / 2) ^ 2 ≤ (p' / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  unfold mt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (p / 2) ^ 2 * ((q + n) * ((q + n) ^ 2 + (p' / 2) ^ 2)) + (q + n) ^ 3 * ((p' / 2) ^ 2 - (p / 2) ^ 2) = (p' / 2) ^ 2 * ((q + n) * ((q + n) ^ 2 + (p / 2) ^ 2)) := by ring
  nlinarith [mul_nonneg (pow_pos hx 3).le (sub_nonneg.2 h2)]

lemma mm_zero {q : ℝ} (hq : 0 < q) : mm q 0 = dg q := by
  have h := (mm_hasSum hq 0).unique (hasSum_zero.congr_fun fun n => by unfold mt; simp)
  linarith

/-- `m(p') - m(p)` is at least its first term. -/
lemma mm_first {q p p' : ℝ} (hq : 0 < q) (h0 : 0 ≤ p) (h : p ≤ p') : mt q p' 0 - mt q p 0 ≤ mm q p' - mm q p := by
  have h1 := (mm_hasSum hq p').sub (mm_hasSum hq p)
  have h2 := sum_le_hasSum {0} (fun n _ => sub_nonneg.2 (mt_mono hq h0 h n)) h1
  simp at h2; linarith

lemma mm_mono {q p p' : ℝ} (hq : 0 < q) (h0 : 0 ≤ p) (h : p ≤ p') : mm q p ≤ mm q p' := by
  linarith [mm_first hq h0 h, mt_mono hq h0 h 0]

lemma mm_lt {q p p' : ℝ} (hq : 0 < q) (h0 : 0 ≤ p) (h : p < p') : mm q p < mm q p' := by
  have h1 := mm_first hq h0 h.le
  have h2 : mt q p 0 < mt q p' 0 := by
    unfold mt
    simp only [Nat.cast_zero, add_zero]
    have h3 : (p / 2) ^ 2 < (p' / 2) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (pow_pos hq 3) (sub_pos.2 h3)]
  linarith

/-- A lower bound for the multiplier. -/
lemma mm_lower {q Q : ℝ} (hq : 0 < q) (hQ : 0 ≤ Q) : ∃ c : ℝ, 0 < c ∧ ∀ p, 0 ≤ p → p ≤ Q → c * p ^ 2 ≤ mm q p - dg q := by
  refine ⟨1 / (4 * (q * (q ^ 2 + (Q / 2) ^ 2))), by positivity, fun p h0 h1 => ?_⟩
  have h := mm_first hq le_rfl h0
  rw [mm_zero hq] at h
  refine le_trans ?_ h
  unfold mt
  simp only [Nat.cast_zero, add_zero]
  have h2 : (p / 2) ^ 2 ≤ (Q / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e : 1 / (4 * (q * (q ^ 2 + (Q / 2) ^ 2))) * p ^ 2 = (p / 2) ^ 2 / (q * (q ^ 2 + (Q / 2) ^ 2)) := by field_simp; ring
  rw [e]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, zero_pow, sub_zero]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

/-- The constant `c_q`. -/
noncomputable def cq (q : ℝ) : ℝ := 1 / 4 * ∑' k : ℕ, 1 / (q + k) ^ 3

lemma summable_cube {q : ℝ} (hq : 0 < q) (j : ℕ) : Summable fun k : ℕ => 1 / (q + k) ^ (j + 2) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) ((sum_inv_sq hq).1.mul_left (1 / q ^ j))
  rw [one_div_mul_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le (by linarith [k.cast_nonneg (α := ℝ)]) j) (by positivity)

/-- The multiplier near zero. -/
lemma mm_small {q : ℝ} (hq : 0 < q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, mm q p - dg q ≤ cq q * p ^ 2 ∧ cq q * p ^ 2 - C * p ^ 4 ≤ mm q p - dg q := by
  refine ⟨1 / 16 * ∑' k : ℕ, 1 / (q + k) ^ 5, mul_nonneg (by norm_num) (tsum_nonneg fun k => by positivity), fun p => ?_⟩
  have h3 := ((summable_cube hq 1).hasSum.mul_left (1 / 4)).mul_right (p ^ 2)
  have h5 := ((summable_cube hq 3).hasSum.mul_left (1 / 16)).mul_right (p ^ 4)
  have hx : ∀ k : ℕ, 0 < q + k := fun k => by positivity
  constructor
  · refine hasSum_le (fun k => ?_) (mm_hasSum hq p) h3
    have := hx k
    have e : 1 / 4 * (1 / (q + k) ^ (1 + 2)) * p ^ 2 = (p / 2) ^ 2 / ((q + k) * (q + k) ^ 2) := by field_simp; ring
    rw [e]; unfold mt
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; linarith [sq_nonneg (p / 2)])
  · refine hasSum_le (fun k => ?_) (h3.sub h5) (mm_hasSum hq p)
    have := hx k
    unfold mt
    rw [le_div_iff₀ (by positivity)]
    have e : (1 / 4 * (1 / (q + k) ^ (1 + 2)) * p ^ 2 - 1 / 16 * (1 / (q + k) ^ (3 + 2)) * p ^ 4) * ((q + k) * ((q + k) ^ 2 + (p / 2) ^ 2)) = (p / 2) ^ 2 - (p / 2) ^ 6 / (q + k) ^ 4 := by
      field_simp; ring
    rw [e]
    have : 0 ≤ (p / 2) ^ 6 / (q + k) ^ 4 := div_nonneg (by positivity) (by positivity)
    linarith

lemma cq_pos {q : ℝ} (hq : 0 < q) : 0 < cq q :=
  mul_pos (by norm_num) ((summable_cube hq 1).tsum_pos (fun k => by positivity) 0 (by positivity))

end PairingMeasurements.Wave
