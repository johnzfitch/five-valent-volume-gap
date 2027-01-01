/-
The right end, part 8: the entire functions `Φ_n(z) = ∑ (-z)^l / (l! (l+n)!)` (Bessel functions of `2√z`), their derivatives, the recurrence, and the bounds
`z^i |Φ_n(z)| ≤ C_i` for `z ≥ 0`, uniformly in `n ≥ 2i`.
-/
import Mathlib

namespace PrescribedMean.Right

open Set Filter Topology

/-- `Φ_n`. -/
noncomputable def phi (n : ℕ) (z : ℝ) : ℝ := ∑' l : ℕ, (-z) ^ l / (l.factorial * (l + n).factorial)

theorem phi_term_le (n l : ℕ) (z : ℝ) : ‖(-z) ^ l / (l.factorial * (l + n).factorial : ℝ)‖ ≤ |z| ^ l / l.factorial := by
  rw [norm_div, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have : (1 : ℝ) ≤ (l + n).factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  gcongr
  exact le_mul_of_one_le_right (by positivity) this

theorem summable_phi (n : ℕ) (z : ℝ) : Summable fun l : ℕ => (-z) ^ l / (l.factorial * (l + n).factorial : ℝ) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |z|) fun l => phi_term_le n l z

theorem abs_phi_le_exp (n : ℕ) (z : ℝ) : |phi n z| ≤ Real.exp |z| := by
  have h := tsum_of_norm_bounded (Real.summable_pow_div_factorial |z|).hasSum fun l => phi_term_le n l z
  rwa [show ∑' l : ℕ, |z| ^ l / (l.factorial : ℝ) = Real.exp |z| by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]] at h

theorem hasDerivAt_phi (n : ℕ) (z : ℝ) : HasDerivAt (phi n) (-phi (n + 1) z) z := by
  let g : ℕ → ℝ → ℝ := fun l y => (-y) ^ l / (l.factorial * (l + n).factorial)
  let g' : ℕ → ℝ → ℝ := fun l y => -(l * (-y) ^ (l - 1)) / (l.factorial * (l + n).factorial)
  let u : ℕ → ℝ := fun l => l * (|z| + 1) ^ (l - 1) / l.factorial
  have hu : Summable u := by
    refine (summable_nat_add_iff 1).1 ((Real.summable_pow_div_factorial (|z| + 1)).congr fun l => ?_)
    simp only [u, Nat.factorial_succ, Nat.add_sub_cancel]; push_cast
    have : (l : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hz : z ∈ Metric.ball (0 : ℝ) (|z| + 1) := by simp
  have h := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu Metric.isOpen_ball (convex_ball (0 : ℝ) (|z| + 1)).isPreconnected
    (fun l y _ => (((hasDerivAt_neg y).pow l).div_const _).congr_deriv (by simp only [g']; ring))
    (fun l y hy => by
      have hy' : |y| ≤ |z| + 1 := by simpa using (Metric.mem_ball.1 hy).le
      simp only [g', u]
      rw [norm_div, norm_neg, norm_mul, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have : (1 : ℝ) ≤ (l + n).factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
      gcongr
      exact le_mul_of_one_le_right (by positivity) this)
    hz (summable_phi n z) hz
  refine h.congr_deriv ?_
  have hs : Summable fun l => g' l z := by
    refine (summable_nat_add_iff 1).1 ((summable_phi (n + 1) z).neg.congr fun l => ?_)
    simp only [g', Nat.factorial_succ, Nat.add_sub_cancel, show l + 1 + n = l + (n + 1) by ring]; push_cast
    have : (l : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hs.tsum_eq_zero_add, phi, ← tsum_neg]
  simp only [g', CharP.cast_eq_zero, zero_mul, neg_zero, zero_div, zero_add]
  refine tsum_congr fun l => ?_
  simp only [Nat.factorial_succ, Nat.add_sub_cancel, show l + 1 + n = l + (n + 1) by ring]; push_cast
  have : (l : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem continuous_phi (n : ℕ) : Continuous (phi n) := continuous_iff_continuousAt.2 fun z => (hasDerivAt_phi n z).continuousAt

theorem phi_at_zero (n : ℕ) : phi n 0 = 1 / n.factorial := by
  rw [phi, tsum_eq_single 0 fun l hl => by simp [hl]]; simp

/-- The recurrence. -/
theorem phi_rec (n : ℕ) (z : ℝ) : z * phi (n + 2) z = (n + 1) * phi (n + 1) z - phi n z := by
  have h1 := summable_phi (n + 2) z
  have h2 := ((summable_phi (n + 1) z).mul_left ((n : ℝ) + 1)).sub (summable_phi n z)
  have e : ((n : ℝ) + 1) * phi (n + 1) z - phi n z = ∑' l : ℕ, (((n : ℝ) + 1) * ((-z) ^ l / (l.factorial * (l + (n + 1)).factorial)) - (-z) ^ l / (l.factorial * (l + n).factorial)) := by
    rw [((summable_phi (n + 1) z).mul_left ((n : ℝ) + 1)).tsum_sub (summable_phi n z), tsum_mul_left]; rfl
  rw [e, h2.tsum_eq_zero_add, phi, ← tsum_mul_left]
  have e0 : ((n : ℝ) + 1) * ((-z) ^ 0 / ((0 : ℕ).factorial * (0 + (n + 1)).factorial)) - (-z) ^ 0 / ((0 : ℕ).factorial * (0 + n).factorial) = 0 := by
    rw [zero_add, zero_add, Nat.factorial_succ]; push_cast
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [Nat.factorial_zero, Nat.cast_one]; field_simp; ring
  rw [e0, zero_add]
  refine tsum_congr fun l => ?_
  rw [show l + (n + 2) = l + 1 + n + 1 by ring, show l + 1 + (n + 1) = l + 1 + n + 1 by ring, Nat.factorial_succ l, Nat.factorial_succ (l + 1 + n)]
  push_cast
  have a1 : (l : ℝ) + 1 ≠ 0 := by positivity
  have a2 : (l : ℝ) + 1 + n + 1 ≠ 0 := by positivity
  have a3 : (l.factorial : ℝ) ≠ 0 := by positivity
  have a4 : ((l + 1 + n).factorial : ℝ) ≠ 0 := by positivity
  field_simp; ring

theorem abs_phi_le {n : ℕ} {z : ℝ} (hz : 0 ≤ z) : |phi n z| ≤ 1 / n.factorial := by
  let e : ℝ → ℝ := fun z => phi n z ^ 2 + z * phi (n + 1) z ^ 2
  have hd : ∀ z, HasDerivAt e (-((2 * n + 1) * phi (n + 1) z ^ 2)) z := fun z => by
    have := ((hasDerivAt_phi n z).pow 2).add ((hasDerivAt_id z).mul ((hasDerivAt_phi (n + 1) z).pow 2))
    refine this.congr_deriv ?_
    have h := phi_rec n z
    simp only [id, Pi.pow_apply]; push_cast
    linear_combination (-2 * phi (n + 1) z) * h
  have ha : Antitone e := antitone_of_deriv_nonpos (fun z => (hd z).differentiableAt) fun z => by rw [(hd z).deriv]; have := sq_nonneg (phi (n + 1) z); nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h := ha hz
  have h2 : phi n z ^ 2 ≤ (1 / n.factorial) ^ 2 := by
    simp only [e, phi_at_zero, zero_mul, add_zero] at h
    nlinarith [mul_nonneg hz (sq_nonneg (phi (n + 1) z))]
  exact abs_le_of_sq_le_sq h2 (by positivity)

/-- The decay, uniformly in the order. -/
theorem phi_decay (i : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (m : ℕ) (z : ℝ), 0 ≤ z → z ^ i * |phi (m + 2 * i) z| * m.factorial ≤ C := by
  induction i with
  | zero =>
    refine ⟨1, zero_le_one, fun m z hz => ?_⟩
    have h := abs_phi_le (n := m) hz
    rw [le_div_iff₀ (by positivity)] at h
    simpa using h
  | succ i ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨(2 * i + 2) * C, by positivity, fun m z hz => ?_⟩
    have h1 := h (m + 1) z hz
    have h0 := h m z hz
    have e : z * phi (m + 2 * (i + 1)) z = ((m + 2 * i : ℕ) + 1) * phi (m + 1 + 2 * i) z - phi (m + 2 * i) z := by
      have := phi_rec (m + 2 * i) z
      rwa [show m + 2 * i + 2 = m + 2 * (i + 1) by ring, show m + 2 * i + 1 = m + 1 + 2 * i by ring] at this
    have hzi := pow_nonneg hz i
    have hm : (0 : ℝ) < m.factorial := by positivity
    have h2 : |z * phi (m + 2 * (i + 1)) z| ≤ ((m : ℝ) + 2 * i + 1) * |phi (m + 1 + 2 * i) z| + |phi (m + 2 * i) z| := by
      rw [e]; refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity)]; push_cast; exact le_rfl
    have h3 : ((m : ℝ) + 2 * i + 1) * (z ^ i * |phi (m + 1 + 2 * i) z| * m.factorial) ≤ (2 * i + 1) * C := by
      have h4 : z ^ i * |phi (m + 1 + 2 * i) z| * m.factorial * (m + 1) ≤ C := by
        rw [Nat.factorial_succ] at h1; push_cast at h1
        calc _ = z ^ i * |phi (m + 1 + 2 * i) z| * ((m + 1) * m.factorial) := by ring
          _ ≤ C := h1
      have h5 : (0 : ℝ) ≤ z ^ i * |phi (m + 1 + 2 * i) z| * m.factorial := by positivity
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      calc _ ≤ (2 * i + 1) * (z ^ i * |phi (m + 1 + 2 * i) z| * m.factorial * (m + 1)) := by nlinarith [mul_nonneg (mul_nonneg hi hm') h5]
        _ ≤ _ := by gcongr
    calc z ^ (i + 1) * |phi (m + 2 * (i + 1)) z| * m.factorial = z ^ i * |z * phi (m + 2 * (i + 1)) z| * m.factorial := by rw [abs_mul, abs_of_nonneg hz]; ring
      _ ≤ z ^ i * (((m : ℝ) + 2 * i + 1) * |phi (m + 1 + 2 * i) z| + |phi (m + 2 * i) z|) * m.factorial := by gcongr
      _ = ((m : ℝ) + 2 * i + 1) * (z ^ i * |phi (m + 1 + 2 * i) z| * m.factorial) + z ^ i * |phi (m + 2 * i) z| * m.factorial := by ring
      _ ≤ (2 * i + 1) * C + C := add_le_add h3 h0
      _ = _ := by ring

end PrescribedMean.Right
