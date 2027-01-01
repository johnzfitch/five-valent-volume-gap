/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: a solution whose singular coefficient at the
corner `w = 0` vanishes is a multiple of the regular solution.
-/
import PhaseRule.LinearTestSize

namespace PhaseRule.LinearTest

open Complex Filter Topology Set Metric

variable {δ : ℝ} {q Y h f g y : ℂ → ℂ}

theorem SingularAt.sub {m : ℕ} {a b : ℂ} (hf : SingularAt m f a) (hg : SingularAt m g b) : SingularAt m (fun w => f w - g w) (a - b) := by
  have := Tendsto.sub hf hg
  unfold SingularAt
  exact this.congr fun x => by rw [sub_div]

theorem SingularAt.congr {m : ℕ} {a : ℂ} (hf : SingularAt m f a) (h : EqOn g f Rp) : SingularAt m g a :=
  Tendsto.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [h (show (x : ℂ) ∈ Rp by simpa [Rp] using hx)]) hf

/-- The size of the singular part after division by `x^(1/2+m)`. -/
noncomputable def sq (m : ℕ) (x : ℝ) : ℝ := if m = 0 then -Real.log x else x ^ (-(2 * m : ℝ))

theorem sq_atTop (m : ℕ) : Tendsto (sq m) (𝓝[>] 0) atTop := by
  by_cases hm : m = 0
  · have : sq m = fun x => -Real.log x := by ext x; simp [sq, hm]
    rw [this]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  · have : sq m = fun x => x ^ (-(2 * m : ℝ)) := by ext x; simp [sq, hm]
    rw [this]
    have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    exact tendsto_rpow_neg_nhdsGT_zero (by linarith)

theorem sq_deriv (m : ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℝ, 0 < x → ∃ d, HasDerivAt (sq m) d x ∧ -(1 / 25 * x ^ (-(1 + 2 * m) : ℝ)) ≤ κ * d := by
  by_cases hm : m = 0
  · have : sq m = fun x => -Real.log x := by ext x; simp [sq, hm]
    rw [this]
    refine ⟨1 / 25, by norm_num, fun x hx => ⟨_, (Real.hasDerivAt_log hx.ne').neg, ?_⟩⟩
    rw [hm, show (-(1 + 2 * ((0 : ℕ) : ℝ))) = -1 by simp, Real.rpow_neg_one]; linarith
  · have : sq m = fun x => x ^ (-(2 * m : ℝ)) := by ext x; simp [sq, hm]
    rw [this]
    have h0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    refine ⟨1 / (50 * m), by positivity, fun x hx => ⟨_, Real.hasDerivAt_rpow_const (Or.inl hx.ne'), ?_⟩⟩
    rw [show -(2 * (m : ℝ)) - 1 = -(1 + 2 * m) by ring]
    apply le_of_eq; field_simp; ring

theorem re_inv_sq {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) : 1 / 25 ≤ ((z ^ 2)⁻¹).re := by
  have h1 : normSq (z - 1) ≤ 1 / 4 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (z - 1)]
  rw [normSq_apply] at h1
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1
  have h2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [_root_.sq, mul_re]; ring
  have h3 : normSq (z ^ 2) = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [map_pow, normSq_apply]; ring
  have h4 : 1 / 2 ≤ z.re := by nlinarith [mul_self_nonneg z.im]
  have h5 : z.re ≤ 3 / 2 := by nlinarith [mul_self_nonneg z.im]
  rw [inv_re, h2, h3, le_div_iff₀ (by positivity)]
  have h6 : z.re ^ 2 + z.im ^ 2 ≤ 9 / 4 := by nlinarith
  have h7 : 1 / 4 ≤ z.re ^ 2 - z.im ^ 2 := by nlinarith [mul_self_nonneg (z.re - 1 / 2)]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- A solution without a singular part has a vanishing Wronskian with the regular solution. -/
theorem wr_zero_of_singular {m : ℕ} (hY : IsReg m q Y h δ) (hy : Sol Om q y) (hs : SingularAt m y 0) {w₀ : ℂ} (hw₀ : w₀ ∈ Om) : wr Y y w₀ = 0 := by
  by_contra hW
  set W := wr Y y w₀ with hWdef
  have hδ := hY.pos
  obtain ⟨κ, hκ, hQ⟩ := sq_deriv m
  choose! d hd1 hd2 using hQ
  set r := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hx : ∀ x : ℝ, 0 < x → x ≤ r → (x : ℂ) ∈ Om ∧ ‖(x : ℂ)‖ < δ ∧ ‖(x : ℂ)‖ = x := fun x h1 h2 => by
    have h3 : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_of_nonneg h1.le]
    exact ⟨Or.inl (by simpa [Rp] using h1), by rw [h3]; linarith, h3⟩
  let v : ℝ → ℝ := fun x => (y x / Y x / W).re
  have hv : ∀ x, 0 < x → x ≤ r → HasDerivAt v (((x : ℂ) ^ (1 / 2 + (m : ℝ) : ℂ) * h x) ^ 2)⁻¹.re x := fun x h1 h2 => by
    obtain ⟨a1, a2, a3⟩ := hx x h1 h2
    have h3 := (hasDerivAt_quot hy hY.sol a1 (hY.ne a1 a2)).div_const W
    rw [hY.sol.wr_const hy isOpen_Om preconnected_Om a1 hw₀, hY.eq _ a1 a2] at h3
    convert h3.real_of_complex using 1
    rw [← hWdef]; congr 1; field_simp
  have hv2 : ∀ x, 0 < x → x ≤ r → 1 / 25 * x ^ (-(1 + 2 * m) : ℝ) ≤ (((x : ℂ) ^ (1 / 2 + (m : ℝ) : ℂ) * h x) ^ 2)⁻¹.re := fun x h1 h2 => by
    obtain ⟨a1, a2, a3⟩ := hx x h1 h2
    have e1 : (x : ℂ) ^ (1 / 2 + (m : ℝ) : ℂ) = ((x ^ (1 / 2 + (m : ℝ)) : ℝ) : ℂ) := by rw [ofReal_cpow h1.le]; push_cast; ring_nf
    have e2 : (x ^ (1 / 2 + (m : ℝ))) ^ 2 = x ^ ((1 + 2 * m) : ℝ) := by rw [← Real.rpow_mul_natCast h1.le]; norm_num; ring_nf
    rw [e1, mul_pow, mul_inv, ← ofReal_pow, e2, ← ofReal_inv, re_ofReal_mul, ← Real.rpow_neg h1.le, mul_comm]
    exact mul_le_mul_of_nonneg_left (re_inv_sq (hY.near _ a2)) (by positivity)
  have hmono : MonotoneOn (fun x => v x + κ * sq m x) (Ioc 0 r) := by
    have hd : ∀ x ∈ Ioc 0 r, HasDerivAt (fun x => v x + κ * sq m x) _ x := fun x hx => (hv x hx.1 hx.2).add ((hd1 x hx.1).const_mul κ)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 r) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx := interior_subset hx
    linarith [hv2 x hx.1 hx.2, hd2 x hx.1]
  set C := v r + κ * sq m r
  -- the quotient by the singular size tends to zero
  have hnorm : Tendsto (fun x : ℝ => v x / sq m x) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => 2 * ‖W‖⁻¹ * ‖y x / (((if m = 0 then -Real.log x else 1) * x ^ (1 / 2 - (m : ℝ)) : ℝ) : ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using hs.norm.const_mul (2 * ‖W‖⁻¹)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Ioc_mem_nhdsGT hr0, (sq_atTop m).eventually_gt_atTop 0] with x hx' hQ0
    obtain ⟨a1, a2, a3⟩ := hx x hx'.1 hx'.2
    have e1 : (if m = 0 then -Real.log x else 1) * x ^ (1 / 2 - (m : ℝ)) = sq m x * x ^ (1 / 2 + (m : ℝ)) := by
      unfold sq
      split_ifs with hm
      · simp [hm]
      · rw [one_mul, ← Real.rpow_add hx'.1]; ring_nf
    have hp : 0 < x ^ (1 / 2 + (m : ℝ)) := Real.rpow_pos_of_pos hx'.1 _
    have h3 := hY.lower a1 a2
    rw [a3] at h3
    have hYp : 0 < ‖Y x‖ := by linarith [mul_pos (one_half_pos (α := ℝ)) hp]
    rw [e1, Real.norm_eq_abs, abs_div, abs_of_pos hQ0, norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
    have h4 : |v x| ≤ ‖y x‖ / ‖Y x‖ * ‖W‖⁻¹ := (abs_re_le_norm _).trans (by rw [norm_div, norm_div, div_eq_mul_inv _ ‖W‖])
    have h5 : ‖y x‖ / ‖Y x‖ ≤ ‖y x‖ / (1 / 2 * x ^ (1 / 2 + (m : ℝ))) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h3
    calc |v x| / sq m x ≤ ‖y x‖ / (1 / 2 * x ^ (1 / 2 + (m : ℝ))) * ‖W‖⁻¹ / sq m x := by
          refine div_le_div_of_nonneg_right (h4.trans ?_) hQ0.le
          gcongr
      _ = _ := by field_simp
  have hC : Tendsto (fun x : ℝ => C / sq m x - κ) (𝓝[>] 0) (𝓝 (0 - κ)) := ((sq_atTop m).const_div_atTop C).sub_const κ
  have hle : (0 : ℝ) ≤ 0 - κ := by
    refine le_of_tendsto_of_tendsto hnorm hC ?_
    filter_upwards [Ioc_mem_nhdsGT hr0, (sq_atTop m).eventually_gt_atTop 0] with x hx' hQ0
    have h1 := hmono hx' ⟨hr0, le_rfl⟩ hx'.2
    simp only at h1
    rw [div_sub' hQ0.ne']
    exact div_le_div_of_nonneg_right (by linarith) hQ0.le
  linarith

/-- A solution without a singular part is a multiple of the regular solution. -/
theorem prop_of_singular {m : ℕ} (hq : DifferentiableOn ℂ q Om) (hY : IsReg m q Y h δ) (hy : Sol Om q y) (hs : SingularAt m y 0) :
    ∃ a : ℂ, EqOn y (fun w => a * Y w) Om := by
  have hδ := hY.pos
  have h1 : ((δ / 2 : ℝ) : ℂ) ∈ Om := Or.inl (by simp only [Rp, mem_ofPred_eq, ofReal_re]; positivity)
  have h2 : Y ((δ / 2 : ℝ) : ℂ) ≠ 0 := hY.ne h1 (by rw [norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
  have h3 : wr y Y ((δ / 2 : ℝ) : ℂ) = 0 := by
    have := wr_zero_of_singular hY hy hs h1
    unfold wr at this ⊢; linear_combination -this
  exact ⟨_, hy.prop_of_wr hY.sol isOpen_Om preconnected_Om hq h1 h2 h3⟩

end PhaseRule.LinearTest
