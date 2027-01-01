/-
The function `f` of display (24) at the integers: it increases strictly, and its increments decrease strictly. The two facts follow from
`f(x + 2) = f(x) + 1 / x + 1 / (x + 2)` and the monotonicity of `ψ`.
-/
import PhaseRule.Slope

namespace PhaseRule.IntegralCost

open Filter Topology PhaseRule.Slope

/-- `f(0) = 0` and `f(x) = ψ(x / 2) + γ + 1 / x`. -/
noncomputable def cost (x : ℕ) : ℝ := if x = 0 then 0 else (Complex.digamma ((x : ℂ) / 2)).re + Real.eulerMascheroniConstant + 1 / x

theorem cost_eq {x : ℕ} (hx : 1 ≤ x) : cost x = dg (x / 2) + Real.eulerMascheroniConstant + 1 / x := by
  rw [cost, ite_eq_right (by omega), dg]
  push_cast
  rfl

theorem dg_mono {x y : ℝ} (hx : 0 < x) (hxy : x < y) : dg x ≤ dg y := by
  have hy := hx.trans hxy
  rw [dg, dg, PhaseAux.digamma_ofReal hx, PhaseAux.digamma_ofReal hy, Complex.ofReal_re, Complex.ofReal_re]
  exact (Real.convexOn_log_Gamma.le_slope_of_hasDerivAt hx hy hxy (PhaseAux.hasDerivAt_log_Gamma hx)).trans
    (Real.convexOn_log_Gamma.slope_le_of_hasDerivAt hx hy hxy (PhaseAux.hasDerivAt_log_Gamma hy))

theorem cost_add_two {x : ℕ} (hx : 1 ≤ x) : cost (x + 2) = cost x + 1 / x + 1 / (x + 2) := by
  have h0 : (0 : ℝ) < x := by exact_mod_cast hx
  rw [cost_eq hx, cost_eq (by omega)]
  push_cast
  rw [show ((x : ℝ) + 2) / 2 = x / 2 + 1 by ring, dg_add_one (by positivity)]
  field_simp
  ring

/-- The increment. -/
noncomputable def inc (x : ℕ) : ℝ := cost (x + 1) - cost x

theorem inc_add {x : ℕ} (hx : 1 ≤ x) : inc x + inc (x + 1) = 1 / x + 1 / (x + 2) := by
  rw [inc, inc, cost_add_two hx]
  ring

theorem inc_bound {x : ℕ} (hx : 1 ≤ x) : |inc x| ≤ 2 / x := by
  have h0 : (0 : ℝ) < x := by exact_mod_cast hx
  have h1 := dg_mono (x := x / 2) (y := (x + 1) / 2) (by positivity) (by linarith)
  have h2 := dg_mono (x := (x + 1) / 2) (y := x / 2 + 1) (by positivity) (by linarith)
  rw [dg_add_one (by positivity)] at h2
  have h3 : (1 : ℝ) / (x / 2) = 2 / x := by field_simp
  have h4 : (2 : ℝ) / x = 1 / x + 1 / x := by ring
  have h5 : (0 : ℝ) < 1 / x := by positivity
  have h6 : (0 : ℝ) < 1 / (x + 1) := by positivity
  have h7 : (1 : ℝ) / (x + 1) ≤ 1 / x := one_div_le_one_div_of_le h0 (by linarith)
  rw [inc, cost_eq hx, cost_eq (by omega), abs_le]
  push_cast
  constructor <;> linarith

theorem tendsto_inc : Tendsto inc atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (2 : ℝ) / x) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact inc_bound hx

/-- A sequence with limit zero which decreases in steps of two is positive. -/
theorem pos_of_steps {u : ℕ → ℝ} (h : ∀ x, 1 ≤ x → u (x + 2) < u x) (h0 : Tendsto u atTop (𝓝 0)) {x : ℕ} (hx : 1 ≤ x) : 0 < u x := by
  have h1 : Antitone fun n : ℕ => u (x + 2 + 2 * n) := antitone_nat_of_succ_le fun n => (h (x + 2 + 2 * n) (by omega)).le
  have h2 : Tendsto (fun n : ℕ => u (x + 2 + 2 * n)) atTop (𝓝 0) :=
    h0.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ x + 2 + 2 * n)) tendsto_id)
  exact (h1.le_of_tendsto h2 0).trans_lt (h x hx)

theorem inc_pos {x : ℕ} (hx : 1 ≤ x) : 0 < inc x := by
  refine pos_of_steps (fun x hx => ?_) tendsto_inc hx
  have h0 : (0 : ℝ) < x := by exact_mod_cast hx
  have h1 := inc_add hx
  have h2 := inc_add (x := x + 1) (by omega)
  push_cast at h2
  have h3 : (1 : ℝ) / (x + 1) < 1 / x := one_div_lt_one_div_of_lt h0 (by linarith)
  have h4 : (1 : ℝ) / (x + 1 + 2) < 1 / (x + 2) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have h5 : inc (x + 1 + 1) = inc (x + 2) := rfl
  linarith

theorem inc_lt {x : ℕ} (hx : 1 ≤ x) : inc (x + 1) < inc x := by
  have h := pos_of_steps (u := fun x => inc x - inc (x + 1)) (fun x hx => ?_)
    (by simpa using tendsto_inc.sub (tendsto_inc.comp (tendsto_add_atTop_nat 1))) hx
  · linarith
  · have h0 : (0 : ℝ) < x := by exact_mod_cast hx
    have h1 := inc_add hx
    have h2 := inc_add (x := x + 1) (by omega)
    have h3 := inc_add (x := x + 2) (by omega)
    push_cast at h2 h3
    have conv : ∀ y : ℝ, 0 < y → 0 < 1 / y - 2 * (1 / (y + 1)) + 1 / (y + 2) := fun y hy => by
      have : 1 / y - 2 * (1 / (y + 1)) + 1 / (y + 2) = 2 / (y * (y + 1) * (y + 2)) := by field_simp; ring
      rw [this]
      positivity
    have h4 := conv x h0
    have h5 := conv (x + 2) (by linarith)
    have h6 : inc (x + 1 + 1) = inc (x + 2) := rfl
    have h7 : (x : ℝ) + 1 + 2 = x + 2 + 1 := by ring
    rw [h7] at h2
    change inc (x + 2) - inc (x + 2 + 1) < inc x - inc (x + 1)
    linarith

theorem cost_strictMono {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) : cost x < cost y := by
  induction y, hxy using Nat.le_induction with
  | base => have := inc_pos hx; rw [inc] at this; simpa using this
  | succ y hy ih => have := inc_pos (x := y) (by omega); rw [inc] at this; linarith

theorem inc_anti {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) : inc y < inc x := by
  induction y, hxy using Nat.le_induction with
  | base => exact inc_lt hx
  | succ y hy ih => exact (inc_lt (by omega)).trans ih

/-- At a fixed sum the smallest value is at the end `1`. -/
theorem cost_end_lt {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : cost 1 + cost (a + b - 1) < cost a + cost b := by
  induction a, ha using Nat.le_induction generalizing b with
  | base =>
    have h := inc_anti (x := 1) (y := b) le_rfl (by omega)
    rw [inc, inc] at h
    rw [show 2 + b - 1 = b + 1 by omega]
    linarith
  | succ a ha ih =>
    have h := inc_anti (x := a) (y := b) (by omega) (by omega)
    have h1 := ih (b := b + 1) (by omega)
    rw [inc, inc] at h
    rw [show a + 1 + b - 1 = a + (b + 1) - 1 by omega]
    linarith

theorem cost_one : cost 1 = 1 - 2 * Real.log 2 := by
  rw [cost_eq le_rfl, Nat.cast_one, dg_half]
  ring

theorem cost_one_neg : cost 1 < 0 := by
  rw [cost_one]
  have := Real.log_two_gt_d9
  linarith

end PhaseRule.IntegralCost
