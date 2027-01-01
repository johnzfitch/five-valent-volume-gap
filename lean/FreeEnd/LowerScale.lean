/-
The lower bound of `form_limit`, part 16: the long rectangle `b < s < T` with `b = √L`, `T = L - √L`, rescaled to the unit interval; the
small quantities; limits of double integrals.
-/
import FreeEnd.LowerBessel
import FreeEnd.LowerLeft

namespace FreeEnd.Lower.Scale

open MeasureTheory Set HalfStrip FreeEnd.Upper FreeEnd.Lower.Energy FreeEnd.Lower.Sum FreeEnd.Lower.Green Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-! ### The small quantities -/

theorem sqrt_facts {y : ℝ} (hy : 16 ≤ y) : 4 ≤ √y ∧ √y * √y = y ∧ 4 * √y ≤ y := by
  have h1 : 4 ≤ √y := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := Real.mul_self_sqrt (show 0 ≤ y by linarith)
  exact ⟨h1, h2, by nlinarith⟩

theorem lim_exp : Tendsto (fun y : ℝ => Real.exp (-√y)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_sqrt_atTop

theorem lim_inv : Tendsto (fun y : ℝ => 1 / √y) atTop (𝓝 0) := Real.tendsto_sqrt_atTop.const_div_atTop 1

theorem lim_left : Tendsto (fun y : ℝ => √(√y / y) + Real.exp (√y - y)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => √(1 / √y) + Real.exp (-√y)) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).comp lim_inv).add lim_exp
    simpa using this
  refine squeeze_zero' (.of_forall fun y => by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with y hy
  obtain ⟨a1, a2, a3⟩ := sqrt_facts hy
  refine add_le_add (Real.sqrt_le_sqrt (le_of_eq ?_)) (Real.exp_le_exp.2 (by linarith))
  have h0 : √y ≠ 0 := by linarith
  rw [div_eq_div_iff (by linarith) h0]; linarith

theorem lim_right : Tendsto (fun y : ℝ => √((y - (y - √y) + 2) * (1 / y + y * Real.exp (-(y - √y)) ^ 2)) + Real.exp (y - √y - y)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => √(9 * (1 / √y)) + Real.exp (-√y)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => 9 * (1 / √y)) atTop (𝓝 0) := by simpa using lim_inv.const_mul 9
    have := ((Real.continuous_sqrt.tendsto 0).comp h2).add lim_exp
    simpa using this
  refine squeeze_zero' (.of_forall fun y => by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with y hy
  obtain ⟨a1, a2, a3⟩ := sqrt_facts hy
  have hy0 : 0 < y := by linarith
  refine add_le_add (Real.sqrt_le_sqrt ?_) (le_of_eq (by congr 1; ring))
  have h2 : Real.exp (-(y - √y)) ^ 2 ≤ Real.exp (-y) := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h3 : Real.exp (-y) * y ^ 2 ≤ 2 := by
    have h4 := Real.quadratic_le_exp_of_nonneg hy0.le
    have h5 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-y)]
  have h4 : y * Real.exp (-(y - √y)) ^ 2 ≤ 2 / y := by
    rw [le_div_iff₀ hy0]
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg y)]
  have h5 : 1 / y + y * Real.exp (-(y - √y)) ^ 2 ≤ 3 / y := by
    have : (3 : ℝ) / y = 1 / y + 2 / y := by ring
    linarith
  calc _ ≤ (3 * √y) * (3 / y) := mul_le_mul (by linarith) h5 (by positivity) (by positivity)
    _ = _ := by
      have h0 : √y ≠ 0 := by linarith
      field_simp; nlinarith

theorem lim_mass (C : ℝ) : Tendsto (fun y : ℝ => C * (1 + 2 * √y) / (y - 2 * √y)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => |C| * (6 * (1 / √y))) atTop (𝓝 0) := by simpa using (lim_inv.const_mul 6).const_mul |C|
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with y hy
  obtain ⟨a1, a2, a3⟩ := sqrt_facts hy
  have h2 : 0 < y - 2 * √y := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos h2, abs_of_pos (by linarith : 0 < 1 + 2 * √y), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [mul_one_div, div_le_div_iff₀ h2 (by linarith)]
  nlinarith

/-! ### The rescaled function -/

/-- The function on the unit interval. -/
noncomputable def uu (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  F (√(len c) + (len c - √(len c) - √(len c)) * p.1, p.2)

theorem continuous_uu (c : ℝ) {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Continuous (uu c F) := by unfold uu; fun_prop

theorem uu_mem {c x : ℝ} (hy : 16 ≤ len c) (hx : x ∈ Icc (0 : ℝ) 1) :
    √(len c) + (len c - √(len c) - √(len c)) * x ∈ Icc (√(len c)) (len c - √(len c)) := by
  obtain ⟨a1, a2, a3⟩ := sqrt_facts hy
  constructor <;> nlinarith [hx.1, hx.2]

/-- The mass on the long rectangle. -/
theorem uu_mass (c : ℝ) {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hy : 16 ≤ len c) :
    (len c - 2 * √(len c)) * ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..Real.pi, uu c F (x, t) ^ 2 =
      ∫ p in Ioc (√(len c)) (len c - √(len c)) ×ˢ Ioo 0 Real.pi, F p ^ 2 := by
  obtain ⟨a1, a2, a3⟩ := sqrt_facts hy
  rw [(iter (f := fun p => F p ^ 2) (by fun_prop) (by linarith)).2]
  have h1 := intervalIntegral.mul_integral_comp_mul_add (a := 0) (b := 1) (f := fun s => ∫ t in (0 : ℝ)..Real.pi, F (s, t) ^ 2)
    (len c - √(len c) - √(len c)) (√(len c))
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at h1
  rw [← h1, show len c - 2 * √(len c) = len c - √(len c) - √(len c) by ring]
  congr 1
  exact intervalIntegral.integral_congr fun x _ => by simp only [uu, add_comm (√(len c))]

/-! ### Limits of double integrals -/

theorem dbl {G : ℕ → ℝ × ℝ → ℝ} {G₀ : ℝ × ℝ → ℝ} (hG : ∀ k, Continuous (G k)) {M : ℝ}
    (hM : ∀ᶠ k in atTop, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 Real.pi, |G k p| ≤ M)
    (hl : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 Real.pi, Tendsto (fun k => G k p) atTop (𝓝 (G₀ p))) :
    Tendsto (fun k => ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..Real.pi, G k (x, t)) atTop (𝓝 (∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..Real.pi, G₀ (x, t))) := by
  have hpi := Real.pi_pos
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M * Real.pi) (.of_forall fun k => ?_) ?_
    intervalIntegrable_const (.of_forall fun x hx => ?_)
  · have := hG k
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _ : Continuous _).aestronglyMeasurable
  · filter_upwards [hM] with k hk
    refine .of_forall fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (f := fun t => G k (x, t)) (C := M) fun t ht => by
      rw [uIoc_of_le hpi.le] at ht
      exact hk (x, t) ⟨⟨hx.1.le, hx.2⟩, ht.1.le, ht.2⟩
    rwa [sub_zero, abs_of_pos hpi] at this
  · rw [uIoc_of_le zero_le_one] at hx
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) (.of_forall fun k => ?_) ?_
      intervalIntegrable_const (.of_forall fun t ht => ?_)
    · have := hG k
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [hM] with k hk
      refine .of_forall fun t ht => ?_
      rw [uIoc_of_le hpi.le] at ht
      exact hk (x, t) ⟨⟨hx.1.le, hx.2⟩, ht.1.le, ht.2⟩
    · rw [uIoc_of_le hpi.le] at ht
      exact hl (x, t) ⟨⟨hx.1.le, hx.2⟩, ht.1.le, ht.2⟩

/-- The coefficient as a double integral. -/
theorem coef_eq (u : ℝ × ℝ → ℝ) (q : ℕ × ℕ) : coef m dn lam u q =
    ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..Real.pi, u (x, t) * Real.sin (q.1 / 2 * t) * md (leftFree m dn q.1) (kk m dn lam q) x := by
  unfold coef mom
  exact intervalIntegral.integral_congr fun x _ => by simp only [intervalIntegral.integral_mul_const]

/-! ### The modes at the ends -/

theorem md'_zero {q : ℕ × ℕ} (h : leftFree m dn q.1) : md' (leftFree m dn q.1) (kk m dn lam q) 0 = 0 := by
  simp [md', h]

theorem md'_one {q : ℕ × ℕ} (h : rightFree lam q.1) : md' (leftFree m dn q.1) (kk m dn lam q) 1 = 0 := by
  by_cases hl : leftFree m dn q.1
  · have : kk m dn lam q = q.2 := by simp [kk, offset, hl, h]
    simp only [md', hl, ite_true, this, mul_one]
    rw [mul_comm Real.pi, Real.sin_nat_mul_pi]; simp
  · have h1 : kk m dn lam q = q.2 + 1 / 2 := by simp [kk, offset, hl, h]
    simp only [md', hl, ite_false, h1, mul_one]
    rw [Real.cos_eq_zero_iff.2 ⟨q.2, by push_cast; ring⟩, mul_zero]

end FreeEnd.Lower.Scale
