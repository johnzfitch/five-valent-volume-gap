/-
The lower bound of `form_limit`, part 9: near `s = 0` the test functions are `O(s^{1/4})`, uniformly up to both corners. The slices of `F_t` are
bounded, so a shift of `t` by `√s` away from the corner `(0, π)` costs `s^{1/4}`; at the shifted point the double primitive is small.
-/
import FreeEnd.LowerEnergy

namespace FreeEnd.Lower.Corner

open MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Lower.Calc FreeEnd.Lower.Pot FreeEnd.Lower.Energy

/-! ### Powers -/

theorem amgm {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ θ) (h2 : θ ≤ 2) : x ^ θ * y ^ (2 - θ) ≤ x ^ 2 + y ^ 2 := by
  have hM : 0 < max x y := lt_max_of_lt_left hx
  have h1 := Real.rpow_le_rpow hx.le (le_max_left x y) h0
  have h3 := Real.rpow_le_rpow hy.le (le_max_right x y) (sub_nonneg.2 h2)
  have h4 : max x y ^ θ * max x y ^ (2 - θ) = max x y ^ 2 := by
    rw [← Real.rpow_add hM, add_sub_cancel]; exact_mod_cast Real.rpow_natCast (max x y) 2
  refine (mul_le_mul h1 h3 (by positivity) (by positivity)).trans (h4.le.trans ?_)
  rcases max_choice x y with h | h <;> rw [h] <;> nlinarith [sq_nonneg x, sq_nonneg y]

theorem gen {x y a b θ : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ θ) (h2 : θ ≤ 2) :
    x ^ a * y ^ b / (x ^ 2 + y ^ 2) ^ 2 ≤ x ^ (a - 2 * θ) * y ^ (b - 4 + 2 * θ) := by
  rw [div_le_iff₀ (by positivity)]
  have h1 := pow_le_pow_left₀ (by positivity) (amgm hx hy h0 h2) 2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
  have e1 : x ^ a = x ^ (a - 2 * θ) * (x ^ θ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]; congr 1; push_cast; ring
  have e2 : y ^ b = y ^ (b - 4 + 2 * θ) * (y ^ (2 - θ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]; congr 1; push_cast; ring
  rw [e1, e2]; ring

/-- The singular part of the potential at a corner. -/
noncomputable def cn (x y : ℝ) : ℝ := x * y / (x ^ 2 + y ^ 2) ^ 2

theorem cn_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ cn x y := by unfold cn; positivity

theorem cn_sqrt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : cn x y * √y ≤ x ^ (-(3 / 4) : ℝ) * y ^ (-(3 / 4) : ℝ) := by
  have h := gen (a := 1) (b := 3 / 2) (θ := 7 / 8) hx hy (by norm_num) (by norm_num)
  norm_num at h ⊢
  refine le_trans (le_of_eq ?_) h
  have e : y ^ (3 / 2 : ℝ) = y * √y := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one]
  rw [e, cn]; ring

theorem cn_far {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : √x ≤ y) : cn x y ≤ x ^ (-(3 / 4) : ℝ) * y ^ (-(3 / 4) : ℝ) := by
  have h1 := gen (a := 1) (b := 1) (θ := 5 / 8) hx hy (by norm_num) (by norm_num)
  rw [Real.rpow_one, Real.rpow_one] at h1
  refine h1.trans ?_
  have e1 : x ^ (1 - 2 * (5 / 8) : ℝ) = x ^ (-(3 / 4) : ℝ) * √x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
  have e2 : y ^ (-(3 / 4) : ℝ) = y ^ (1 - 4 + 2 * (5 / 8) : ℝ) * y := by
    nth_rewrite 3 [← Real.rpow_one y]
    rw [← Real.rpow_add hy]; norm_num
  rw [e1, e2]
  have h3 : 0 ≤ x ^ (-(3 / 4) : ℝ) * y ^ (1 - 4 + 2 * (5 / 8) : ℝ) := by positivity
  nlinarith

theorem cn_quarter {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : cn x y * x ^ (1 / 4 : ℝ) ≤ x ^ (-(7 / 8) : ℝ) * y ^ (-(7 / 8) : ℝ) := by
  have h := gen (a := 5 / 4) (b := 1) (θ := 17 / 16) hx hy (by norm_num) (by norm_num)
  norm_num at h ⊢
  refine le_trans (le_of_eq ?_) h
  have e : x ^ (5 / 4 : ℝ) = x * x ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hx, Real.rpow_one]
  rw [e, cn]; ring

/-! ### The dominating functions -/

noncomputable def dd (a : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ (-a) * (p.2 ^ (-a) + (Real.pi - p.2) ^ (-a))

theorem dd_t {a : ℝ} (ha : a < 1) : IntegrableOn (fun t : ℝ => t ^ (-a) + (Real.pi - t) ^ (-a)) (Ioo 0 Real.pi) := by
  have hp := Real.pi_pos
  have r1 : IntegrableOn (fun x : ℝ => x ^ (-a)) (Ioo 0 Real.pi) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Real.pi) (r := -a) (by linarith)).comp_sub_left Real.pi
  rw [sub_zero, sub_self] at h
  exact r1.add (((intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).1 h.symm).mono_set Ioo_subset_Ioc_self)

theorem dd_int {a : ℝ} (ha : a < 1) {s : ℝ} (hs : 0 ≤ s) : IntegrableOn (dd a) (Ioc 0 s ×ˢ Ioo 0 Real.pi) := by
  have r1 : IntegrableOn (fun x : ℝ => x ^ (-a)) (Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  unfold IntegrableOn
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact Integrable.mul_prod r1 (dd_t ha)

theorem dd_nonneg (a : ℝ) {p : ℝ × ℝ} (hp : p ∈ strip) : 0 ≤ dd a p := by
  have h1 : 0 < p.1 := hp.1
  have h2 := hp.2.1
  have h3 : 0 < Real.pi - p.2 := sub_pos.2 hp.2.2
  unfold dd; positivity

theorem dd_value {s : ℝ} (hs : 0 ≤ s) : ∫ p in Ioc 0 s ×ˢ Ioo 0 Real.pi, dd (3 / 4) p =
    4 * s ^ (1 / 4 : ℝ) * ∫ t in Ioo 0 Real.pi, (t ^ (-(3 / 4) : ℝ) + (Real.pi - t) ^ (-(3 / 4) : ℝ)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  unfold dd
  rw [integral_prod_mul (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) fun t : ℝ => t ^ (-(3 / 4) : ℝ) + (Real.pi - t) ^ (-(3 / 4) : ℝ),
    ← intervalIntegral.integral_of_le hs, integral_rpow (.inl (by norm_num)), show (-(3 / 4 : ℝ) + 1) = 1 / 4 by norm_num, Real.zero_rpow (by norm_num)]
  ring

/-! ### The potential near the corners -/

theorem sinh_le {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hd : ∀ x, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := fun x =>
    (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv (by simp)
  have h : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
  have := h (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simp at this
  exact this

theorem gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyp : y ≤ Real.pi) : (x ^ 2 + y ^ 2) / 5 ≤ Real.cosh x - Real.cos y := by
  have h1 : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
    have h1 : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.2 (by linarith)
    have h2 := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, Real.cosh_sq] at h2
    nlinarith
  have h2 : Real.cos y ≤ 1 - 2 / Real.pi ^ 2 * y ^ 2 := Real.cos_le_one_sub_mul_cos_sq (by rw [abs_of_pos hy]; exact hyp)
  have h3 : 1 / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [Real.pi_lt_d2, Real.pi_pos]
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg y), sq_nonneg x]

/-- The constant of the bound near the corners. -/
noncomputable def kS (m n S : ℝ) : ℝ := 25 / 2 * Real.cosh S * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|)

theorem kS_nonneg (m n S : ℝ) : 0 ≤ kS m n S := by have := Real.cosh_pos S; unfold kS; positivity

theorem pot_corner (m n : ℝ) {S : ℝ} {p : ℝ × ℝ} (hp : p ∈ strip) (hS : p.1 ≤ S) :
    |potential m n 0 0 p| ≤ kS m n S * (cn p.1 p.2 + cn p.1 (Real.pi - p.2)) := by
  have x0 : 0 < p.1 := hp.1
  have y0 := hp.2.1
  have t0 : 0 < Real.pi - p.2 := sub_pos.2 hp.2.2
  have g1 := gap x0 y0 hp.2.2.le
  have g2 := gap x0 t0 (by linarith)
  rw [Real.cos_pi_sub, sub_neg_eq_add] at g2
  have hC : Real.sinh p.1 ≤ p.1 * Real.cosh S :=
    (sinh_le x0.le).trans (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 (by rw [abs_of_pos x0]; exact hS.trans (le_abs_self _))) x0.le)
  have hs0 : 0 ≤ Real.sinh p.1 := Real.sinh_nonneg_iff.2 x0.le
  have hsin : 0 ≤ Real.sin p.2 := Real.sin_nonneg_of_nonneg_of_le_pi y0.le hp.2.2.le
  have s1 : Real.sin p.2 ≤ p.2 := Real.sin_le y0.le
  have s2 : Real.sin p.2 ≤ Real.pi - p.2 := by rw [← Real.sin_pi_sub]; exact Real.sin_le t0.le
  have hcS := Real.cosh_pos S
  have key : ∀ a y Z : ℝ, 0 < y → Real.sin p.2 ≤ y → (p.1 ^ 2 + y ^ 2) / 5 ≤ Z →
      Real.sinh p.1 * Real.sin p.2 / 2 * |a / Z ^ 2| ≤ 25 / 2 * Real.cosh S * |a| * cn p.1 y := fun a y Z hy hsy hZ => by
    have k0 : 0 < p.1 ^ 2 + y ^ 2 := by positivity
    have k1 : 1 / Z ^ 2 ≤ 25 / (p.1 ^ 2 + y ^ 2) ^ 2 := by
      rw [div_le_div_iff₀ (by have : 0 < Z := by linarith
                              positivity) (by positivity)]
      nlinarith
    have k2 : Real.sinh p.1 * Real.sin p.2 ≤ p.1 * Real.cosh S * y := mul_le_mul hC hsy hsin (by positivity)
    rw [abs_div, abs_of_nonneg (sq_nonneg Z)]
    calc _ = Real.sinh p.1 * Real.sin p.2 * (1 / Z ^ 2) * (|a| / 2) := by ring
      _ ≤ p.1 * Real.cosh S * y * (25 / (p.1 ^ 2 + y ^ 2) ^ 2) * (|a| / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul k2 k1 (by positivity) (by positivity)) (by positivity)
      _ = _ := by unfold cn; ring
  have k1 := key (1 - 4 * m ^ 2) p.2 _ y0 s1 g1
  have k2 := key (4 * n ^ 2 - 1) (Real.pi - p.2) _ t0 s2 g2
  have e : potential m n 0 0 p = Real.sinh p.1 * Real.sin p.2 / 2 *
      ((1 - 4 * m ^ 2) / (Real.cosh p.1 - Real.cos p.2) ^ 2 + (4 * n ^ 2 - 1) / (Real.cosh p.1 + Real.cos p.2) ^ 2) := by
    simp only [potential]; congr 1; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sinh p.1 * Real.sin p.2 / 2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  refine (add_le_add k1 k2).trans ?_
  have c1 := cn_nonneg x0 y0
  have c2 := cn_nonneg x0 t0
  have n1 : 0 ≤ 25 / 2 * Real.cosh S * |1 - 4 * m ^ 2| * cn p.1 (Real.pi - p.2) := by positivity
  have n2 : 0 ≤ 25 / 2 * Real.cosh S * |4 * n ^ 2 - 1| * cn p.1 p.2 := by positivity
  unfold kS
  linarith

end FreeEnd.Lower.Corner
