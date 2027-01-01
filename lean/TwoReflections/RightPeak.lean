/-
"Two Reflections at Fixed Common Spin", the high end: the number `α` of `CAP.md`, Section 3: for fixed `p` the integral of `b^S` concentrates at `w = iπ`.
-/
import TwoReflections.RightBase
import TwoReflections.RightGaussInt

namespace TwoReflections.Right.Peak

open Complex MeasureTheory Set Filter Topology Sph

/-- `exp t · size` at the point `w = iπ + exp (-t) (x + iy)`. -/
noncomputable def big (t x y : ℝ) : ℝ := Real.exp t * size t (Real.exp (-t) * x) (Real.pi + Real.exp (-t) * y)

theorem big_eq (t x y : ℝ) : big t x y = Real.exp (2 * t) * (Real.cosh (Real.exp (-t) * x) - Real.cos (Real.exp (-t) * y)) +
    (Real.cosh (Real.exp (-t) * x) + Real.cos (Real.exp (-t) * y)) := by
  have e1 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.cos (Real.pi + Real.exp (-t) * y) = -Real.cos (Real.exp (-t) * y) := by rw [add_comm, Real.cos_add_pi]
  rw [big, size, e3, Real.cosh_eq t, Real.sinh_eq t, e1]
  linear_combination (Real.cosh (Real.exp (-t) * x) + Real.cos (Real.exp (-t) * y)) * e2

theorem exp_scale (t : ℝ) : Real.exp (2 * t) * Real.exp (-t) ^ 2 = 1 := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; simp

theorem big_ge {t x y : ℝ} (ht : 1 ≤ t) (hy : |Real.exp (-t) * y| ≤ Real.pi) : 2 + x ^ 2 / 2 + y ^ 2 / Real.pi ^ 2 ≤ big t x y ∧
    Real.cosh (Real.exp (-t) * x) ≤ 1 + Real.exp (-t) ^ 2 * big t x y ∧ Real.exp (-t) ^ 2 * y ^ 2 ≤ Real.pi ^ 2 := by
  have h1 := Sph.cosh_ge (Real.exp (-t) * x)
  have h2 := Real.cos_le_one_sub_mul_cos_sq hy
  have h3 := exp_scale t
  have h4 : 2 ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have hpi := Real.pi_pos
  set h := Real.exp (-t) with hh
  have hpos : 0 < h := Real.exp_pos _
  set E := Real.exp (2 * t) with hE
  set C := Real.cosh (h * x)
  set c := Real.cos (h * y)
  have k1 : x ^ 2 / 2 ≤ E * (C - 1) := by
    have := mul_le_mul_of_nonneg_left (show (h * x) ^ 2 / 2 ≤ C - 1 by linarith) (show 0 ≤ E by linarith)
    calc x ^ 2 / 2 = E * h ^ 2 * (x ^ 2 / 2) := by rw [h3, one_mul]
      _ = E * ((h * x) ^ 2 / 2) := by ring
      _ ≤ _ := this
  have k2 : y ^ 2 / Real.pi ^ 2 ≤ (E - 1) * (1 - c) := by
    have h5 : 2 / Real.pi ^ 2 * (h * y) ^ 2 ≤ 1 - c := by linarith
    have h6 : 0 ≤ 2 / Real.pi ^ 2 * (h * y) ^ 2 := by positivity
    have h7 : E / 2 * (2 / Real.pi ^ 2 * (h * y) ^ 2) ≤ (E - 1) * (1 - c) := mul_le_mul (by linarith) h5 h6 (by linarith)
    calc y ^ 2 / Real.pi ^ 2 = E * h ^ 2 * (y ^ 2 / Real.pi ^ 2) := by rw [h3, one_mul]
      _ = E / 2 * (2 / Real.pi ^ 2 * (h * y) ^ 2) := by ring
      _ ≤ _ := h7
  have hC : 0 ≤ C - 1 := by have := Real.one_le_cosh (h * x); linarith
  have hc : 0 ≤ 1 - c := by have := Real.cos_le_one (h * y); linarith
  have e : big t x y = 2 + E * (C - 1) + (E - 1) * (1 - c) + (C - 1) := by rw [big_eq]; ring
  refine ⟨by rw [e]; linarith, ?_, ?_⟩
  · have k3 : E * (C - 1) ≤ big t x y := by
      rw [e]; have := mul_nonneg (show 0 ≤ E - 1 by linarith) hc; linarith
    have := mul_le_mul_of_nonneg_left k3 (sq_nonneg h)
    have e2 : h ^ 2 * (E * (C - 1)) = C - 1 := by rw [← mul_assoc, mul_comm (h ^ 2), h3, one_mul]
    linarith
  · rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2

/-- The integrand in the new variables. -/
noncomputable def gg (S : ℕ) (k : ℝ) (z : ℂ) (t : ℝ) (v : ℝ × ℝ) : ℂ :=
  if Real.exp (-t) * v.2 ∈ Ioc (-Real.pi) Real.pi then
    cexp (-(I * k * ((Real.exp (-t) * v.2 : ℝ) : ℂ))) * Complex.cosh (((Real.exp (-t) * v.1 : ℝ) + (Real.exp (-t) * v.2 : ℝ) * I) / 2) ^ S * (big t v.1 v.2 : ℂ) ^ (-z)
  else 0

theorem norm_cosh_sq (x y : ℝ) : ‖Complex.cosh ((x + y * I) / 2)‖ ^ 2 ≤ Real.cosh x := by
  have h1 : ((‖Complex.cosh ((x + y * I) / 2)‖ ^ 2 : ℝ) : ℂ) = ((Real.cosh x + Real.cos y) / 2 : ℝ) := by
    push_cast
    rw [← Complex.mul_conj', ← Complex.cosh_conj, map_div₀, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I, map_ofNat]
    rw [Complex.cosh, Complex.cosh, Complex.cosh, Complex.cos]
    have e1 : cexp (((x : ℂ) + y * I) / 2) * cexp ((x + y * -I) / 2) = cexp x := by rw [← exp_add]; ring_nf
    have e2 : cexp (-(((x : ℂ) + y * I) / 2)) * cexp (-((x + y * -I) / 2)) = cexp (-x) := by rw [← exp_add]; ring_nf
    have e3 : cexp (((x : ℂ) + y * I) / 2) * cexp (-((x + y * -I) / 2)) = cexp (y * I) := by rw [← exp_add]; ring_nf
    have e4 : cexp (-(((x : ℂ) + y * I) / 2)) * cexp ((x + y * -I) / 2) = cexp (-y * I) := by rw [← exp_add]; ring_nf
    linear_combination (e1 + e2 + e3 + e4) / 4
  have h2 : ‖Complex.cosh ((x + y * I) / 2)‖ ^ 2 = (Real.cosh x + Real.cos y) / 2 := by exact_mod_cast h1
  have := Real.cos_le_one y
  have := Real.one_le_cosh x
  rw [h2]; linarith

theorem gg_bound {S : ℕ} (hS : 1 ≤ S) (k : ℝ) {z : ℂ} (hz : z.re = S / 2 + 1) : ∃ K : ℝ, ∀ t ≥ 1, ∀ v, ‖gg S k z t v‖ ≤ K * dom v := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  refine ⟨(1 + 2 * Real.pi ^ 2) ^ ((S : ℝ) / 2) * Real.pi ^ 2, fun t ht v => ?_⟩
  obtain ⟨x, y⟩ := v
  have hdom0 : 0 ≤ dom (x, y) := by unfold dom; positivity
  unfold gg
  split_ifs with hy
  swap
  · rw [norm_zero]; positivity
  obtain ⟨b1, b2, b3⟩ := big_ge (x := x) ht (abs_le.2 ⟨hy.1.le, hy.2⟩)
  dsimp only at hy b1 b2 b3 ⊢
  set P := big t x y
  have hP : 0 < P := lt_of_lt_of_le (by positivity) b1
  have hP2 : (1 + x ^ 2 + y ^ 2) ≤ Real.pi ^ 2 * P := by
    have : Real.pi ^ 2 * (2 + x ^ 2 / 2 + y ^ 2 / Real.pi ^ 2) = 2 * Real.pi ^ 2 + Real.pi ^ 2 * x ^ 2 / 2 + y ^ 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left b1 (sq_nonneg Real.pi)
    have h9 : 0 ≤ Real.pi ^ 2 - 9 := by nlinarith
    have h10 := mul_nonneg h9 (sq_nonneg x)
    linarith [sq_nonneg x]
  -- the factor `(1/P + e^{-2t})` is at most a constant times `1/(1+y²)`
  have hq : P⁻¹ + Real.exp (-t) ^ 2 ≤ (1 + 2 * Real.pi ^ 2) * (1 + y ^ 2)⁻¹ := by
    have hy1 : 0 < 1 + y ^ 2 := by positivity
    have q1 : P⁻¹ ≤ Real.pi ^ 2 * (1 + y ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hy1, inv_mul_le_iff₀ hP]; nlinarith [sq_nonneg x]
    have q2 : Real.exp (-t) ^ 2 ≤ (1 + Real.pi ^ 2) * (1 + y ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hy1]
      have : Real.exp (-t) ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
      nlinarith
    linarith
  have hnum : ‖Complex.cosh (((Real.exp (-t) * x : ℝ) + (Real.exp (-t) * y : ℝ) * I) / 2)‖ ^ S ≤ (1 + Real.exp (-t) ^ 2 * P) ^ ((S : ℝ) / 2) := by
    have h1 := (norm_cosh_sq (Real.exp (-t) * x) (Real.exp (-t) * y)).trans b2
    calc _ = (‖Complex.cosh (((Real.exp (-t) * x : ℝ) + (Real.exp (-t) * y : ℝ) * I) / 2)‖ ^ 2) ^ ((S : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have e0 : ‖cexp (-(I * k * ((Real.exp (-t) * y : ℝ) : ℂ)))‖ = 1 := by
    rw [show -(I * k * ((Real.exp (-t) * y : ℝ) : ℂ)) = ((-(k * (Real.exp (-t) * y)) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, e0, one_mul, norm_pow, norm_cpow_eq_rpow_re_of_pos hP, neg_re, hz]
  have hy1 : 1 ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
  have hinv : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1
  calc _ ≤ (1 + Real.exp (-t) ^ 2 * P) ^ ((S : ℝ) / 2) * P ^ (-((S : ℝ) / 2 + 1)) := by gcongr
    _ = (P⁻¹ + Real.exp (-t) ^ 2) ^ ((S : ℝ) / 2) * P⁻¹ := by
      rw [show (1 + Real.exp (-t) ^ 2 * P) = (P⁻¹ + Real.exp (-t) ^ 2) * P by field_simp, Real.mul_rpow (by positivity) hP.le, mul_assoc,
        ← Real.rpow_add hP, ← Real.rpow_neg_one]; ring_nf
    _ ≤ ((1 + 2 * Real.pi ^ 2) * (1 + y ^ 2)⁻¹) ^ ((S : ℝ) / 2) * (Real.pi ^ 2 * (1 + x ^ 2 + y ^ 2)⁻¹) := by
      gcongr
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hP]; linarith
    _ = (1 + 2 * Real.pi ^ 2) ^ ((S : ℝ) / 2) * Real.pi ^ 2 * (((1 + y ^ 2)⁻¹) ^ ((S : ℝ) / 2) * (1 + x ^ 2 + y ^ 2)⁻¹) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    _ ≤ (1 + 2 * Real.pi ^ 2) ^ ((S : ℝ) / 2) * Real.pi ^ 2 * ((1 + y ^ 2) ^ (-(1 / 2) : ℝ) * (1 + x ^ 2 + y ^ 2)⁻¹) := by
      gcongr
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
      have : (1 : ℝ) ≤ S := by exact_mod_cast hS
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hinv (by linarith)
    _ ≤ _ := by gcongr; exact le_dom x y

end TwoReflections.Right.Peak
