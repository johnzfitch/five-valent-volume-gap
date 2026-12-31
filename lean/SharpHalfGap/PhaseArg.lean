/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 4: the function
`S(r) = ∑ (arctan(r/n) - r/n)`, its continuity and its Taylor bound, and the products
`P_n = ∏ (1 + i r/j)` with `P_n = b exp(i r H_n) + O(1/n)`, `arg b = S(r)`.
-/
import SharpHalfGap.PhaseLeft
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace SharpHalfGap

open Finset Filter Topology

/-- `S(r)`, the same series as `phaseS`. -/
noncomputable def sS (r : ℝ) : ℝ := ∑' n : ℕ, (Real.arctan (r / (n + 1)) - r / (n + 1))

lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hf : ∀ x, HasDerivAt f (f' x) x)
    (h' : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(hf y).deriv]; rw [interior_Ici] at hy; exact h' y (le_of_lt hy))
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  rwa [h0] at this

/-- `x - x³/3 ≤ arctan x ≤ x - x³/3 + x⁵/5` and `arctan x ≤ x`, for `x ≥ 0`. -/
lemma arctan_bounds {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x ∧ x - x ^ 3 / 3 ≤ Real.arctan x ∧
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  have h1 := nonneg_of_deriv_nonneg (f := fun y => y - Real.arctan y)
    (f' := fun y => 1 - 1 / (1 + y ^ 2)) (by simp)
    (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)) (fun y _ => by
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith [sq_nonneg y]) hx
  have h2 := nonneg_of_deriv_nonneg (f := fun y => Real.arctan y - (y - y ^ 3 / 3))
    (f' := fun y => 1 / (1 + y ^ 2) - (1 - (3 : ℕ) * y ^ (3 - 1) / 3)) (by simp)
    (fun y => (Real.hasDerivAt_arctan y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 3)))
    (fun y _ => by
      have e : 1 / (1 + y ^ 2) - (1 - (3 : ℕ) * y ^ (3 - 1) / 3) = y ^ 4 / (1 + y ^ 2) := by
        have : 1 + y ^ 2 ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [e]; positivity) hx
  have h3 := nonneg_of_deriv_nonneg (f := fun y => y - y ^ 3 / 3 + y ^ 5 / 5 - Real.arctan y)
    (f' := fun y => 1 - (3 : ℕ) * y ^ (3 - 1) / 3 + (5 : ℕ) * y ^ (5 - 1) / 5 - 1 / (1 + y ^ 2)) (by simp)
    (fun y => (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 3)).add
      ((hasDerivAt_pow 5 y).div_const 5)).sub (Real.hasDerivAt_arctan y))
    (fun y _ => by
      have e : 1 - (3 : ℕ) * y ^ (3 - 1) / 3 + (5 : ℕ) * y ^ (5 - 1) / 5 - 1 / (1 + y ^ 2) =
          y ^ 6 / (1 + y ^ 2) := by
        have : 1 + y ^ 2 ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [e]; positivity) hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma sS_term {r W : ℝ} (hr : 0 ≤ r) (hW : r ≤ W) (n : ℕ) :
    ‖Real.arctan (r / (n + 1)) - r / (n + 1)‖ ≤ W ^ 3 / 3 * (1 / ((n : ℝ) + 1) ^ 3) := by
  obtain ⟨h1, h2, -⟩ := arctan_bounds (x := r / (n + 1)) (by positivity)
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
  have h3 : (r / ((n : ℝ) + 1)) ^ 3 ≤ (W / (n + 1)) ^ 3 := by gcongr
  have e : W ^ 3 / 3 * (1 / ((n : ℝ) + 1) ^ 3) = (W / (n + 1)) ^ 3 / 3 := by rw [div_pow]; ring
  rw [e]; linarith

lemma summable_inv_pow {k : ℕ} (hk : 1 < k) : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ k := by
  exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 hk)

lemma sS_summable {r : ℝ} (hr : 0 ≤ r) :
    Summable fun n : ℕ => (Real.arctan (r / (n + 1)) - r / (n + 1)) :=
  Summable.of_norm_bounded ((summable_inv_pow (by norm_num : 1 < 3)).mul_left _) (sS_term hr le_rfl)

lemma sS_continuousOn (W : ℝ) : ContinuousOn sS (Set.Icc 0 W) :=
  continuousOn_tsum (fun n => by fun_prop)
    ((summable_inv_pow (by norm_num : 1 < 3)).mul_left (W ^ 3 / 3)) fun n _ hr => sS_term hr.1 hr.2 n

lemma sS_zero : sS 0 = 0 := by simp [sS]

/-- `|S(r) + ζ(3) r³/3| ≤ ζ(5) r⁵/5 ≤ r⁵`, in a crude form. -/
lemma sS_taylor {r : ℝ} (hr : 0 ≤ r) :
    |sS r + (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * r ^ 3 / 3| ≤ (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) * r ^ 5 := by
  have h3 := summable_inv_pow (by norm_num : 1 < 3)
  have h5 := summable_inv_pow (by norm_num : 1 < 5)
  have e : sS r + (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * r ^ 3 / 3 =
      ∑' n : ℕ, (Real.arctan (r / (n + 1)) - r / (n + 1) + 1 / ((n : ℝ) + 1) ^ 3 * (r ^ 3 / 3)) := by
    rw [(sS_summable hr).tsum_add (h3.mul_right _), tsum_mul_right, sS]; ring
  rw [e, ← tsum_mul_right, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (h5.mul_right _).hasSum fun n => ?_
  obtain ⟨-, h1, h2⟩ := arctan_bounds (x := r / ((n : ℝ) + 1)) (by positivity)
  have e3 : 1 / ((n : ℝ) + 1) ^ 3 * (r ^ 3 / 3) = (r / (n + 1)) ^ 3 / 3 := by rw [div_pow]; ring
  have e5 : 1 / ((n : ℝ) + 1) ^ 5 * r ^ 5 = (r / (n + 1)) ^ 5 := by rw [div_pow]; ring
  have : 0 ≤ (r / ((n : ℝ) + 1)) ^ 5 := by positivity
  rw [e3, e5, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-! ### The products -/

/-- `P_n = ∏_{j ≤ n} (1 + i r/j)`. -/
noncomputable def pP (r : ℝ) (n : ℕ) : ℂ := ∏ j ∈ range n, (1 + ((r / (j + 1) : ℝ) : ℂ) * Complex.I)

lemma pP_succ (r : ℝ) (n : ℕ) : pP r (n + 1) = pP r n * (1 + ((r / (n + 1) : ℝ) : ℂ) * Complex.I) :=
  prod_range_succ _ _

lemma norm_one_add (x : ℝ) : 1 ≤ ‖1 + (x : ℂ) * Complex.I‖ ∧ ‖1 + (x : ℂ) * Complex.I‖ ≤ 1 + x ^ 2 := by
  have e : 1 + (x : ℂ) * Complex.I = ⟨1, x⟩ := by apply Complex.ext <;> simp
  have h2 : ‖(⟨1, x⟩ : ℂ)‖ ^ 2 = 1 + x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  rw [e]
  have h0 := norm_nonneg (⟨1, x⟩ : ℂ)
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]

/-- The polar form of one factor. -/
lemma one_add_polar (x : ℝ) : 1 + (x : ℂ) * Complex.I =
    (‖1 + (x : ℂ) * Complex.I‖ : ℂ) * Complex.exp ((Real.arctan x : ℝ) * Complex.I) := by
  have h1 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e : 1 + (x : ℂ) * Complex.I = ⟨1, x⟩ := by apply Complex.ext <;> simp
  have h2 : ‖(⟨1, x⟩ : ℂ)‖ = √(1 + x ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  rw [e, h2]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_arctan]; field_simp
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_arctan]; field_simp

lemma pP_polar (r : ℝ) (n : ℕ) : pP r n = (‖pP r n‖ : ℂ) *
    Complex.exp ((∑ j ∈ range n, Real.arctan (r / (j + 1)) : ℝ) * Complex.I) := by
  induction n with
  | zero => simp [pP]
  | succ n ih =>
    rw [pP_succ, norm_mul, sum_range_succ, Complex.ofReal_add, add_mul, Complex.exp_add]
    conv_lhs => rw [ih, one_add_polar]
    push_cast; ring

/-- The products over the rotation: phase `S_n(r)`. -/
lemma pP_div_eH (r : ℝ) (n : ℕ) : pP r n / eH r n = (‖pP r n‖ : ℂ) *
    Complex.exp ((∑ j ∈ range n, (Real.arctan (r / (j + 1)) - r / (j + 1)) : ℝ) * Complex.I) := by
  have h : Complex.exp ((∑ j ∈ range n, (Real.arctan (r / (j + 1)) - r / (j + 1)) : ℝ) * Complex.I) *
      eH r n = Complex.exp ((∑ j ∈ range n, Real.arctan (r / (j + 1)) : ℝ) * Complex.I) := by
    rw [eH, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hn, mul_sum, ← sum_add_distrib]
    congr 4; funext j; ring
  rw [div_eq_iff (eH_ne r n), mul_assoc, h]
  exact pP_polar r n

/-- **The asymptotics of `P_n`.** -/
theorem pP_asymp {W : ℝ} (hW : 0 ≤ W) : ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → r ≤ W →
    (∀ n, 1 ≤ ‖pP r n‖ ∧ ‖pP r n‖ ≤ K) ∧ ∃ b : ℝ, 1 ≤ b ∧ b ≤ K ∧
      Tendsto (fun n => ‖pP r n‖) atTop (𝓝 b) ∧
      ∀ n, ‖pP r n - b * Complex.exp ((sS r : ℝ) * Complex.I) * eH r n‖ ≤ K / ((n : ℝ) + 1) := by
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (W ^ 2 * 1.645) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_exp (by positivity)
  have hA0 : 0 ≤ A := by linarith
  refine ⟨A + 2 * (2 * W ^ 2 * A), le_add_of_le_of_nonneg hA1 (by positivity), fun r hr hrW => ?_⟩
  have hb : ∀ n, 1 ≤ ‖pP r n‖ ∧ ‖pP r n‖ ≤ A := fun n => by
    rw [pP, norm_prod]
    constructor
    · exact (prod_const_one (s := range n)).symm.le.trans
        (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ => (norm_one_add _).1)
    · refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
        (norm_one_add _).2.trans ((add_comm _ _).trans_le (Real.add_one_le_exp _))).trans ?_
      rw [← Real.exp_sum, hA]
      refine Real.exp_le_exp.2 ?_
      have h1 : ∑ j ∈ range n, (r / ((j : ℝ) + 1)) ^ 2 ≤ W ^ 2 * ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [div_pow, mul_one_div]; gcongr
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg W))
      exact ((summable_inv_pow (by norm_num : 1 < 2)).sum_le_tsum (range n) fun i _ => by
        positivity).trans zeta_two_le
  have step : ∀ n, ‖pP r (n + 1) / eH r (n + 1) - pP r n / eH r n‖ ≤ 2 * W ^ 2 * A / ((n : ℝ) + 1) ^ 2 :=
    fun n => by
      have e2 : pP r (n + 1) / eH r (n + 1) - pP r n / eH r n = -(pP r n *
          (Complex.exp ((r * (1 / ((n : ℝ) + 1)) : ℝ) * Complex.I) - 1 -
            (r * (1 / ((n : ℝ) + 1)) : ℝ) * Complex.I)) / eH r (n + 1) := by
        rw [eH_succ, pP_succ, show r / ((n : ℝ) + 1) = r * (1 / (n + 1)) by ring]
        field_simp [eH_ne r n, Complex.exp_ne_zero]
        ring
      rw [e2, norm_div, norm_eH, div_one, norm_neg, norm_mul]
      have h1 := exp_I_sub_le (r * (1 / ((n : ℝ) + 1)))
      have h2 : 2 * (r * (1 / ((n : ℝ) + 1))) ^ 2 ≤ 2 * (W * (1 / ((n : ℝ) + 1))) ^ 2 := by gcongr
      calc _ ≤ A * (2 * (W * (1 / ((n : ℝ) + 1))) ^ 2) :=
            mul_le_mul (hb n).2 (h1.trans h2) (norm_nonneg _) hA0
        _ = _ := by field_simp
  obtain ⟨c, hc, hcb⟩ := exists_limit (x := fun n => pP r n / eH r n) step
  have hk : 0 ≤ 2 * (2 * W ^ 2 * A) := by positivity
  have hn : ∀ n, ‖pP r n / eH r n‖ = ‖pP r n‖ := fun n => by rw [norm_div, norm_eH, div_one]
  have hb1 : Tendsto (fun n => ‖pP r n‖) atTop (𝓝 ‖c‖) := hc.norm.congr hn
  have hce : c = (‖c‖ : ℂ) * Complex.exp ((sS r : ℝ) * Complex.I) := by
    refine tendsto_nhds_unique hc ?_
    simp only [pP_div_eH]
    have h1 := (Complex.continuous_ofReal.tendsto _).comp hb1
    have h2 := (Complex.continuous_ofReal.tendsto _).comp (sS_summable hr).hasSum.tendsto_sum_nat
    exact h1.mul ((Complex.continuous_exp.tendsto _).comp (h2.mul_const Complex.I))
  refine ⟨fun n => ⟨(hb n).1, (hb n).2.trans (by linarith)⟩, ‖c‖,
    ge_of_tendsto hb1 (Eventually.of_forall fun n => (hb n).1),
    (le_of_tendsto hb1 (Eventually.of_forall fun n => (hb n).2)).trans (by linarith), hb1, fun n => ?_⟩
  rw [← hce]
  have e : pP r n - c * eH r n = (pP r n / eH r n - c) * eH r n := by field_simp [eH_ne r n]
  rw [e, norm_mul, norm_eH, mul_one]
  refine (hcb n).trans ?_
  gcongr
  linarith

end SharpHalfGap
