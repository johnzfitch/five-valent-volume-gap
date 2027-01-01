/-
The forward half of "Completeness of Separation", infinity: the size of the two recessive solutions, and the limits of their coefficients.
-/
import PhaseRule.LinearTestInf
import Separation.Copy
import Separation.CornerL2

namespace Separation.InfZ

open Complex Filter Topology Set PhaseRule PhaseRule.LinearTest Separation.Copy

variable {ρ ε k : ℝ} {s : ℂ} {S : Set ℂ} {U : ℂ → ℂ}

lemma exp_dom {a : ℝ} (ha : 0 < a) (b d : ℝ) : Tendsto (fun x : ℝ => a * Real.exp x + b * x + d) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h3 : Tendsto (fun x : ℝ => a + b * (x * Real.exp (-x)) + d * Real.exp (-x)) atTop (𝓝 a) := by simpa using ((h1.const_mul b).const_add a).add (h2.const_mul d)
  refine (Real.tendsto_exp_atTop.atTop_mul_pos ha h3).congr fun x => ?_
  have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (b * x + d) * this

/-- The norm of the factor. -/
lemma norm_out (hs : s.re = Real.log ρ) (he : exp s = ε * ρ) (w : ℂ) :
    ‖outFactor k (w + s)‖ = Real.exp (ε * Real.cos w.im * (ρ / 8 * Real.exp w.re) + (k + 1) / 2 * (w.re + Real.log ρ - Real.log 4)) := by
  rw [norm_outFactor k w s ε ρ he, add_re, hs]
  congr 2
  rw [show (ε * (ρ * exp w) / 8 : ℂ) = ((ε * ρ / 8 : ℝ) : ℂ) * exp w by push_cast; ring, re_ofReal_mul, exp_re]; ring

lemma near_one (hT : Tail ρ ε S U fun w => outFactor k (w + s)) : ∃ X, ∀ w ∈ S, X ≤ w.re → ‖U w * outFactor k (w + s) - 1‖ ≤ 1 / 2 := by
  obtain ⟨C, X, hC, h⟩ := hT
  obtain ⟨X', hX'⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).eventually_le_const (by rw [mul_zero]; norm_num : C * 0 < 1 / 2)).exists_forall_of_atTop
  exact ⟨max X X', fun w hw hx => ((h w hw ((le_max_left _ _).trans hx)).1).trans (hX' _ ((le_max_right _ _).trans hx))⟩

/-- Where the solution is large. -/
theorem big (hρ : 0 < ρ) (hs : s.re = Real.log ρ) (he : exp s = ε * ρ) (hT : Tail ρ ε S U fun w => outFactor k (w + s)) (R : ℝ) :
    ∃ X, ∀ w ∈ S, X ≤ w.re → ε * Real.cos w.im ≤ -(1 / 2) → R ≤ ‖U w‖ := by
  obtain ⟨X₁, h1⟩ := near_one hT
  obtain ⟨X₂, h2⟩ := ((exp_dom (by positivity : 0 < ρ / 16) (-((k + 1) / 2)) (-((k + 1) / 2 * (Real.log ρ - Real.log 4)))).eventually_ge_atTop (Real.log (2 * (|R| + 1)))).exists_forall_of_atTop
  refine ⟨max X₁ X₂, fun w hw hx hc => ?_⟩
  have a1 := h1 w hw ((le_max_left _ _).trans hx)
  have a2 := h2 _ ((le_max_right _ _).trans hx)
  have a3 := norm_sub_norm_le (1 : ℂ) (1 - U w * outFactor k (w + s))
  rw [sub_sub_cancel, norm_one, norm_sub_rev, norm_mul, norm_out hs he] at a3
  set y := ε * Real.cos w.im * (ρ / 8 * Real.exp w.re) + (k + 1) / 2 * (w.re + Real.log ρ - Real.log 4) with hy
  have a4 : y ≤ -Real.log (2 * (|R| + 1)) := by
    have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ρ / 8 * Real.exp w.re)
    rw [hy]; linarith
  have a5 : Real.exp y ≤ (2 * (|R| + 1))⁻¹ := by
    refine (Real.exp_le_exp.2 a4).trans (le_of_eq ?_)
    rw [Real.exp_neg, Real.exp_log (by positivity)]
  have a6 : 1 / 2 ≤ ‖U w‖ * (2 * (|R| + 1))⁻¹ := by
    have := mul_le_mul_of_nonneg_left a5 (norm_nonneg (U w)); linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at a6
  linarith [le_abs_self R]

/-- Where the solution is small. -/
theorem small (hρ : 0 < ρ) (hs : s.re = Real.log ρ) (he : exp s = ε * ρ) (hT : Tail ρ ε S U fun w => outFactor k (w + s)) :
    ∃ X, ∀ w ∈ S, X ≤ w.re → 1 / 2 ≤ ε * Real.cos w.im → U w ≠ 0 ∧ ‖U w‖ ≤ 1 := by
  obtain ⟨X₁, h1⟩ := near_one hT
  obtain ⟨X₂, h2⟩ := ((exp_dom (by positivity : 0 < ρ / 16) ((k + 1) / 2) ((k + 1) / 2 * (Real.log ρ - Real.log 4))).eventually_ge_atTop (Real.log 2)).exists_forall_of_atTop
  refine ⟨max X₁ X₂, fun w hw hx hc => ?_⟩
  have a1 := h1 w hw ((le_max_left _ _).trans hx)
  have a2 := h2 _ ((le_max_right _ _).trans hx)
  refine ⟨fun h => by rw [h, zero_mul, zero_sub, norm_neg, norm_one] at a1; norm_num at a1, ?_⟩
  have a3 := norm_sub_norm_le (U w * outFactor k (w + s)) 1
  rw [norm_one, norm_mul, norm_out hs he] at a3
  set y := ε * Real.cos w.im * (ρ / 8 * Real.exp w.re) + (k + 1) / 2 * (w.re + Real.log ρ - Real.log 4) with hy
  have a4 : Real.log 2 ≤ y := by
    have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ρ / 8 * Real.exp w.re)
    rw [hy]; linarith
  have a5 : 2 ≤ Real.exp y := by rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_le_exp.2 a4
  nlinarith [norm_nonneg (U w)]

/-- The limit along a horizontal line. -/
theorem tail_lim (hT : Tail ρ ε S U fun w => outFactor k (w + s)) {p : ℂ} (hp : ∀ x : ℝ, (x + p : ℂ) ∈ S) :
    Tendsto (fun x : ℝ => U (x + p) * outFactor k (x + p + s)) atTop (𝓝 1) := by
  obtain ⟨C, X, hC, h⟩ := hT
  have h1 : Tendsto (fun x : ℝ => C * Real.exp (-(x + p.re))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right atTop p.re tendsto_id)).const_mul C
    rwa [mul_zero] at this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1)
  filter_upwards [eventually_ge_atTop (X - p.re)] with x hx
  have := (h _ (hp x) (by simp; linarith)).1
  simpa using this

/-- A factor that tends to zero. -/
lemma exp_zero_lim {a : ℝ} (ha : 0 < a) (b d : ℂ) : Tendsto (fun x : ℝ => exp (-(a * Real.exp x : ℝ) + b * x + d)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (exp_dom ha (-b.re) (-d.re))).congr fun x => ?_
  rw [Function.comp_apply, norm_exp]
  congr 1
  simp only [add_re, neg_re, ofReal_re, mul_re, ofReal_im]; ring

end Separation.InfZ
