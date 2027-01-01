/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 3.1: the two solutions on the half-plane `Re w > 0` and their translation by `2πi`.
-/
import LevelCrossing.Match
import LevelCrossing.Bounds

namespace LevelCrossing.Loc

open PhaseRule PhaseRule.Connection PhaseRule.LinearTest Complex Ser

/-- the right half-plane -/
def P0 : Set ℂ := {w | 0 < w.re}
theorem isOpen_P0 : IsOpen P0 := isOpen_lt continuous_const continuous_re
theorem convex_P0 : Convex ℝ P0 := convex_halfSpace_re_gt 0

/-- the rectangle `0 < Re w < X`, `|Im w - Y| < T` -/
def Bx (X Y T : ℝ) : Set ℂ := {w | 0 < w.re ∧ w.re < X ∧ Y - T < w.im ∧ w.im < Y + T}
theorem isOpen_Bx (X Y T : ℝ) : IsOpen (Bx X Y T) :=
  (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
theorem convex_Bx (X Y T : ℝ) : Convex ℝ (Bx X Y T) :=
  (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_re_lt X).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)))

theorem normSq_sinh (x y : ℝ) : ‖sinh (x + y * I)‖ ^ 2 = Real.sinh x ^ 2 + Real.sin y ^ 2 := by
  have h : sinh (x + y * I) = ((Real.sinh x * Real.cos y : ℝ) : ℂ) + ((Real.cosh x * Real.sin y : ℝ) : ℂ) * I := by
    rw [sinh_add, sinh_mul_I, cosh_mul_I]; push_cast; ring
  rw [h, Complex.sq_norm, normSq_add_mul_I]
  have h1 := Real.cosh_sq x
  have h2 := Real.sin_sq_add_cos_sq y
  linear_combination Real.sin y ^ 2 * h1 + Real.sinh x ^ 2 * h2

theorem re_form (a b c d : ℝ) : ((a : ℂ) * b + c * (d * I)).re = a * b := by simp

theorem sin_sq_le (y : ℝ) : Real.sin y ^ 2 ≤ y ^ 2 := sq_le_sq.2 Real.abs_sin_le_abs

theorem half_eq (w : ℂ) : w / 2 = ((w.re / 2 : ℝ) : ℂ) + ((w.im / 2 : ℝ) : ℂ) * I := by
  conv_lhs => rw [← re_add_im w]
  push_cast; ring

theorem sinh_small {x X c : ℝ} (h0 : 0 < x) (h1 : x < X) (hc : Real.sinh (X / 2) ^ 2 ≤ c) : Real.sinh (x / 2) ^ 2 ≤ c :=
  (pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by linarith)) (Real.sinh_le_sinh.2 (by linarith)) 2).trans hc

theorem sinh_tenth : Real.sinh (1 / 10 / 2) ^ 2 ≤ 1 / 100 := by
  have h1 := Real.exp_bound' (x := 1 / 20) (by norm_num) (by norm_num) (n := 2) (by norm_num)
  have h2 := Real.add_one_le_exp (-(1 / 20) : ℝ)
  have h3 : Real.sinh (1 / 10 / 2) ≤ 1 / 10 := by
    rw [Real.sinh_eq]; norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2 ⊢; linarith
  have h4 : 0 ≤ Real.sinh (1 / 10 / 2) := Real.sinh_nonneg_iff.2 (by norm_num)
  nlinarith

/-- near the segment from `0` to `± iπ/2` -/
theorem box0 {X T c : ℝ} (hX : Real.sinh (X / 2) ^ 2 ≤ c) (hT : T ≤ 8 / 5) (hc : c + T ^ 2 / 4 < 5 / 6) {w : ℂ} (hw : w ∈ Bx X 0 T) :
    w ∈ G ∧ ‖sinh (w / 2) ^ 2‖ < 5 / 6 := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  constructor
  · change sinh (w / 2) ∈ slitPlane
    rw [half_eq, sinh_add, sinh_mul_I, cosh_mul_I, mem_slitPlane_iff]
    left
    have : (sinh ((w.re / 2 : ℝ) : ℂ) * cos ((w.im / 2 : ℝ) : ℂ) + cosh ((w.re / 2 : ℝ) : ℂ) * (sin ((w.im / 2 : ℝ) : ℂ) * I)).re =
        Real.sinh (w.re / 2) * Real.cos (w.im / 2) := by
      rw [← ofReal_sinh, ← ofReal_cosh, ← ofReal_sin, ← ofReal_cos, re_form]
    rw [this]
    have hpi := Real.pi_gt_three
    exact mul_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [norm_pow, half_eq, normSq_sinh]
    have h5 := sinh_small h1 h2 hX
    have h6 := sin_sq_le (w.im / 2)
    nlinarith

theorem half_shift (w : ℂ) (σ : ℝ) : w / 2 = (w - (σ * Real.pi : ℝ) * I) / 2 + (σ * (Real.pi / 2) : ℝ) * I := by push_cast; ring

section near
variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
include hσ

theorem sinh_near (w : ℂ) : sinh (w / 2) = σ * I * cosh ((w - (σ * Real.pi : ℝ) * I) / 2) := by
  rw [half_shift w σ, sinh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sin, ← ofReal_cos]
  rcases hσ with rfl | rfl <;> simp <;> ring_nf
theorem cosh_near (w : ℂ) : cosh (w / 2) = σ * I * sinh ((w - (σ * Real.pi : ℝ) * I) / 2) := by
  rw [half_shift w σ, cosh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sin, ← ofReal_cos]
  rcases hσ with rfl | rfl <;> simp <;> ring_nf

/-- near the segment from `± iπ/2` to `± iπ` -/
theorem box1 {w : ℂ} (hw : w ∈ Bx (1 / 10) (σ * Real.pi) (8 / 5)) :
    w ∈ G ∧ ‖cosh (w / 2) ^ 2‖ < 5 / 6 ∧ 0 < σ * (sinh (w / 2)).im := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  set v := w - (σ * Real.pi : ℝ) * I with hv
  have hre : v.re = w.re := by simp [hv]
  have him : v.im = w.im - σ * Real.pi := by simp [hv]
  have hpi := Real.pi_gt_three
  have key : 0 < σ * (sinh (w / 2)).im := by
    rw [sinh_near hσ, ← hv, half_eq, cosh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh, ← ofReal_sin, ← ofReal_cos]
    have : 0 < Real.cosh (v.re / 2) * Real.cos (v.im / 2) :=
      mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo ⟨by rw [him]; linarith, by rw [him]; linarith⟩)
    have e : ∀ x : ℂ, σ * (σ * I * x).im = x.re := fun x => by rcases hσ with rfl | rfl <;> simp
    rwa [e, re_form]
  refine ⟨?_, ?_, key⟩
  · change sinh (w / 2) ∈ slitPlane
    rw [mem_slitPlane_iff]
    exact Or.inr fun h => by rw [h, mul_zero] at key; exact lt_irrefl _ key
  · have h7 : ‖(σ : ℂ) * I‖ = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [norm_pow, cosh_near hσ, ← hv, norm_mul, h7, one_mul, half_eq, normSq_sinh]
    have h5 := sinh_small (x := v.re) (by rwa [hre]) (by rwa [hre]) sinh_tenth
    have h6 := sin_sq_le (v.im / 2)
    have h8 : v.im ^ 2 ≤ (8 / 5) ^ 2 := sq_le_sq' (by rw [him]; linarith) (by rw [him]; linarith)
    nlinarith
end near

/-- The coefficient is holomorphic where `sinh (w/2) ≠ 0`. -/
theorem cf_diff (E ρ : ℂ) {Ω : Set ℂ} (h : ∀ w ∈ Ω, sinh (w / 2) ≠ 0) : DifferentiableOn ℂ (cf E ρ) Ω := by
  intro w hw
  have h1 : cosh w - 1 ≠ 0 := by
    rw [cosh_half, add_sub_cancel_left]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (h w hw))
  have hd : DifferentiableAt ℂ cosh w := differentiableAt_cosh
  unfold cf
  exact (((((hd.const_mul (3 * ρ)).fun_add (((hd.fun_pow 2).const_mul (ρ ^ 2)).div_const 2)).fun_add
    ((differentiableAt_const (3 : ℂ)).fun_div (hd.sub_const 1) h1)).div_const 8).add_const E).differentiableWithinAt

theorem sinh_P0 {w : ℂ} (hw : w ∈ P0) : sinh (w / 2) ≠ 0 := by
  intro h
  have h1 := normSq_sinh (w.re / 2) (w.im / 2)
  rw [← half_eq, h, norm_zero] at h1
  have h2 : 0 < Real.sinh (w.re / 2) := Real.sinh_pos_iff.2 (by have : 0 < w.re := hw; linarith)
  nlinarith [sq_nonneg (Real.sin (w.im / 2))]

theorem cf_P0 (E ρ : ℂ) : DifferentiableOn ℂ (cf E ρ) P0 := cf_diff E ρ fun _ hw => sinh_P0 hw

theorem cf_per (E ρ w : ℂ) : cf E ρ (w + 2 * Real.pi * I) = cf E ρ w := by
  rw [cf, cf, show cosh (w + 2 * Real.pi * I) = cosh w from cosh_periodic w]

/-- Continuation of an identity from `z = 0` to `z = -1`. -/
theorem continue_to {E ρ : ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {f f0 f1 f0' f1' : ℂ → ℂ} (hf : Sol P0 (cf E ρ) f)
    (h0 : ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ G → (∀ w ∈ Ω, ‖sinh (w / 2) ^ 2‖ < 5 / 6) → Sol Ω (cf E ρ) fun w => pw w * f0 w)
    (h1 : ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ G → (∀ w ∈ Ω, ‖cosh (w / 2) ^ 2‖ < 5 / 6) → Sol Ω (cf E ρ) fun w => pw w * f1 w)
    (d0 : HasDerivAt f0 (f0' (pt σ)) (pt σ)) (d1 : HasDerivAt f1 (f1' (pt σ)) (pt σ))
    (e0 : f0 (pt σ) = f1 (pt σ)) (e1 : f0' (pt σ) = f1' (pt σ)) (hfe : Set.EqOn f (fun w => pw w * f0 w) (Bx (1 / 10) 0 (8 / 5))) :
    Set.EqOn f (fun w => pw w * f1 w) (Bx (1 / 10) (σ * Real.pi) (8 / 5)) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  -- a disc around the point `± iπ/2`
  have hopen : IsOpen {w | w ∈ G ∧ ‖sinh (w / 2) ^ 2‖ < 5 / 6 ∧ ‖cosh (w / 2) ^ 2‖ < 5 / 6} :=
    isOpen_G.inter ((isOpen_lt (f := fun w : ℂ => ‖sinh (w / 2) ^ 2‖) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun w : ℂ => ‖cosh (w / 2) ^ 2‖) (by fun_prop) continuous_const))
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hopen (pt σ) ⟨pt_mem hσ, by rw [sinh_pt_sq hσ]; norm_num, by rw [cosh_pt_sq hσ]; norm_num⟩
  have hE : Set.EqOn (fun w => pw w * f0 w) (fun w => pw w * f1 w) (Metric.ball (pt σ) r) := by
    refine Sol.eqOn (h0 _ Metric.isOpen_ball (fun w hw => (hb hw).1) fun w hw => (hb hw).2.1)
      (h1 _ Metric.isOpen_ball (fun w hw => (hb hw).1) fun w hw => (hb hw).2.2) Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (cf_diff E ρ fun w hw => sinh_ne (hb hw).1) (Metric.mem_ball_self hr) (by simp only [e0]) ?_
    have hp := hpw (pt_mem hσ)
    rw [(hp.fun_mul d0).deriv, (hp.fun_mul d1).deriv, e0, e1]
  have hsub : ∀ {Y T : ℝ}, Bx (1 / 10) Y T ⊆ P0 := fun hw => hw.1
  refine (hf.mono hsub).eqOn_of_open (h1 _ (isOpen_Bx _ _ _) (fun w hw => (box1 hσ hw).1) fun w hw => (box1 hσ hw).2.1) (isOpen_Bx _ _ _)
    (convex_Bx _ _ _).isPreconnected ((cf_P0 E ρ).mono hsub) (Ω' := Metric.ball (pt σ) r ∩ (Bx (1 / 10) 0 (8 / 5) ∩ Bx (1 / 10) (σ * Real.pi) (8 / 5)))
    (Metric.isOpen_ball.inter ((isOpen_Bx _ _ _).inter (isOpen_Bx _ _ _))) (fun w hw => hw.2.2) ?_ fun w hw => (hfe hw.2.1).trans (hE hw.1)
  obtain ⟨ε, hε, h1, h2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ε < 1 / 10 := ⟨min r (1 / 10) / 2, by positivity,
    by linarith [min_le_left r (1 / 10), lt_min hr (by norm_num : (0 : ℝ) < 1 / 10)], by linarith [min_le_right r (1 / 10), lt_min hr (by norm_num : (0 : ℝ) < 1 / 10)]⟩
  have hre : (pt σ + ε).re = ε := by simp [pt]
  have him : (pt σ + ε).im = σ * (Real.pi / 2) := by simp [pt]
  refine ⟨pt σ + ε, ?_, ⟨by rwa [hre], by rwa [hre], ?_, ?_⟩, by rwa [hre], by rwa [hre], ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hε.le]; exact h1
  all_goals rw [him]; rcases hσ with rfl | rfl <;> linarith

/-- The factor `z^(3/4)` on the two sides. -/
theorem pw_shift {w : ℂ} (hw : (sinh (w / 2)).im < 0) : pw (w + 2 * Real.pi * I) = -I * pw w := by
  have h1 : sinh ((w + 2 * Real.pi * I) / 2) = -sinh (w / 2) := by
    rw [show (w + 2 * Real.pi * I) / 2 = w / 2 + Real.pi * I by ring]; exact sinh_add_pi_mul_I _
  have h0 : sinh (w / 2) ≠ 0 := fun h => by rw [h] at hw; exact lt_irrefl _ hw
  have h2 : log (-sinh (w / 2)) = log (sinh (w / 2)) + Real.pi * I := by
    apply Complex.ext
    · simp [log_re]
    · simp only [log_im, add_im, mul_im, ofReal_re, ofReal_im, I_im, I_re, mul_one, mul_zero, add_zero, arg_neg_eq_arg_add_pi_of_im_neg hw]
  rw [pw, pw, h1, h2, mul_add, exp_add, mul_comm]
  congr 1
  rw [show (3 / 2 : ℂ) * (Real.pi * I) = Real.pi * I + Real.pi / 2 * I by ring, exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I]; ring

end LevelCrossing.Loc
