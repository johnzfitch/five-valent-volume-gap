/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: numbers for the phases of the pattern: the slope of every phase and the phase itself.
-/
import LevelCrossing.ThirdPhase

namespace LevelCrossing.ThirdSlope

open Filter Topology PhaseRule ThirdPsi ThirdPhase Set

theorem consts : 0.5 < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 0.66667 ∧ 0.6931 < Real.log 2 ∧ Real.log 2 < 0.6932 := by
  have h1 := Real.one_half_lt_eulerMascheroniConstant
  have h2 := Real.eulerMascheroniConstant_lt_two_thirds
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem half_b (y : ℝ) : ps (1 / 2) 0 ≤ ps (1 / 2) y ∧ ps (1 / 2) y ≤ ps (1 / 2) 0 + 26 / 3 * y ^ 2 := by
  have h := ps_bound (show (0 : ℝ) < 1 / 2 by norm_num) y
  norm_num at h ⊢
  exact ⟨h.1, by linarith [h.2]⟩

theorem one_b (y : ℝ) : ps 1 0 ≤ ps 1 y ∧ ps 1 y ≤ ps 1 0 + 5 / 4 * y ^ 2 := by
  have h := ps_bound (show (0 : ℝ) < 1 by norm_num) y
  norm_num at h ⊢
  exact ⟨h.1, by linarith [h.2]⟩

theorem three_b {y : ℝ} (hy : y ≠ 0) : ps (1 / 2) 0 + 2 ≤ ps (1 / 2) y + rh (1 / 2) y ∧ ps (1 / 2) y + rh (1 / 2) y ≤ ps (1 / 2) 0 + 2 + 1 / 2 * y ^ 2 := by
  have h := ps_bound (show (0 : ℝ) < 3 / 2 by norm_num) y
  have e1 : ps (3 / 2) y = ps (1 / 2) y + rh (1 / 2) y := ps_succ' hy (by norm_num)
  have e2 : ps (3 / 2) 0 = ps (1 / 2) 0 + 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, ps_succ (line_ne' (by norm_num) 0)]; norm_num [rh]
  rw [e1, e2] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have : y ^ 2 * (1 / (3 / 2 : ℝ) ^ 3 + 1 / (2 * (3 / 2) * (3 / 2 + 1))) ≤ y ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg y)
  linarith

theorem rh_le {a : ℝ} (ha : 0 < a) (p : ℝ) : rh a p ≤ 1 / a := by
  have h := (rh_diff ha p).1
  have : rh a 0 = 1 / a := by unfold rh; field_simp; ring
  linarith

theorem rh_ge {a : ℝ} (ha : 0 < a) (p : ℝ) : 1 / a - p ^ 2 * (1 / a ^ 3) ≤ rh a p := by
  have h := (rh_diff ha p).2
  have : rh a 0 = 1 / a := by unfold rh; field_simp; ring
  linarith

theorem rh_nonneg {a : ℝ} (ha : 0 ≤ a) (p : ℝ) : 0 ≤ rh a p := div_nonneg ha (by positivity)

theorem S_one_b {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 0.491) : -3.1 ≤ S (1 / 2) p ∧ S (1 / 2) p ≤ -1.96 + 20 * p ^ 2 := by
  obtain ⟨g1, g2, l1, l2⟩ := consts
  have a := three_b hp.ne'
  have b := half_b (p / 2)
  have c := one_b (p / 2)
  have d1 := rh_le (show (0 : ℝ) < 1 / 2 by norm_num) p
  have d2 := rh_ge (show (0 : ℝ) < 1 / 2 by norm_num) p
  have e1 := rh_le (show (0 : ℝ) < 1 by norm_num) p
  have e2 := rh_ge (show (0 : ℝ) < 1 by norm_num) p
  norm_num at d1 d2 e1 e2
  rw [ps_half] at a b
  rw [ps_one] at c
  have hp2 : p ^ 2 ≤ 0.2411 := by nlinarith
  rw [S_one hp.ne']
  constructor
  · linarith [a.1, b.2, c.2]
  · linarith [a.2, b.1, c.1]

theorem S_three_b {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 0.164) : 0 ≤ S (3 / 2) p ∧ S (3 / 2) p ≤ 3.7 := by
  obtain ⟨g1, g2, l1, l2⟩ := consts
  have a := three_b hp.ne'
  have b := half_b (p / 2)
  have c := one_b (p / 2)
  have d1 := rh_le (show (0 : ℝ) < 3 / 2 by norm_num) p
  have d2 := rh_ge (show (0 : ℝ) < 3 / 2 by norm_num) p
  have e1 := rh_le (show (0 : ℝ) < 1 by norm_num) p
  have e2 := rh_ge (show (0 : ℝ) < 1 by norm_num) p
  have f1 := rh_le (show (0 : ℝ) < 2 by norm_num) p
  have f2 := rh_ge (show (0 : ℝ) < 2 by norm_num) p
  norm_num at d1 d2 e1 e2 f1 f2
  rw [ps_half] at a b
  rw [ps_one] at c
  have hp2 : p ^ 2 ≤ 0.0269 := by nlinarith
  have hp0 := sq_nonneg p
  rw [S_three hp.ne']
  constructor
  · linarith [a.1, b.2, c.2]
  · linarith [a.2, b.1, c.1]

theorem dd_le {r : ℝ} (hr : 3 / 2 ≤ r) (p : ℝ) : dd r p ≤ 8 / r := by
  have hr0 : 0 < r := by linarith
  have a1 := (rh_le (show 0 < 1 + r by linarith) p).trans (one_div_le_one_div_of_le hr0 (by linarith))
  have a2 := (rh_le (show 0 < 2 + r by linarith) p).trans (one_div_le_one_div_of_le hr0 (by linarith))
  have a3 := rh_le hr0 p
  have b1 := rh_nonneg (show 0 ≤ r + 1 / 2 by linarith) p
  have b2 := rh_nonneg (show 0 ≤ r + 3 / 2 by linarith) p
  have b3 := rh_nonneg (show 0 ≤ r + 5 / 2 by linarith) p
  have b4 := rh_nonneg (show 0 ≤ r - 1 / 2 by linarith) p
  have : 8 / r = 8 * (1 / r) := by ring
  unfold dd; linarith

theorem dd_nonneg {r p : ℝ} (hr : 5 / 2 ≤ r) (hp : p ^ 2 ≤ 0.01) : 0 ≤ dd r p := by
  have hr0 : 0 < r := by linarith
  have low : ∀ a, r ≤ a → 0.998 * (1 / a) ≤ rh a p := fun a ha => by
    have ha0 : 0 < a := hr0.trans_le ha
    refine le_trans ?_ (rh_ge ha0 p)
    have h1 : p ^ 2 * (1 / a ^ 3) = p ^ 2 / a ^ 2 * (1 / a) := by field_simp
    have h2 : p ^ 2 / a ^ 2 ≤ 0.002 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [h1]
    nlinarith [one_div_pos.2 ha0]
  have a1 := low (1 + r) (by linarith)
  have a2 := low (2 + r) (by linarith)
  have a3 := low r le_rfl
  have b1 := (rh_le (show 0 < r + 1 / 2 by linarith) p).trans (one_div_le_one_div_of_le hr0 (by linarith))
  have b2 := (rh_le (show 0 < r + 3 / 2 by linarith) p).trans (one_div_le_one_div_of_le (show 0 < 1 + r by linarith) (by linarith))
  have b3 := (rh_le (show 0 < r + 5 / 2 by linarith) p).trans (one_div_le_one_div_of_le (show 0 < 2 + r by linarith) (by linarith))
  have b4 := rh_le (show 0 < r - 1 / 2 by linarith) p
  have k : 1 / (2 + r) ≤ 1 / r := one_div_le_one_div_of_le hr0 (by linarith)
  have key : 0 ≤ 2.99 * (1 / (1 + r)) + 0.99 * (1 / r) - 2 * (1 / (r - 1 / 2)) := by
    have h1 : 0 < r - 1 / 2 := by linarith
    have e : 2.99 * (1 / (1 + r)) + 0.99 * (1 / r) - 2 * (1 / (r - 1 / 2)) =
        (2.99 * r * (r - 1 / 2) + 0.99 * (1 + r) * (r - 1 / 2) - 2 * r * (1 + r)) / ((1 + r) * r * (r - 1 / 2)) := by
      generalize r - 1 / 2 = x at h1 ⊢
      field_simp
    rw [e]
    exact div_nonneg (by nlinarith) (by positivity)
  have q1 : 0 < 1 / (1 + r) := by positivity
  have q2 : 0 < 1 / r := by positivity
  unfold dd; linarith

theorem dd_three {p : ℝ} (hp : p ^ 2 ≤ 0.0269) : 0 ≤ dd (3 / 2) p := by
  have a1 := rh_ge (show (0 : ℝ) < 5 / 2 by norm_num) p
  have a2 := rh_ge (show (0 : ℝ) < 7 / 2 by norm_num) p
  have a3 := rh_ge (show (0 : ℝ) < 3 / 2 by norm_num) p
  have b1 := rh_le (show (0 : ℝ) < 2 by norm_num) p
  have b2 := rh_le (show (0 : ℝ) < 3 by norm_num) p
  have b3 := rh_le (show (0 : ℝ) < 4 by norm_num) p
  have b4 := rh_le (show (0 : ℝ) < 1 by norm_num) p
  unfold dd
  norm_num at *
  linarith [sq_nonneg p]

theorem dd_one {p : ℝ} (hp : p ^ 2 ≤ 0.01) : 3.2 ≤ dd (1 / 2) p ∧ dd (1 / 2) p ≤ 7.5 := by
  have a1 := rh_ge (show (0 : ℝ) < 3 / 2 by norm_num) p
  have a2 := rh_ge (show (0 : ℝ) < 5 / 2 by norm_num) p
  have a3 := rh_ge (show (0 : ℝ) < 1 / 2 by norm_num) p
  have c1 := rh_le (show (0 : ℝ) < 3 / 2 by norm_num) p
  have c2 := rh_le (show (0 : ℝ) < 5 / 2 by norm_num) p
  have c3 := rh_le (show (0 : ℝ) < 1 / 2 by norm_num) p
  have b1 := rh_le (show (0 : ℝ) < 1 by norm_num) p
  have b2 := rh_le (show (0 : ℝ) < 2 by norm_num) p
  have b3 := rh_le (show (0 : ℝ) < 3 by norm_num) p
  have d1 := rh_nonneg (show (0 : ℝ) ≤ 1 by norm_num) p
  have d2 := rh_nonneg (show (0 : ℝ) ≤ 2 by norm_num) p
  have d3 := rh_nonneg (show (0 : ℝ) ≤ 3 by norm_num) p
  have z : rh 0 p = 0 := by simp [rh]
  unfold dd
  norm_num at *
  rw [z]
  constructor <;> linarith [sq_nonneg p]

/-- **The slopes for all frequencies from `5/2` on.** -/
theorem S_b {p : ℝ} (hp : 0 < p) (k : ℕ) : (∀ r : ℝ, r = 5 / 2 + 2 * k → p ≤ 0.2454 / r → 0 ≤ S r p ∧ S r p ≤ 2.6 * r) ∧
    ∀ r : ℝ, r = 7 / 2 + 2 * k → p ≤ 0.2454 / r → 0 ≤ S r p ∧ S r p ≤ 2.6 * r := by
  have sm : ∀ r : ℝ, 5 / 2 ≤ r → p ≤ 0.2454 / r → p ≤ 0.09817 := fun r hr h => h.trans (by
    rw [div_le_iff₀ (by linarith)]; linarith)
  have up : ∀ r : ℝ, 5 / 2 ≤ r → p ≤ 0.2454 / (r + 2) → 0 ≤ S r p ∧ S r p ≤ 2.6 * r → 0 ≤ S (r + 2) p ∧ S (r + 2) p ≤ 2.6 * (r + 2) := fun r hr h hS => by
    have h1 := sm (r + 2) (by linarith) h
    have h2 : p ^ 2 ≤ 0.01 := by nlinarith
    have h3 := dd_nonneg hr h2
    have h4 := dd_le (show 3 / 2 ≤ r by linarith) p
    have h5 : 8 / r ≤ 3.2 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [S_step r hp.ne']
    exact ⟨by linarith [hS.1], by linarith [hS.2]⟩
  have mono : ∀ r : ℝ, 5 / 2 ≤ r → p ≤ 0.2454 / (r + 2) → p ≤ 0.2454 / r := fun r hr h =>
    h.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
  induction k with
  | zero =>
    refine ⟨fun r hr h => ?_, fun r hr h => ?_⟩
    · simp only [Nat.cast_zero, mul_zero, add_zero] at hr
      subst hr
      have h1 := sm _ le_rfl h
      have h2 : p ^ 2 ≤ 0.01 := by nlinarith
      have h3 := S_one_b hp (by linarith)
      have h4 := dd_one h2
      rw [show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, S_step _ hp.ne']
      exact ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩
    · simp only [Nat.cast_zero, mul_zero, add_zero] at hr
      subst hr
      have h1 := sm _ (by norm_num) h
      have h3 := S_three_b hp (by linarith)
      have h4 := dd_three (show p ^ 2 ≤ 0.0269 by nlinarith)
      have h5 := dd_le (le_refl (3 / 2 : ℝ)) p
      rw [show (7 / 2 : ℝ) = 3 / 2 + 2 by norm_num, S_step _ hp.ne']
      norm_num at h5 ⊢
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    refine ⟨fun r hr h => ?_, fun r hr h => ?_⟩
    · have e : r = (5 / 2 + 2 * (k : ℝ)) + 2 := by rw [hr]; push_cast; ring
      rw [e] at h ⊢
      exact up _ (by linarith) h (ih.1 _ rfl (mono _ (by linarith) h))
    · have e : r = (7 / 2 + 2 * (k : ℝ)) + 2 := by rw [hr]; push_cast; ring
      rw [e] at h ⊢
      exact up _ (by linarith) h (ih.2 _ rfl (mono _ (by linarith) h))

/-- From the slope to the phase. -/
theorem phase_between (j : ℕ) {p : ℝ} (hp : 0 < p) {u l u' l' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (hl : ∀ x, HasDerivAt l (l' x) x) (hu0 : u 0 = 0) (hl0 : l 0 = 0)
    (h : ∀ x, 0 < x → x < p → l' x ≤ S ((2 * j + 1 : ℕ) / 2) x ∧ S ((2 * j + 1 : ℕ) / 2) x ≤ u' x) :
    l p ≤ phase D3 ((2 * j + 1 : ℕ) / 2) p ∧ phase D3 ((2 * j + 1 : ℕ) / 2) p ≤ u p := by
  obtain ⟨g, g1, g2, g3⟩ := phase_analytic (m := 0) (dn := 3) (lam := -1) (by norm_num) (show 0 < 2 * j + 1 by omega) (by omega)
  have g0 : g 0 = 0 := by have := g2 0; rw [neg_zero] at this; linarith
  rw [(g3 p hp.le).1]
  have dg : ∀ x, HasDerivAt g (deriv g x) x := fun x => (g1 x).differentiableAt.hasDerivAt
  have hS : ∀ x, 0 < x → deriv g x = S ((2 * j + 1 : ℕ) / 2) x := fun x hx => by rw [(g3 x hx.le).2 hx]; exact deriv_eq _ hx
  constructor
  · have := monotoneOn_of_deriv_nonneg (convex_Icc 0 p) (f := fun x => g x - l x) (fun x _ => ((dg x).fun_sub (hl x)).continuousAt.continuousWithinAt)
      (fun x _ => ((dg x).fun_sub (hl x)).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Icc] at hx
        rw [((dg x).fun_sub (hl x)).deriv, hS x hx.1]; linarith [(h x hx.1 hx.2).1]
    have := this (left_mem_Icc.2 hp.le) (right_mem_Icc.2 hp.le) hp.le
    simp only [g0, hl0] at this; linarith
  · have := antitoneOn_of_deriv_nonpos (convex_Icc 0 p) (f := fun x => g x - u x) (fun x _ => ((dg x).fun_sub (hu x)).continuousAt.continuousWithinAt)
      (fun x _ => ((dg x).fun_sub (hu x)).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Icc] at hx
        rw [((dg x).fun_sub (hu x)).deriv, hS x hx.1]; linarith [(h x hx.1 hx.2).2]
    have := this (left_mem_Icc.2 hp.le) (right_mem_Icc.2 hp.le) hp.le
    simp only [g0, hu0] at this; linarith

end LevelCrossing.ThirdSlope
