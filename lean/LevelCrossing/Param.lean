/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 5: how the runs of the program give the hypotheses of `LevelCrossing/Four.lean`. The eigenvalue is
`e + x / 2^7`, and `ρ = r + y / 2^20`, with `x`, `y` in the unit disc.
-/
import LevelCrossing.Holo
import LevelCrossing.Four

namespace LevelCrossing.Loc

open Ser Ball ThreeSpin.Sh SquareRootGrowth.Cert Complex Bi

/-- a function of `E` and `ρ` in the scaled variables -/
noncomputable def sc (g : ℂ → ℂ → ℂ) (e r : ℝ × ℝ) (x y : ℂ) : ℂ := g ((e.1 + e.2 * I) + x / 2 ^ 7) (r.1 + y / 2 ^ 20)

/-- the final test of a run: both quotients are near given numbers -/
noncomputable def tst (r i r' i' : ℤ) (t t' : ℕ) (a b : B) : Bool := and (near a r i t) (near b r' i' t')

theorem tst_ok {W : ℕ} (hW : 0 < W) {M N M' : ℕ} (hM : 14 ≤ M) {E ρ : ℂ} {e r : B} (hE : In W E e) (hr : In W ρ r) (hg : Good 0.15 E ρ) {r1 i1 r2 i2 : ℤ} {t1 t2 : ℕ}
    (h : fN W (fun W => quotE W M N M' e r (tst r1 i1 r2 i2 t1 t2)) = true) :
    Ok E ρ ∧ ‖g1 E ρ - (⟨r1 / W, i1 / W⟩ : ℂ)‖ ≤ t1 / W ∧ ‖g2 E ρ - (⟨r2 / W, i2 / W⟩ : ℂ)‖ ≤ t2 / W := by
  rw [fN_eq] at h
  obtain ⟨h0, b1, b2, h1, h2, h3⟩ := quotE_ok hW hM hE hr hg h
  obtain ⟨h3, h4⟩ := and_split h3
  have hW' : (0 : ℝ) < W := Nat.cast_pos.2 hW
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have key : ∀ {x : ℂ} {r i : ℤ} {t : ℕ}, ‖(W : ℂ) * x - (r + i * I)‖ ≤ t → ‖x - (⟨r / W, i / W⟩ : ℂ)‖ ≤ t / W := fun {x r i t} h => by
    have e : x - (⟨r / W, i / W⟩ : ℂ) = ((W : ℂ) * x - (r + i * I)) / W := by
      rw [show (⟨r / W, i / W⟩ : ℂ) = (r / W + i / W * I : ℂ) by rw [mk_eq_add_mul_I]; push_cast; rfl]; field_simp
    rw [e, norm_div, Complex.norm_natCast]; exact div_le_div_of_nonneg_right h hW'.le
  exact ⟨h0, key (near_ok h1 h3), key (near_ok h2 h4)⟩

theorem good_of {e r : ℝ × ℝ} (h1 : 0.031 ≤ e.1) (h2 : 0.00001 ≤ r.1) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Good 0.15 ((e.1 + e.2 * I) + x / 2 ^ 7) (r.1 + y / 2 ^ 20) := by
  have a1 := (abs_le.1 ((abs_re_le_norm x).trans hx)).1
  have a2 := abs_le.1 ((abs_re_le_norm y).trans hy)
  have a3 := abs_le.1 ((abs_im_le_norm y).trans hy)
  have e1 : ((e.1 + e.2 * I : ℂ) + x / 2 ^ 7).re = e.1 + x.re / 2 ^ 7 := by
    rw [show x / 2 ^ 7 = x * ((1 / 2 ^ 7 : ℝ) : ℂ) by push_cast; ring, add_re, re_mul_ofReal]; simp; ring
  have e2 : (r.1 + y / 2 ^ 20 : ℂ).re = r.1 + y.re / 2 ^ 20 := by
    rw [show y / 2 ^ 20 = y * ((1 / 2 ^ 20 : ℝ) : ℂ) by push_cast; ring, add_re, re_mul_ofReal]; simp; ring
  have e3 : (r.1 + y / 2 ^ 20 : ℂ).im = y.im / 2 ^ 20 := by
    rw [show y / 2 ^ 20 = y * ((1 / 2 ^ 20 : ℝ) : ℂ) by push_cast; ring, add_im, im_mul_ofReal]; simp; ring
  refine ⟨by rw [e1]; norm_num at h1 ⊢; linarith, by rw [e2]; norm_num at h2 ⊢; linarith, ?_⟩
  rw [_root_.sq, mul_re, e2, e3]
  have b1 : 0.000001 ≤ r.1 + y.re / 2 ^ 20 := by norm_num at h2 ⊢; linarith
  have b2 : |y.im / 2 ^ 20| ≤ 0.000001 := by rw [abs_le]; constructor <;> norm_num <;> linarith
  have b3 := abs_le.1 b2
  nlinarith

/-- **The wide run**: the conditions hold in the whole bidisc, with a bound for the two functions. -/
theorem wide {e r : ℝ × ℝ} (h1 : 0.031 ≤ e.1) (h2 : 0.00001 ≤ r.1) {u v w : ℤ} {M₁ M₂ : ℕ} (k1 : |2 ^ 60 * e.1 - u| ≤ 1) (k2 : |2 ^ 60 * e.2 - v| ≤ 1) (k3 : |2 ^ 60 * r.1 - w| ≤ 1)
    (h : fN (2 ^ 60) (fun W => quotE W 26 0 44 ⟨u, v, 9007199254740994⟩ ⟨w, 0, 1099511627778⟩ (tst 0 0 0 0 (M₁ * 2 ^ 60) (M₂ * 2 ^ 60))) = true) :
    (∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → Ok ((e.1 + e.2 * I) + x / 2 ^ 7) (r.1 + y / 2 ^ 20)) ∧ Sep (sc g1 e r) M₁ ∧ Sep (sc g2 e r) M₂ := by
  have key : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → Ok ((e.1 + e.2 * I) + x / 2 ^ 7) (r.1 + y / 2 ^ 20) ∧ ‖sc g1 e r x y‖ ≤ M₁ ∧ ‖sc g2 e r x y‖ ≤ M₂ := by
    intro x y hx hy
    have i1 : In ((2 ^ 60 : ℕ) : ℝ) ((e.1 + e.2 * I) + x / 2 ^ 7) ⟨u, v, 9007199254740994⟩ := by
      simp only [In, B.c]
      have : (((2 ^ 60 : ℕ) : ℝ) : ℂ) * ((e.1 + e.2 * I) + x / 2 ^ 7) - (u + v * I) = ((2 ^ 60 * e.1 - u : ℝ) : ℂ) + ((2 ^ 60 * e.2 - v : ℝ) : ℂ) * I + 2 ^ 53 * x := by
        push_cast; ring
      rw [this]
      refine (norm_add_le _ _).trans ((add_le_add (b := 1 + 1) (d := (2 : ℝ) ^ 53) ((norm_add_le _ _).trans (add_le_add (b := 1) (d := 1) ?_ ?_)) ?_).trans (by norm_num))
      · rwa [Complex.norm_real]
      · rwa [norm_mul, norm_I, mul_one, Complex.norm_real]
      · rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
    have i2 : In ((2 ^ 60 : ℕ) : ℝ) (r.1 + y / 2 ^ 20) ⟨w, 0, 1099511627778⟩ := by
      simp only [In, B.c]
      have : (((2 ^ 60 : ℕ) : ℝ) : ℂ) * (r.1 + y / 2 ^ 20) - (w + ((0 : ℤ) : ℂ) * I) = ((2 ^ 60 * r.1 - w : ℝ) : ℂ) + 2 ^ 40 * y := by
        push_cast; ring
      rw [this]
      refine (norm_add_le _ _).trans ((add_le_add (b := 1) (d := (2 : ℝ) ^ 40) ?_ ?_).trans (by norm_num))
      · rwa [Complex.norm_real]
      · rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
    obtain ⟨o, a, b⟩ := tst_ok (by norm_num) (by norm_num) i1 i2 (good_of h1 h2 hx hy) h
    have z : (⟨((0 : ℤ) : ℝ) / ((2 ^ 60 : ℕ) : ℝ), ((0 : ℤ) : ℝ) / ((2 ^ 60 : ℕ) : ℝ)⟩ : ℂ) = 0 := by simp [Complex.ext_iff]
    have q : ∀ M : ℕ, ((M * 2 ^ 60 : ℕ) : ℝ) / ((2 ^ 60 : ℕ) : ℝ) = M := fun M => by push_cast; field_simp
    rw [z, sub_zero, q] at a b
    exact ⟨o, a, b⟩
  have dx : ∀ y : ℂ, ‖y‖ < 1 → DifferentiableOn ℂ (fun x => sc g1 e r x y) (Metric.ball 0 1) ∧ DifferentiableOn ℂ (fun x => sc g2 e r x y) (Metric.ball 0 1) := fun y hy =>
    holo (E := fun x => (e.1 + e.2 * I) + x / 2 ^ 7) (ρ := fun _ => r.1 + y / 2 ^ 20) Metric.isOpen_ball (by fun_prop) (by fun_prop) fun x hx =>
      (key x y (by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le) hy.le).1
  have dy : ∀ x : ℂ, ‖x‖ < 1 → DifferentiableOn ℂ (sc g1 e r x) (Metric.ball 0 1) ∧ DifferentiableOn ℂ (sc g2 e r x) (Metric.ball 0 1) := fun x hx =>
    holo (E := fun _ => (e.1 + e.2 * I) + x / 2 ^ 7) (ρ := fun y => r.1 + y / 2 ^ 20) Metric.isOpen_ball (by fun_prop) (by fun_prop) fun y hy =>
      (key x y hx.le (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)).1
  exact ⟨fun x y hx hy => (key x y hx hy).1, ⟨fun y hy => (dx y hy).1, fun x hx => (dy x hx).1, fun x y hx hy => (key x y hx.le hy.le).2.1⟩,
    fun y hy => (dx y hy).2, fun x hx => (dy x hx).2, fun x y hx hy => (key x y hx.le hy.le).2.2⟩

/-- **A run at a point.** -/
theorem point {e r : ℝ × ℝ} (h1 : 0.031 ≤ e.1) (h2 : 0.00001 ≤ r.1) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) {u v w : ℤ} (k1 : 2 ^ 360 * (e.1 + x / 2 ^ 7) = u)
    (k2 : 2 ^ 360 * e.2 = v) (k3 : 2 ^ 360 * (r.1 + y / 2 ^ 20) = w) {r1 i1 r2 i2 : ℤ} {t1 t2 : ℕ}
    (h : fN (2 ^ 360) (fun W => quotE W 240 74 130 ⟨u, v, 0⟩ ⟨w, 0, 0⟩ (tst r1 i1 r2 i2 t1 t2)) = true) :
    ‖sc g1 e r x y - (⟨r1 / 2 ^ 360, i1 / 2 ^ 360⟩ : ℂ)‖ ≤ t1 / 2 ^ 360 ∧ ‖sc g2 e r x y - (⟨r2 / 2 ^ 360, i2 / 2 ^ 360⟩ : ℂ)‖ ≤ t2 / 2 ^ 360 := by
  have ofR : ∀ {a b : ℝ}, a = b → (a : ℂ) = b := fun h => by rw [h]
  have i1 : In ((2 ^ 360 : ℕ) : ℝ) ((e.1 + e.2 * I) + (x : ℂ) / 2 ^ 7) ⟨u, v, 0⟩ := by
    simp only [In, B.c]
    have q1 := ofR k1
    have q2 := ofR k2
    push_cast at q1 q2
    have : (((2 ^ 360 : ℕ) : ℝ) : ℂ) * ((e.1 + e.2 * I) + (x : ℂ) / 2 ^ 7) - (u + v * I) = 0 := by rw [← q1, ← q2]; push_cast; ring
    rw [this]; simp
  have i2 : In ((2 ^ 360 : ℕ) : ℝ) (r.1 + (y : ℂ) / 2 ^ 20) ⟨w, 0, 0⟩ := by
    simp only [In, B.c]
    have q1 := ofR k3
    push_cast at q1
    have : (((2 ^ 360 : ℕ) : ℝ) : ℂ) * (r.1 + (y : ℂ) / 2 ^ 20) - (w + ((0 : ℤ) : ℂ) * I) = 0 := by rw [← q1]; push_cast; ring
    rw [this]; simp
  obtain ⟨-, a, b⟩ := tst_ok (by positivity) (by norm_num) i1 i2 (good_of h1 h2 (by rwa [Complex.norm_real]) (by rwa [Complex.norm_real])) h
  rw [show ((2 ^ 360 : ℕ) : ℝ) = 2 ^ 360 by push_cast; rfl] at a b
  exact ⟨a, b⟩

/-- the difference of two values and a slope -/
theorem slope_le {x1 y1 x0 y0 p q τ : ℝ} (h : |x1 - x0 - p / 2 ^ 56| + |y1 - y0 - q / 2 ^ 56| ≤ τ) : ‖(⟨x1, y1⟩ : ℂ) - ⟨x0, y0⟩ - ⟨p, q⟩ / 2 ^ 56‖ ≤ τ := by
  refine (norm_le_abs_re_add_abs_im _).trans (le_trans (le_of_eq ?_) h)
  rw [show (⟨p, q⟩ : ℂ) / 2 ^ 56 = ⟨p, q⟩ * ((1 / 2 ^ 56 : ℝ) : ℂ) by push_cast; ring]
  simp only [sub_re, sub_im, re_mul_ofReal, im_mul_ofReal]
  congr 2 <;> ring

end LevelCrossing.Loc
