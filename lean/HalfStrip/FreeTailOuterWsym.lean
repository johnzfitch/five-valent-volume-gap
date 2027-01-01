/-
The outer part of a tail, 7: the symbols of the wave operators satisfy the bounds of `Sym`.
-/
import HalfStrip.FreeTailOuterSym

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem sym_ineq1 {r y Y A n : ℝ} (hr : 0 < r) (h2 : r ≤ Y) (h1 : r ≤ y) (g1 : n ^ 2 * y ≤ A ^ 2 * r ^ 3) : (n / (2 * Y)) ^ 2 ≤ A ^ 2 * (y / Y) ∧
    (n / (2 * Y) * (y / Y)) ^ 2 ≤ A ^ 2 * (y / Y) := by
  have hy : 0 < y := hr.trans_le h1
  have hY : 0 < Y := hr.trans_le h2
  have k1 : n ^ 2 * y ≤ A ^ 2 * (y ^ 2 * Y) := g1.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul h1 h1 hr.le hy.le]) (sq_nonneg A))
  have k2 : n ^ 2 * y ≤ A ^ 2 * Y ^ 3 := g1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h2 3) (sq_nonneg A))
  constructor
  · have : n ^ 2 ≤ A ^ 2 * (y * Y) := by
      refine le_of_mul_le_mul_right ?_ hy; nlinarith
    rw [div_pow, div_le_iff₀ (by positivity)]
    have e : A ^ 2 * (y / Y) * (2 * Y) ^ 2 = 4 * (A ^ 2 * (y * Y)) := by field_simp; ring
    rw [e]; nlinarith [mul_nonneg (sq_nonneg A) (mul_pos hy hY).le]
  · have e : (n / (2 * Y) * (y / Y)) ^ 2 = (n ^ 2 * y) * (y / (4 * Y ^ 4)) := by field_simp; ring
    rw [e]
    calc _ ≤ A ^ 2 * Y ^ 3 * (y / (4 * Y ^ 4)) := by gcongr
      _ = A ^ 2 * (y / Y) / 4 := by field_simp
      _ ≤ _ := by have : 0 ≤ A ^ 2 * (y / Y) := by positivity
                  linarith

theorem sym_ineq2 {r y Y A n m D l : ℝ} (hr : 0 < r) (h2 : r ≤ Y) (h1 : r ≤ y) (hA : 0 ≤ A) (n0 : 0 ≤ n) (m0 : 0 ≤ m) (l0 : 0 ≤ l) (D0 : 0 ≤ D)
    (g2 : n * y ≤ A * r ^ 3) (g3 : m * y ≤ A * r) (hD : D ≤ 1 / (Y * y)) :
    (2 * y * (1 / 2 * (m / Y + n * (l / 2 * D) / Y + n / (2 * Y ^ 3)))) ^ 2 ≤ 4 * A ^ 2 * (1 + l) ^ 2 * (y / Y) := by
  have hy : 0 < y := hr.trans_le h1
  have hY : 0 < Y := hr.trans_le h2
  have hrr : r ^ 2 ≤ y * Y := by nlinarith
  have hq : (r / Y) ^ 2 ≤ y / Y := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hY]; nlinarith [mul_le_mul_of_nonneg_right hrr hY.le]
  have t1 : m * y / Y ≤ A * (r / Y) := by rw [← mul_div_assoc]; gcongr
  have t2 : n * y * D / Y ≤ A * (r / Y) := by
    calc n * y * D / Y ≤ A * r ^ 3 * (1 / (Y * y)) / Y := by gcongr
      _ = A * (r / Y) * (r ^ 2 / (y * Y)) := by field_simp
      _ ≤ A * (r / Y) * 1 := by gcongr; rw [div_le_one (by positivity)]; exact hrr
      _ = _ := mul_one _
  have t3 : n * y / Y ^ 3 ≤ A * (r / Y) := by
    calc n * y / Y ^ 3 ≤ A * r ^ 3 / Y ^ 3 := by gcongr
      _ = A * (r / Y) * (r / Y) ^ 2 := by field_simp
      _ ≤ A * (r / Y) * 1 := by gcongr; exact pow_le_one₀ (by positivity) (by rw [div_le_one hY]; exact h2)
      _ = _ := mul_one _
  have t : 2 * y * (1 / 2 * (m / Y + n * (l / 2 * D) / Y + n / (2 * Y ^ 3))) ≤ 2 * A * (1 + l) * (r / Y) := by
    have e : 2 * y * (1 / 2 * (m / Y + n * (l / 2 * D) / Y + n / (2 * Y ^ 3))) = m * y / Y + l / 2 * (n * y * D / Y) + 1 / 2 * (n * y / Y ^ 3) := by
      field_simp
    rw [e]
    have hh : 0 ≤ A * (r / Y) := by positivity
    have := mul_le_mul_of_nonneg_left t2 (show 0 ≤ l / 2 by positivity)
    nlinarith [mul_nonneg l0 hh]
  calc _ ≤ (2 * A * (1 + l) * (r / Y)) ^ 2 := pow_le_pow_left₀ (by positivity) t 2
    _ = 4 * A ^ 2 * (1 + l) ^ 2 * (r / Y) ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem ang'_le {c v z : ℝ} (hz : 0 < z) (hv : v ^ 2 ≤ c ^ 2) {Y y : ℝ} (hy : 0 < y) (hY : 0 < Y) (e : √(z + (c ^ 2 - v ^ 2)) = Y) (h1 : y ^ 2 ≤ z + c ^ 2) :
    |ang' c v z| ≤ 1 / (2 * (Y * y)) := by
  have hl : 0 < z + c ^ 2 := by nlinarith [sq_nonneg c]
  have hvl : |v| * y ≤ z + c ^ 2 := by
    have a1 : |v| ≤ √(z + c ^ 2) := Real.abs_le_sqrt (by linarith)
    have a2 : y ≤ √(z + c ^ 2) := Real.le_sqrt_of_sq_le h1
    calc |v| * y ≤ √(z + c ^ 2) * √(z + c ^ 2) := mul_le_mul a1 a2 hy.le (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hl.le
  rw [ang', e, abs_div, abs_neg, abs_of_pos (show 0 < 2 * (z + c ^ 2) * Y by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hvl hY.le]

/-- The symbol in the variable `y`. -/
noncomputable def ysym (b : ℝ) (S : ℝ → ℂ) (y : ℝ) : ℂ := if √b < y then S (y ^ 2 - b) else 0

theorem norm_wsym {c lam v v₀ z : ℝ} (α : ℝ → ℂ) : ‖wsym c lam v v₀ α z‖ = ‖α z‖ / (2 * √(z + (c ^ 2 - v ^ 2))) := by
  rw [wsym, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]; simp

theorem norm_wsym' {c lam v v₀ z : ℝ} (α α' : ℝ → ℂ) : ‖wsym' c lam v v₀ α α' z‖ ≤ 1 / 2 * (‖α' z‖ / √(z + (c ^ 2 - v ^ 2)) +
    ‖α z‖ * (|lam| / 2 * |ang' c v z - ang' c v₀ z|) / √(z + (c ^ 2 - v ^ 2)) + ‖α z‖ / (2 * √(z + (c ^ 2 - v ^ 2)) ^ 3)) := by
  have hn : ‖((√(z + (c ^ 2 - v ^ 2)) : ℝ) : ℂ)‖ = √(z + (c ^ 2 - v ^ 2)) := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [wsym', norm_mul, norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_I]
  refine mul_le_mul (by simp) ?_ (norm_nonneg _) (by norm_num)
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_div, hn]
  · rw [norm_div, hn, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_two]
  · rw [norm_div, norm_mul, norm_pow, hn]; simp

theorem Amp.sym {c lam v v₀ A : ℝ} {α α' : ℝ → ℂ} (hv : v ^ 2 ≤ c ^ 2) (hv₀ : v₀ ^ 2 ≤ c ^ 2) (h : Amp (c ^ 2 - v₀ ^ 2) A α α') :
    Sym (c ^ 2 - v ^ 2) (c ^ 2 - v₀ ^ 2) (4 * A ^ 2 * (1 + |lam|) ^ 2) (ysym (c ^ 2 - v₀ ^ 2) (wsym c lam v v₀ α))
      (fun y => 2 * y * ysym (c ^ 2 - v₀ ^ 2) (wsym' c lam v v₀ α α') y) := by
  obtain ⟨η, N, hη, h0⟩ := h.supp
  set b := c ^ 2 - v₀ ^ 2 with hb
  have hb0 : 0 ≤ b := by linarith
  have hA := h.hA
  have hAA : A ^ 2 ≤ 4 * A ^ 2 * (1 + |lam|) ^ 2 := by
    have : 1 ≤ (1 + |lam|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg lam])
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg A), sq_nonneg A]
  have r1 : √b < √(b + η) := Real.sqrt_lt_sqrt hb0 (by linarith)
  -- both symbols vanish for `y² - b < η`
  have z0 : ∀ y, y < √(b + η) → ∀ z, y ^ 2 - b = z → √b < y → α z = 0 := by
    intro y hy z hz hby
    refine h0 z fun hh => ?_
    have : y ^ 2 < b + η := (Real.lt_sqrt ((Real.sqrt_nonneg b).trans hby.le)).mp hy
    linarith [hh.1]
  have z1 : ∀ y, y < √(b + η) → ysym b (wsym c lam v v₀ α) y = 0 := by
    intro y hy; unfold ysym; split_ifs with hby
    · rw [wsym, z0 y hy _ rfl hby]; simp
    · rfl
  have z0' : ∀ z, z < η → 0 < z → α' z = 0 := by
    intro z hz hz0
    have : α =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hz] with x hx using h0 x fun hh => absurd hh.1 (not_le.mpr hx)
    exact (h.der z hz0).unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq this)
  have pos : ∀ y, √b < y → 0 < y ^ 2 - b := fun y hy => by have := (Real.sqrt_lt' ((Real.sqrt_nonneg b).trans_lt hy)).mp hy; linarith
  have z2 : ∀ y, y < √(b + η) → ysym b (wsym' c lam v v₀ α α') y = 0 := by
    intro y hy; unfold ysym; split_ifs with hby
    · have : y ^ 2 < b + η := (Real.lt_sqrt ((Real.sqrt_nonneg b).trans hby.le)).mp hy
      rw [wsym', z0 y hy _ rfl hby, z0' _ (by linarith) (pos y hby)]; simp
    · rfl
  have near1 : ∀ y, √b < y → ∀ S : ℝ → ℂ, ysym b S =ᶠ[𝓝 y] fun y => S (y ^ 2 - b) := by
    intro y hy S; filter_upwards [Ioi_mem_nhds hy] with x hx; rw [ysym, ite_eq_left (mem_Ioi.mp hx)]
  have facts : ∀ y, √b < y → 0 < √(y ^ 2 - b) ∧ √(y ^ 2 - b) ≤ y ∧ √(y ^ 2 - b + b) = y ∧ √(y ^ 2 - b) ≤ cv b (c ^ 2 - v ^ 2) y ∧ 0 < y ∧
      √(y ^ 2 - b + (c ^ 2 - v ^ 2)) = cv b (c ^ 2 - v ^ 2) y := by
    intro y hy
    have h1 := pos y hy
    have hy0 := (Real.sqrt_nonneg b).trans_lt hy
    exact ⟨Real.sqrt_pos.mpr h1, Real.sqrt_le_iff.mpr ⟨hy0.le, by linarith⟩, by rw [sub_add_cancel, Real.sqrt_sq hy0.le],
      Real.sqrt_le_sqrt (by linarith), hy0, rfl⟩
  refine ⟨by linarith, hb0, by positivity, fun y => ?_, ?_, ⟨√(b + η), √(b + |N|), r1, fun y hy => ?_⟩, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hy : √b < y
    · have d := (hasDerivAt_wsym (lam := lam) h (pos y hy) hv hv₀).scomp y ((hasDerivAt_pow 2 y).sub_const b)
      refine (d.congr_of_eventuallyEq (near1 y hy _)).congr_deriv ?_
      rw [ysym, ite_eq_left hy]; simp
    · have hy' : y < √(b + η) := (not_lt.mp hy).trans_lt r1
      rw [z2 y hy', mul_zero]
      refine (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hy'] with x hx using z1 x hx
  · refine (by fun_prop : Continuous fun y : ℝ => (2 : ℂ) * y).mul (continuous_iff_continuousAt.mpr fun y => ?_)
    by_cases hy : √b < y
    · refine ContinuousAt.congr_of_eventuallyEq ?_ (near1 y hy _)
      have p := pos y hy
      have c1 : ContinuousAt (fun y : ℝ => y ^ 2 - b) y := by fun_prop
      refine ContinuousAt.comp (g := wsym' c lam v v₀ α α') ?_ c1
      have p1 : √(y ^ 2 - b + (c ^ 2 - v ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have p2 : √(y ^ 2 - b + (c ^ 2 - v₀ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have p3 : 2 * (y ^ 2 - b + c ^ 2) ≠ 0 := by nlinarith [sq_nonneg c]
      have q1 := (h.der _ p).continuousAt
      have q2 := h.cont.continuousAt (Ioi_mem_nhds p)
      have q3 := (hasDerivAt_ang (c := c) (v := v) (z := y ^ 2 - b) (by linarith)).continuousAt
      have q4 := (hasDerivAt_ang (c := c) (v := v₀) (z := y ^ 2 - b) (by linarith)).continuousAt
      have q5 : ContinuousAt (ang' c v) (y ^ 2 - b) := by unfold ang'; fun_prop (disch := simp_all)
      have q6 : ContinuousAt (ang' c v₀) (y ^ 2 - b) := by unfold ang'; fun_prop (disch := simp_all)
      have p1' : ((√(y ^ 2 - b + (c ^ 2 - v ^ 2)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p1
      unfold wsym'
      fun_prop (disch := simp_all)
    · have hy' : y < √(b + η) := (not_lt.mp hy).trans_lt r1
      refine ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y := (0 : ℂ))) ?_
      filter_upwards [Iio_mem_nhds hy'] with x hx using z2 x hx
  · rcases lt_or_ge y (√(b + η)) with h1 | h1
    · exact z1 y h1
    · have h2 : √(b + |N|) < y := not_le.mp fun hh => hy ⟨h1, hh⟩
      have h3 : b + |N| < y ^ 2 := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt h2)).mp h2
      rw [ysym, ite_eq_left (r1.trans_le h1), wsym, h0 _ fun hh => ?_]
      · simp
      · linarith [hh.2, le_abs_self N]
  · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := facts y hy
    have g1 := h.b1 _ (pos y hy)
    rw [f3] at g1
    rw [ysym, ite_eq_left hy, norm_wsym, f6]
    exact (sym_ineq1 f1 f4 f2 g1).1.trans (mul_le_mul_of_nonneg_right hAA (div_nonneg f5.le (f1.trans_le f4).le))
  · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := facts y hy
    have p := pos y hy
    have g2 := h.b2 _ p
    have g3 := h.b3 _ p
    rw [f3] at g2 g3
    have hY := f1.trans_le f4
    have D : |ang' c v (y ^ 2 - b) - ang' c v₀ (y ^ 2 - b)| ≤ 1 / (cv b (c ^ 2 - v ^ 2) y * y) := by
      have d1 := ang'_le p hv f5 hY f6 (by nlinarith [sq_nonneg v₀])
      have d2 := ang'_le p hv₀ (y := cv b (c ^ 2 - v ^ 2) y) hY f5 f3 (by rw [← f6, Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg v])
      refine (abs_sub _ _).trans ((add_le_add d1 d2).trans (le_of_eq ?_))
      field_simp; norm_num
    have n1 := norm_wsym' (c := c) (lam := lam) (v := v) (v₀ := v₀) (z := y ^ 2 - b) α α'
    rw [f6] at n1
    refine le_trans ?_ (sym_ineq2 f1 f4 f2 hA (norm_nonneg _) (norm_nonneg _) (abs_nonneg lam) (abs_nonneg _) g2 g3 D)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [ysym, ite_eq_left hy, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg f5.le]
    simp only [Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left n1 (by positivity)
  · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := facts y hy
    have g1 := h.b1 _ (pos y hy)
    rw [f3] at g1
    rw [ysym, ite_eq_left hy, norm_mul, norm_wsym, f6, Complex.norm_real, Real.norm_of_nonneg (div_nonneg f5.le (f1.trans_le f4).le)]
    exact (sym_ineq1 f1 f4 f2 g1).2.trans (mul_le_mul_of_nonneg_right hAA (div_nonneg f5.le (f1.trans_le f4).le))

end HalfStrip.FreeTail.Outer
