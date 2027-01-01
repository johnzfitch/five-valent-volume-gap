/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Sections 3 and 4: the two functions `g1`, `g2` of the eigenvalue `E` and of `ρ = c²`, the convergence of
the quotient at infinity with an explicit error, and the criterion for a singular value in terms of `g1` and `g2`.
-/
import LevelCrossing.Chain
import LevelCrossing.Ray
import LevelCrossing.Test

namespace LevelCrossing.Loc

open PhaseRule PhaseRule.Connection PhaseRule.LinearTest Complex Ser Filter Topology HalfStrip

/-- the limit of `V / U` at infinity -/
noncomputable def lm (a D H : ℂ) : ℂ := limUnder atTop fun n : ℕ => yV a D H n / yU a D H n

noncomputable def g1 (E ρ : ℂ) : ℂ :=
  (nF (pA E ρ) (pD ρ) (pH ρ) / nB (pA E ρ) (pD ρ) (pH ρ) - nC (pA E ρ) (pD ρ) (pH ρ) / nA (pA E ρ) (pD ρ) (pH ρ)) / pA E ρ
noncomputable def g2 (E ρ : ℂ) : ℂ :=
  (lm (pA E ρ) (pD ρ) (pH ρ) - nC (pA E ρ) (pD ρ) (pH ρ) / nA (pA E ρ) (pD ρ) (pH ρ)) / pA E ρ

/-- the conditions on the parameters -/
structure Ok (E ρ : ℂ) : Prop where
  ha : ‖pA E ρ‖ ≤ 1
  hD : ‖pD ρ‖ ≤ 1
  hH : ‖pH ρ‖ ≤ 1
  ha0 : pA E ρ ≠ 0
  hdl : dl (pA E ρ) (pD ρ) (pH ρ) ≠ 0
  hA : nA (pA E ρ) (pD ρ) (pH ρ) ≠ 0
  hB : nB (pA E ρ) (pD ρ) (pH ρ) ≠ 0
  hU : (iU (pA E ρ) (pD ρ) (pH ρ)).1 ≠ 0
  hU' : -0.66 ≤ ((iU (pA E ρ) (pD ρ) (pH ρ)).2 / (iU (pA E ρ) (pD ρ) (pH ρ)).1).re
  hw : w0 (pA E ρ) (pD ρ) (pH ρ) ≠ 0
  hg : Good 0.15 E ρ

theorem pw_pos {x : ℝ} : pw x ≠ 0 := exp_ne_zero _
theorem pw_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : ‖pw x‖ ≤ ‖pw y‖ := by
  rw [pw_real hx, pw_real (hx.trans_le h), Complex.norm_real, Complex.norm_real]
  have h0 : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.2 (by linarith)
  have h1 : Real.sinh (x / 2) ≤ Real.sinh (y / 2) := Real.sinh_le_sinh.2 (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h0.le _), Real.norm_of_nonneg (Real.rpow_nonneg (h0.le.trans h1) _)]
  exact Real.rpow_le_rpow h0.le h1 (by norm_num)

theorem half_pos' : 0 < xz (1 / 2) := xz_pos (by norm_num)

theorem half_sc : ∃ s c : ℝ, sinh ((xz (1 / 2) : ℂ) / 2) = s ∧ cosh ((xz (1 / 2) : ℂ) / 2) = c ∧ s ^ 2 = 1 / 2 ∧ c ^ 2 = 3 / 2 ∧ 0 < s ∧ 0 < c := by
  have e1 : sinh ((xz (1 / 2) : ℂ) / 2) = (Real.sinh (xz (1 / 2) / 2) : ℝ) := by push_cast; rfl
  have e2 : cosh ((xz (1 / 2) : ℂ) / 2) = (Real.cosh (xz (1 / 2) / 2) : ℝ) := by push_cast; rfl
  have h1 : Real.sinh (xz (1 / 2) / 2) ^ 2 = 1 / 2 := by
    have := sinh_xz_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [e1] at this; exact_mod_cast this
  exact ⟨_, _, e1, e2, h1, by rw [Real.cosh_sq, h1]; norm_num, Real.sinh_pos_iff.2 (by linarith [half_pos']), Real.cosh_pos _⟩

/-- the data in the form that the ray needs -/
theorem dat_half {f : ℂ → ℂ} {p : ℂ × ℂ} (h : Dat f (1 / 2) p) : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 3 ∧ f (xz (1 / 2)) = pw (xz (1 / 2)) * p.1 ∧
    deriv f (xz (1 / 2)) = pw (xz (1 / 2)) * (r * (3 / 4 * p.1 + p.2)) := by
  obtain ⟨s, c, e1, e2, h1, h2, h3, h4⟩ := half_sc
  refine ⟨2 * (s * c), by positivity, by rw [show (2 * (s * c)) ^ 2 = 4 * (s ^ 2 * c ^ 2) by ring, h1, h2]; norm_num, h.1, ?_⟩
  rw [h.2, e1, e2]
  have h5 : (s : ℂ) ^ 2 = 1 / 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h1 |>.trans (by push_cast; rfl)
  have h6 : (s : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  have h7 : (c : ℂ) / s = 2 * (s * c) := by rw [div_eq_iff h6]; linear_combination (-2 * c : ℂ) * h5
  rw [h7]; push_cast; ring

theorem xz_zn {n : ℕ} : xz (1 / 2) ≤ xz (zn n) := by
  refine xz_mono ?_
  unfold zn
  have : (1 : ℝ) ≤ (5 / 4) ^ n := one_le_pow₀ (by norm_num)
  linarith

theorem xz_top : Tendsto (fun n => xz (zn n)) atTop atTop := by
  have h1 : Tendsto zn atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5 / 4)).atTop_div_const two_pos
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h1.eventually_ge_atTop (Real.sinh (|b|) ^ 2)] with n hn
  have h2 : Real.sinh |b| ≤ √(zn n) := Real.le_sqrt_of_sq_le hn
  have h3 := Real.arsinh_le_arsinh.2 h2
  rw [Real.arsinh_sinh] at h3
  rw [xz]; linarith [le_abs_self b, abs_nonneg b]

/-- the two linear equations for a multiplier `μ` of `V + x U` -/
def crossRel (E ρ x μ : ℂ) : Prop :=
  -I * (nC (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ) - Real.pi * I * pA E ρ * (nA (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ)) +
      x * (nA (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ))) =
    μ * (nC (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ) + Real.pi * I * pA E ρ * (nA (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ)) +
      x * (nA (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ))) ∧
  I * (nF (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ) - Real.pi * I * pA E ρ * (nB (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ)) +
      x * (nB (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ))) =
    μ * (nF (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ) + Real.pi * I * pA E ρ * (nB (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ)) +
      x * (nB (pA E ρ) (pD ρ) (pH ρ) / dl (pA E ρ) (pD ρ) (pH ρ)))

section
variable {E ρ : ℂ} (h : Ok E ρ)
include h

/-- The two solutions with all their properties. -/
theorem Ok.pair : ∃ U V : ℂ → ℂ, Sol P0 (cf E ρ) U ∧ Sol P0 (cf E ρ) V ∧
    Set.EqOn U (fun w => pw w * fU (pA E ρ) (pD ρ) (pH ρ) w) (Bx (7 / 5) 0 (1 / 10)) ∧
    Set.EqOn V (fun w => pw w * fV (pA E ρ) (pD ρ) (pH ρ) w) (Bx (7 / 5) 0 (1 / 10)) ∧
    (∀ x μ : ℂ, crossRel E ρ x μ → ∀ w ∈ P0, V (w + 2 * Real.pi * I) + x * U (w + 2 * Real.pi * I) = μ * (V w + x * U w)) ∧
    Up 0.15 U (xz (1 / 2)) ∧ (∀ w ∈ P0, wr U V w = wr U V (xz (1 / 2))) ∧ wr U V (xz (1 / 2)) ≠ 0 ∧
    ‖wr U V (xz (1 / 2))‖ ≤ 1.8 * (‖pw (xz (1 / 2))‖ ^ 2 * ‖w0 (pA E ρ) (pD ρ) (pH ρ)‖) ∧
    ∀ n, U (xz (zn n)) = pw (xz (zn n)) * yU (pA E ρ) (pD ρ) (pH ρ) n ∧ V (xz (zn n)) = pw (xz (zn n)) * yV (pA E ρ) (pD ρ) (pH ρ) n := by
  obtain ⟨U, V, hU, hV, eU, eV, hm⟩ := exists_pair h.ha h.hD h.hH (cross_of h.hdl)
  obtain ⟨dU, dV⟩ := dat_init h.ha h.hD h.hH eU eV
  have hw := h.hw
  have hU0 := h.hU
  have hU1 := h.hU'
  set p := iU (pA E ρ) (pD ρ) (pH ρ) with hp
  set q := iV (pA E ρ) (pD ρ) (pH ρ) with hq
  obtain ⟨r, hr0, hr2, u1, u2⟩ := dat_half dU
  obtain ⟨r', hr0', hr2', v1, v2⟩ := dat_half dV
  have hrr : r' = r := by
    have : (r' - r) * (r' + r) = 0 := by linear_combination hr2' - hr2
    rcases mul_eq_zero.1 this with h | h <;> linarith
  subst hrr
  have hP := pw_pos (x := xz (1 / 2))
  have hr18 : r' ≤ 1.8 := by nlinarith
  have hr17 : 1.7 ≤ r' := by nlinarith
  have hwr : wr U V (xz (1 / 2)) = pw (xz (1 / 2)) ^ 2 * (r' * w0 (pA E ρ) (pD ρ) (pH ρ)) := by
    rw [wr, u1, u2, v1, v2, w0]; ring
  have hrc : (r' : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨U, V, hU, hV, eU, eV, fun x μ hx => hm x μ hx.1 hx.2, ⟨?_, ?_⟩, fun w hwP => hU.wr_const hV isOpen_P0 ?_ hwP (by simpa [P0] using half_pos'), ?_, ?_, fun n => ?_⟩
  · rw [u1]; exact mul_ne_zero hP hU0
  · rw [u1, u2, map_mul]
    set P := pw (xz (1 / 2))
    have e : starRingEnd ℂ P * starRingEnd ℂ p.1 * (P * (r' * (3 / 4 * p.1 + p.2))) = ((‖P * p.1‖ ^ 2 * r' : ℝ) : ℂ) * (((3 / 4 : ℝ) : ℂ) + p.2 / p.1) := by
      rw [norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      push_cast
      rw [← mul_conj, ← mul_conj]
      field_simp
    rw [e, re_ofReal_mul, add_re, ofReal_re]
    have h0 : 0 ≤ ‖P * p.1‖ ^ 2 := by positivity
    have h1 : 0.15 ≤ r' * (3 / 4 + (p.2 / p.1).re) := by nlinarith
    calc _ ≤ ‖P * p.1‖ ^ 2 * (r' * (3 / 4 + (p.2 / p.1).re)) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring
  · exact (convex_halfSpace_re_gt 0).isPreconnected
  · rw [hwr]; exact mul_ne_zero (pow_ne_zero 2 hP) (mul_ne_zero hrc hw)
  · rw [hwr, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have h0 : 0 ≤ ‖pw (xz (1 / 2))‖ ^ 2 * ‖w0 (pA E ρ) (pD ρ) (pH ρ)‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hr18 h0]
  · exact ⟨(dat_ch hU dU n).1, (dat_ch hV dV n).1⟩

/-- **The quotient at infinity** and its error. -/
theorem Ok.lim : Tendsto (fun n : ℕ => yV (pA E ρ) (pD ρ) (pH ρ) n / yU (pA E ρ) (pD ρ) (pH ρ) n) atTop (𝓝 (lm (pA E ρ) (pD ρ) (pH ρ))) ∧
    ∀ n, yU (pA E ρ) (pD ρ) (pH ρ) n ≠ 0 ∧
      ‖yV (pA E ρ) (pD ρ) (pH ρ) n / yU (pA E ρ) (pD ρ) (pH ρ) n - lm (pA E ρ) (pD ρ) (pH ρ)‖ ≤
        6 * ‖w0 (pA E ρ) (pD ρ) (pH ρ)‖ / ‖yU (pA E ρ) (pD ρ) (pH ρ) n‖ ^ 2 ∧
      ‖yV (pA E ρ) (pD ρ) (pH ρ) n / yU (pA E ρ) (pD ρ) (pH ρ) n - lm (pA E ρ) (pD ρ) (pH ρ)‖ ≤
        6 * ‖w0 (pA E ρ) (pD ρ) (pH ρ)‖ / ‖(iU (pA E ρ) (pD ρ) (pH ρ)).1‖ ^ 2 * Real.exp (-(2 * 0.15 * (xz (zn n) - xz (1 / 2)))) := by
  obtain ⟨U, V, hU, hV, -, -, -, hup, hW, -, hWn, hy⟩ := h.pair
  obtain ⟨L, hL, hb⟩ := ratio_limit (by norm_num) h.hg hU hV half_pos' hup hW
  set u := yU (pA E ρ) (pD ρ) (pH ρ)
  set v := yV (pA E ρ) (pD ρ) (pH ρ)
  have hP : ∀ n, pw (xz (zn n)) ≠ 0 := fun n => pw_pos
  have hr : ∀ n, V (xz (zn n)) / U (xz (zn n)) = v n / u n := fun n => by rw [(hy n).1, (hy n).2, mul_div_mul_left _ _ (hP n)]
  have h1 : Tendsto (fun n : ℕ => v n / u n) atTop (𝓝 L) := (hL.comp xz_top).congr fun n => hr n
  have hlm : lm (pA E ρ) (pD ρ) (pH ρ) = L := h1.limUnder_eq
  rw [hlm]
  have key : ∀ n, u n ≠ 0 := fun n hn => (hb _ xz_zn).1 (by rw [(hy n).1, hn, mul_zero])
  have hn0 : ∀ n, 0 < ‖u n‖ := fun n => norm_pos_iff.2 (key n)
  have hP0 : 0 < ‖pw (xz (1 / 2))‖ := norm_pos_iff.2 pw_pos
  have hc : ∀ n, ‖wr U V (xz (1 / 2))‖ / (2 * 0.15 * ‖U (xz (zn n))‖ ^ 2) ≤ 6 * ‖w0 (pA E ρ) (pD ρ) (pH ρ)‖ / ‖u n‖ ^ 2 := fun n => by
    have h2 := pw_mono half_pos' (xz_zn (n := n))
    have h3 : ‖pw (xz (1 / 2))‖ ^ 2 ≤ ‖pw (xz (zn n))‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [(hy n).1, norm_mul, mul_pow, div_le_div_iff₀ (by have := hP0.trans_le h2; have := hn0 n; positivity) (pow_pos (hn0 n) 2)]
    calc _ ≤ 1.8 * (‖pw (xz (1 / 2))‖ ^ 2 * ‖w0 (pA E ρ) (pD ρ) (pH ρ)‖) * ‖u n‖ ^ 2 := mul_le_mul_of_nonneg_right hWn (by positivity)
      _ ≤ 1.8 * (‖pw (xz (zn n))‖ ^ 2 * ‖w0 (pA E ρ) (pD ρ) (pH ρ)‖) * ‖u n‖ ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨h1, fun n => ⟨key n, ?_, ?_⟩⟩
  · rw [← hr n]; exact (hb _ xz_zn).2.2.trans (hc n)
  · rw [← hr n]
    refine (hb _ xz_zn).2.1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h4 := hc 0
    rwa [show zn 0 = 1 / 2 by simp [zn], show u 0 = (iU (pA E ρ) (pD ρ) (pH ρ)).1 from rfl] at h4

end

/-- **The criterion**: `Re g1 = 0`, `g1 ≠ 0`, `Re g2 = 0`. -/
theorem singular_g {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {E : ℂ} (hE : 0 < E.im) (h : Ok E ((c ^ 2 : ℝ) : ℂ)) (h1 : (g1 E ((c ^ 2 : ℝ) : ℂ)).re = 0)
    (h1' : g1 E ((c ^ 2 : ℝ) : ℂ) ≠ 0) (h2 : (g2 E ((c ^ 2 : ℝ) : ℂ)).re = 0) :
    IsSingular (stripGraph (1 : ℕ) ((1 : ℕ) / 2) (3 : ℤ) c (Even 1)) (4 * E.im) := by
  obtain ⟨U, V, hU, hV, eU, eV, hm, hup, hW, hW0, -, hy⟩ := h.pair
  obtain ⟨L, hL, hb⟩ := ratio_limit (by norm_num) h.hg hU hV half_pos' hup hW
  have hlm : lm (pA E ((c ^ 2 : ℝ) : ℂ)) (pD ((c ^ 2 : ℝ) : ℂ)) (pH ((c ^ 2 : ℝ) : ℂ)) = L := by
    refine Tendsto.limUnder_eq ((hL.comp xz_top).congr fun n => ?_)
    simp only [Function.comp]
    rw [(hy n).1, (hy n).2, mul_div_mul_left _ _ pw_pos]
  have hR0 := div_div_div_cancel_right₀ h.hdl (nC (pA E ((c ^ 2 : ℝ) : ℂ)) (pD ((c ^ 2 : ℝ) : ℂ)) (pH ((c ^ 2 : ℝ) : ℂ))) (nA (pA E ((c ^ 2 : ℝ) : ℂ)) (pD ((c ^ 2 : ℝ) : ℂ)) (pH ((c ^ 2 : ℝ) : ℂ)))
  have hR1 := div_div_div_cancel_right₀ h.hdl (nF (pA E ((c ^ 2 : ℝ) : ℂ)) (pD ((c ^ 2 : ℝ) : ℂ)) (pH ((c ^ 2 : ℝ) : ℂ))) (nB (pA E ((c ^ 2 : ℝ) : ℂ)) (pD ((c ^ 2 : ℝ) : ℂ)) (pH ((c ^ 2 : ℝ) : ℂ)))
  refine singular_of hc hc1 hE h.ha h.hD h.hH h.ha0 (div_ne_zero h.hA h.hdl) (div_ne_zero h.hB h.hdl) hU hV eU eV (fun x μ h1 h2 => hm x μ ⟨h1, h2⟩) ?_ hL ?_ ?_ ?_ ?_
  · rw [hW 2 (by simp [P0])]; exact hW0
  · filter_upwards [eventually_ge_atTop (xz (1 / 2))] with x hx using (hb x hx).1
  · rw [hR0, hR1]; exact h1
  · rw [hR0, hR1]; intro h3; exact h1' (by rw [g1, h3, sub_self, zero_div])
  · rw [hR0, ← hlm]; exact h2

end LevelCrossing.Loc
