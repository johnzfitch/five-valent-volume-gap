/-
The corner with two zero traces, part 9: the a priori estimate on the quadrant. For all `h` of the weighted space the norm of `h` is at most
`C / (1/2 - γ₂)` times the norm of `h - κ W₀ I h`, `κ = 4 m² - 1`, and `C` depends on `m` and `γ₁` only.
-/
import HalfStrip.CornerSpace

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

theorem Slice.mono {c c' : ℝ} {f : ℝ → ℝ → ℝ} (h : Slice c f) (hc : c ≤ c') : Slice c' f := ⟨h.cont, fun y x hx => h.zero y x (hc.trans hx)⟩

theorem Wave.add {ν c M c' M' : ℝ} {F Fy Fyy Fx Fxx Fxy k F' Fy' Fyy' Fx' Fxx' Fxy' k' : ℝ → ℝ → ℝ} (h : Wave ν c M F Fy Fyy Fx Fxx Fxy k)
    (h' : Wave ν c' M' F' Fy' Fyy' Fx' Fxx' Fxy' k') :
    Wave ν (max c c') (M + M') (fun y x => F y x + F' y x) (fun y x => Fy y x + Fy' y x) (fun y x => Fyy y x + Fyy' y x)
      (fun y x => Fx y x + Fx' y x) (fun y x => Fxx y x + Fxx' y x) (fun y x => Fxy y x + Fxy' y x) (fun y x => k y x + k' y x) := by
  have l1 := le_max_left c c'
  have l2 := le_max_right c c'
  have B : ∀ {a b : ℝ}, |a| ≤ M → |b| ≤ M' → |a + b| ≤ M + M' := fun h1 h2 => (abs_add_le _ _).trans (add_le_add h1 h2)
  exact ⟨(h.s.mono l1).add (h'.s.mono l2), (h.sy.mono l1).add (h'.sy.mono l2), (h.syy.mono l1).add (h'.syy.mono l2),
    (h.sx.mono l1).add (h'.sx.mono l2), (h.sxx.mono l1).add (h'.sxx.mono l2), (h.sxy.mono l1).add (h'.sxy.mono l2),
    (h.sk.mono l1).add (h'.sk.mono l2), fun y x => (h.dy y x).add (h'.dy y x), fun y x => (h.dyy y x).add (h'.dyy y x),
    fun y x => (h.dx y x).add (h'.dx y x), fun y x => (h.dxx y x).add (h'.dxx y x), fun y x => (h.dxy y x).add (h'.dxy y x),
    fun y x => (h.dyx y x).add (h'.dyx y x), fun y => (h.smooth y).add (h'.smooth y), fun y x => by rw [h.eq, h'.eq]; ring,
    fun y x => B (h.b y x) (h'.b y x), fun y x => B (h.bx y x) (h'.bx y x), fun y x => B (h.by' y x) (h'.by' y x), fun y x => B (h.bk y x) (h'.bk y x)⟩

theorem Wave.smul {ν c M : ℝ} {F Fy Fyy Fx Fxx Fxy k : ℝ → ℝ → ℝ} (h : Wave ν c M F Fy Fyy Fx Fxx Fxy k) (a : ℝ) :
    Wave ν c (|a| * M) (fun y x => a * F y x) (fun y x => a * Fy y x) (fun y x => a * Fyy y x)
      (fun y x => a * Fx y x) (fun y x => a * Fxx y x) (fun y x => a * Fxy y x) (fun y x => a * k y x) := by
  have B : ∀ {b : ℝ}, |b| ≤ M → |a * b| ≤ |a| * M := fun h1 => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  exact ⟨h.s.const_mul a, h.sy.const_mul a, h.syy.const_mul a, h.sx.const_mul a, h.sxx.const_mul a, h.sxy.const_mul a, h.sk.const_mul a,
    fun y x => (h.dy y x).const_mul a, fun y x => (h.dyy y x).const_mul a, fun y x => (h.dx y x).const_mul a, fun y x => (h.dxx y x).const_mul a,
    fun y x => (h.dxy y x).const_mul a, fun y x => (h.dyx y x).const_mul a, fun y => contDiff_const.mul (h.smooth y),
    fun y x => by rw [h.eq]; ring, fun y x => B (h.b y x), fun y x => B (h.bx y x), fun y x => B (h.by' y x), fun y x => B (h.bk y x)⟩

theorem Wave.congr_k {ν c M : ℝ} {F Fy Fyy Fx Fxx Fxy k k' : ℝ → ℝ → ℝ} (h : Wave ν c M F Fy Fyy Fx Fxx Fxy k) (hk : ∀ y x, k y x = k' y x) :
    Wave ν c M F Fy Fyy Fx Fxx Fxy k' := by
  have : k = k' := funext fun y => funext fun x => hk y x
  rwa [← this]

/-- `G = I h` in the coordinates `(y, x)` is a solution of the wave equation with the right side `s t (h - κ W₀ G)`. -/
def IsW (m : ℕ) (h G : ℝ × ℝ → ℝ) : Prop :=
  Measurable h ∧ Measurable G ∧ ∃ c M Fy Fyy Fx Fxx Fxy, Wave ((m : ℝ) ^ 2 - 1 / 4) c M (fun y x => G (pt y x)) Fy Fyy Fx Fxx Fxy
    (fun y x => Real.exp (-y) * (h (pt y x) - (4 * (m : ℝ) ^ 2 - 1) * (cw (pt y x) * G (pt y x))))

theorem IsW.add {m : ℕ} {h G h' G' : ℝ × ℝ → ℝ} (H : IsW m h G) (H' : IsW m h' G') : IsW m (fun p => h p + h' p) fun p => G p + G' p := by
  obtain ⟨m1, m2, c, M, _, _, _, _, _, H⟩ := H
  obtain ⟨m1', m2', c', M', _, _, _, _, _, H'⟩ := H'
  exact ⟨m1.add m1', m2.add m2', _, _, _, _, _, _, _, (H.add H').congr_k fun y x => by ring⟩

theorem IsW.smul {m : ℕ} {h G : ℝ × ℝ → ℝ} (H : IsW m h G) (a : ℝ) : IsW m (fun p => a * h p) fun p => a * G p := by
  obtain ⟨m1, m2, c, M, _, _, _, _, _, H⟩ := H
  exact ⟨m1.const_mul a, m2.const_mul a, _, _, _, _, _, _, _, (H.smul a).congr_k fun y x => by ring⟩

theorem bump_zero_right {k : ℕ} {r x : ℝ} (h : r ≤ x) : bump k r x = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (x := (k + 1) * (r - x) - 1) (by
    have : (0 : ℝ) < k + 1 := by positivity
    nlinarith), mul_zero]

theorem bump_zero_left {k : ℕ} {r x : ℝ} (h : x ≤ 0) : bump k r x = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (x := (k + 1) * x - 1) (by
    have : (0 : ℝ) < k + 1 := by positivity
    nlinarith), zero_mul]

theorem abs_bumpPrim_le (k : ℕ) (r x : ℝ) : |bumpPrim k r x| ≤ ∫ y, |bump k r y| := by
  have hi : Integrable (bump k r) := (contDiff_bump k r).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := r)) fun x hx => by
      by_contra h
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      exact hx (h.elim (fun h => bump_zero_left h.le) fun h => bump_zero_right h.le))
  rw [bumpPrim, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  exact setIntegral_le_integral hi.norm (.of_forall fun _ => norm_nonneg _)

theorem isW_bump (m k : ℕ) (r r' : ℝ) :
    IsW m (fun p => bump k r p.1 * bump k r' p.2) fun p => bumpPrim k r p.1 * bumpPrim k r' p.2 := by
  have hs : ∀ r, ContDiff ℝ ∞ fun z => bumpPrim k r (Real.exp z) := fun r => (contDiff_bumpPrim k r).comp Real.contDiff_exp
  have hd : ∀ r, deriv (fun z => bumpPrim k r (Real.exp z)) = fun z => bump k r (Real.exp z) * Real.exp z := fun r => funext fun z => by
    have h1 : HasDerivAt (bumpPrim k r) (bump k r (Real.exp z)) (Real.exp z) := by
      have := ((contDiff_bumpPrim k r).differentiable (by simp) (Real.exp z)).hasDerivAt
      rwa [deriv_bumpPrim] at this
    exact (h1.comp z (Real.hasDerivAt_exp z)).deriv
  have h0 : ∀ r, ∀ z ≤ -Real.log (k + 1), bumpPrim k r (Real.exp z) = 0 := fun r z hz => bumpPrim_zero (by
    rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < k + 1), ← Real.exp_neg]; exact Real.exp_le_exp.2 hz)
  have hb : ∀ r, ∀ z, |bump k r (Real.exp z) * Real.exp z| ≤ |r| := fun r z => by
    rcases le_total r (Real.exp z) with h | h
    · rw [bump_zero_right h, zero_mul, abs_zero]; exact abs_nonneg _
    · rw [abs_mul, abs_of_pos (Real.exp_pos z)]
      exact (mul_le_of_le_one_left (Real.exp_pos z).le (abs_bump_le _ _ _)).trans (h.trans (le_abs_self _))
  have hI : ∀ r, 0 ≤ ∫ y, |bump k r y| := fun r => integral_nonneg fun _ => abs_nonneg _
  have B1 : ∀ r z, |bumpPrim k r (Real.exp z)| ≤ (∫ y, |bump k r y|) + |r| := fun r z =>
    (abs_bumpPrim_le k r _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have B2 : ∀ r z, |deriv (fun z => bumpPrim k r (Real.exp z)) z| ≤ (∫ y, |bump k r y|) + |r| := fun r z => by
    rw [hd]; exact (hb r z).trans (le_add_of_nonneg_left (hI r))
  obtain ⟨c, M, _, _, _, _, _, H⟩ := wave_prod ((m : ℝ) ^ 2 - 1 / 4) (hs r) (hs r') (h0 r) (h0 r') (B1 r) (B2 r) (B1 r') (B2 r')
  refine ⟨((contDiff_bump k r).continuous.measurable.comp measurable_fst).mul ((contDiff_bump k r').continuous.measurable.comp measurable_snd),
    ((contDiff_bumpPrim k r).continuous.measurable.comp measurable_fst).mul ((contDiff_bumpPrim k r').continuous.measurable.comp measurable_snd),
    c, M, _, _, _, _, _, H.congr_k fun y x => ?_⟩
  have e1 := pt_mul y x
  have e2 := pt_cw y x
  rw [hd, hd]
  simp only [pt] at e1 e2 ⊢
  rw [← e1] at e2 ⊢
  linear_combination ((4 * (m : ℝ) ^ 2 - 1) * (bumpPrim k r (Real.exp (-(y + x) / 2)) * bumpPrim k r' (Real.exp ((x - y) / 2)))) * e2

theorem lintegral_slice {c : ℝ} {f : ℝ → ℝ → ℝ} (hf : Slice c f) {W : ℝ → ℝ} (hW : ∀ y, 0 < W y) (hi : Integrable fun y => W y * ∫ x, f y x * f y x) :
    ∫⁻ y, ∫⁻ x, ENNReal.ofReal (W y * f y x ^ 2) = ENNReal.ofReal (∫ y, W y * ∫ x, f y x * f y x) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => mul_nonneg (hW y).le (integral_nonneg fun x => mul_self_nonneg _))]
  refine lintegral_congr fun y => ?_
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (((hf.mul hf).integrable y).const_mul _)
    (.of_forall fun x => mul_nonneg (hW y).le (mul_self_nonneg _))]
  exact lintegral_congr fun x => by rw [sq]

/-- A function whose square is bounded by the squares of two functions with compact slices. -/
theorem lintegral_two {c : ℝ} {k F g : ℝ → ℝ → ℝ} (hk : Slice c k) (hF : Slice c F) {W : ℝ → ℝ} (hW : ∀ y, 0 < W y) (hWc : Continuous W)
    (ik : Integrable fun y => W y * ∫ x, k y x * k y x) (iF : Integrable fun y => W y * ∫ x, F y x * F y x) {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ y x, g y x ^ 2 ≤ 2 * k y x ^ 2 + b * F y x ^ 2) :
    ∫⁻ y, ∫⁻ x, ENNReal.ofReal (W y * g y x ^ 2) ≤
      ENNReal.ofReal (2 * (∫ y, W y * ∫ x, k y x * k y x) + b * ∫ y, W y * ∫ x, F y x * F y x) := by
  have p1 : 0 ≤ ∫ y, W y * ∫ x, k y x * k y x := integral_nonneg fun y => mul_nonneg (hW y).le (integral_nonneg fun x => mul_self_nonneg _)
  have p2 : 0 ≤ ∫ y, W y * ∫ x, F y x * F y x := integral_nonneg fun y => mul_nonneg (hW y).le (integral_nonneg fun x => mul_self_nonneg _)
  have m1 : Measurable (Function.uncurry fun y x => ENNReal.ofReal 2 * ENNReal.ofReal (W y * k y x ^ 2)) :=
    (((hWc.measurable.comp measurable_fst).mul (hk.cont.measurable.pow_const 2)).ennreal_ofReal).const_mul _
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hb,
    ← lintegral_slice hk hW ik, ← lintegral_slice hF hW iF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have m2 : Measurable fun y => ∫⁻ x, ENNReal.ofReal 2 * ENNReal.ofReal (W y * k y x ^ 2) := m1.lintegral_prod_right'
  rw [← lintegral_add_left m2]
  refine lintegral_mono fun y => ?_
  refine le_trans (lintegral_mono fun x => ?_) (lintegral_add_left (μ := volume) (m1.comp (measurable_prodMk_left (x := y))) _).le
  have hWy := (hW y).le
  change _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (W y * k y x ^ 2) + _
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (hg y x) hWy
  linarith

/-- The constant of the a priori estimate. -/
noncomputable def aC (m : ℕ) (γ₁ γ₂ : ℝ) : ℝ := 2 + 2 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2 * (1 / γ₁ ^ 4 + m * (4 / (1 / 2 - γ₂) ^ 2))

/-- The estimate for the smooth functions. -/
theorem IsW.estimate {m : ℕ} {h G : ℝ × ℝ → ℝ} (H : IsW m h G) {ε γ₁ γ₂ : ℝ} (hε : 0 < ε) (h1 : 0 < γ₁) (h2 : γ₁ ≤ γ₂) (h3 : γ₂ < 1 / 2) :
    ∫⁻ p in quad, ENNReal.ofReal (den (wt ε γ₁ γ₂) p * h p ^ 2) ≤ ENNReal.ofReal (aC m γ₁ γ₂) *
      ∫⁻ p in quad, ENNReal.ofReal (den (wt ε γ₁ γ₂) p * (h p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * G p)) ^ 2) := by
  obtain ⟨mh, mG, c, M, _, _, _, _, _, H⟩ := H
  obtain ⟨u, hu⟩ := exists_bound_data m
  obtain ⟨W', hW⟩ := isWeight_wt hε h1 h2
  set W : ℝ → ℝ := fun y => wt ε γ₁ γ₂ (Real.exp (-y)) with hWd
  obtain ⟨i1, i2, i3⟩ := H.apriori hu hW h3
  have md := (wt_isWt2 hε.le h1 h2 h3).meas_den
  have e : ∀ f : ℝ × ℝ → ℝ, Measurable f → ∫⁻ p in quad, ENNReal.ofReal (den (wt ε γ₁ γ₂) p * f p ^ 2) =
      ENNReal.ofReal (1 / 2) * ∫⁻ y, ∫⁻ x, ENNReal.ofReal (W y * (Real.exp (-y) * f (pt y x)) ^ 2) := fun f hf => by
    rw [lintegral_quad (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [den, pt_mul]; ring
  rw [e h mh, e (fun p => h p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * G p)) (mh.sub ((measurable_cw.mul mG).const_mul _)), ← mul_assoc, mul_comm (ENNReal.ofReal (aC m γ₁ γ₂)), mul_assoc]
  gcongr
  rw [lintegral_slice H.sk hW.pos i2]
  set ν : ℝ := (m : ℝ) ^ 2 - 1 / 4 with hν
  refine (lintegral_two H.sk H.s hW.pos hW.continuous i2 i1 (b := 2 * ν ^ 2) (by positivity) fun y x => ?_).trans ?_
  · have e2 : Real.exp (-y) * h (pt y x) = Real.exp (-y) * (h (pt y x) - (4 * (m : ℝ) ^ 2 - 1) * (cw (pt y x) * G (pt y x))) +
        ν / Real.cosh x ^ 2 * G (pt y x) := by
      have := pt_cw y x
      rw [hν]; linear_combination ((4 * (m : ℝ) ^ 2 - 1) * G (pt y x)) * this
    have e3 : (ν / Real.cosh x ^ 2 * G (pt y x)) ^ 2 ≤ ν ^ 2 * G (pt y x) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.2 (abs_pot_le ν x)) (sq_nonneg _)
    rw [e2]
    linarith [add_sq_le (a := Real.exp (-y) * (h (pt y x) - (4 * (m : ℝ) ^ 2 - 1) * (cw (pt y x) * G (pt y x)))) (b := ν / Real.cosh x ^ 2 * G (pt y x))]
  · rw [← ENNReal.ofReal_mul (by unfold aC; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left i3 (by positivity : 0 ≤ 2 * ν ^ 2)
    rw [aC, ← hν]; linarith

end HalfStrip.Corner
