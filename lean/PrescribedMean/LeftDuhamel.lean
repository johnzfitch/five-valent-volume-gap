/-
The left end, part 36: the wave equation at a corner at the critical weight. The part of a solution off the bound states is small in the weighted norm, and the
components along the bound states are estimated at every point; the bound at the critical rate grows only like the inverse of the distance `δ` to it.
-/
import HalfStrip.CornerApriori

namespace PrescribedMean.LeftDuhamel

open MeasureTheory Set Filter Topology HalfStrip.Corner

variable {m : ℕ} {u : Fin m → ℝ → ℝ} {c M : ℝ} {F Fy Fyy Fx Fxx Fxy k : ℝ → ℝ → ℝ}

/-- The estimate off the bound states. -/
theorem form_est (hu : Bound m u) (h : Wave ((m : ℝ) ^ 2 - 1 / 4) c M F Fy Fyy Fx Fxx Fxy k) {γ₁ γ₂ K : ℝ} {W W' : ℝ → ℝ}
    (hW : IsWeight γ₁ γ₂ K W W') :
    (Integrable fun y => W y * pform u (F y) (F y)) ∧ (∀ y, 0 ≤ pform u (F y) (F y)) ∧
      ∫ y, W y * pform u (F y) (F y) ≤ 1 / γ₁ ^ 4 * ∫ y, W y * ∫ x, k y x * k y x := by
  have hs := fun j => (hu.smooth j).continuous
  have hγ₁ := hW.pos₁
  have ebF := h.s.eb hγ₁ h.b
  have ebFy := h.sy.eb hγ₁ h.by'
  have ebFx := h.sx.eb hγ₁ h.bx
  have ebk := h.sk.eb hγ₁ h.bk
  have ck := (h.sk.mul h.sk).continuous_integral
  have cu : ∀ {f : ℝ → ℝ → ℝ}, Slice c f → ∀ j, Continuous fun y => ∫ x, f y x * u j x := fun hf j => (hf.fn_mul (hs j)).continuous_integral
  have cp : ∀ {f g : ℝ → ℝ → ℝ}, Slice c f → Slice c g → Continuous fun y => pform u (f y) (g y) := fun hf hg =>
    (hf.mul hg).continuous_integral.sub (continuous_finsetSum _ fun j _ => (cu hf j).mul (cu hg j))
  have pz : ∀ {f g : ℝ → ℝ → ℝ}, Slice c f → Slice c g → ∀ y, c ≤ y → pform u (f y) (g y) = 0 := fun {f g} hf hg y hy => by
    rw [pform, (hf.mul hg).integral_zero hy, Finset.sum_eq_zero fun j _ => by rw [(hf.fn_mul (hs j)).integral_zero hy, zero_mul], sub_zero]
  have ple : ∀ {f : ℝ → ℝ → ℝ}, Slice c f → ∀ y, pform u (f y) (f y) ≤ ∫ x, f y x * f y x := fun hf y =>
    sub_le_self _ (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  have p0 : ∀ {f : ℝ → ℝ → ℝ}, Slice c f → ∀ y, 0 ≤ pform u (f y) (f y) := fun hf y => pform_nonneg hs hu.orth (hf.cont_right y) (hf.compact y)
  have E0 : ∀ y, 0 ≤ energy m u F Fy Fx y := fun y => (p0 h.sy y).trans (h.form_le_energy hu y)
  have cE : Continuous (energy m u F Fy Fx) := continuous_iff_continuousAt.2 fun y => (h.deriv_energy hu y).continuousAt
  have zE : ∀ y, c ≤ y → energy m u F Fy Fx y = 0 := fun y hy => by
    rw [energy, pz h.sy h.sy y hy, (h.sx.mul h.sx).integral_zero hy, ((h.s.mul h.s).fn_mul (continuous_pot _)).integral_zero hy,
      Finset.sum_eq_zero fun j _ => by rw [(h.s.fn_mul (hs j)).integral_zero hy]; ring]
    ring
  have ebE : EB γ₁ (energy m u F Fy Fx) := by
    have h0 : 0 ≤ ∑ j : Fin m, ((j : ℝ) + 1 / 2) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    refine (ebFy.add (ebFx.add ((ebF.const_mul (abs_nonneg ((m : ℝ) ^ 2 - 1 / 4))).add (ebF.const_mul h0)))).mono fun y => ?_
    have e1 := ple h.sy y
    have e2 : -(∫ x, F y x * F y x * (((m : ℝ) ^ 2 - 1 / 4) / Real.cosh x ^ 2)) ≤ |(m : ℝ) ^ 2 - 1 / 4| * ∫ x, F y x * F y x := by
      rw [← integral_neg, ← integral_const_mul]
      refine integral_mono (((h.s.mul h.s).fn_mul (continuous_pot _)).integrable y).neg (((h.s.mul h.s).integrable y).const_mul _) fun x => ?_
      have := neg_le_of_abs_le (abs_pot_le ((m : ℝ) ^ 2 - 1 / 4) x)
      have := mul_self_nonneg (F y x)
      simp only; nlinarith
    have e3 : ∑ j : Fin m, ((j : ℝ) + 1 / 2) ^ 2 * ((∫ x, F y x * u j x) * ∫ x, F y x * u j x) ≤
        (∑ j : Fin m, ((j : ℝ) + 1 / 2) ^ 2) * ∫ x, F y x * F y x := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq]; exact comp_sq_le hu (h.s.cont_right y) (h.s.compact y) j
    rw [energy]; linarith
  have cs : ∀ {f g : ℝ → ℝ → ℝ}, Slice c f → Slice c g → ∀ y, pform u (f y) (g y) ^ 2 ≤ pform u (f y) (f y) * pform u (g y) (g y) :=
    fun hf hg y => pform_sq_le hs hu.orth (hf.cont_right y) (hf.compact y) (hg.cont_right y) (hg.compact y)
  have key1 : ∫ y, W y * energy m u F Fy Fx y ≤ (∫ y, W y * ∫ x, k y x * k y x) / γ₁ ^ 2 := by
    refine hW.estimate' (R := fun y => 2 * pform u (Fy y) (k y)) (c := c) (σ := 0) (fun y => (h.deriv_energy hu y).congr_deriv (by ring))
      (continuous_const.mul (cp h.sy h.sk)) ck E0 (fun y => integral_nonneg fun x => mul_self_nonneg _) zE
      (fun y hy => (h.sk.mul h.sk).integral_zero hy) ebE ebk (fun y => ?_) hγ₁ (.inl fun y => by linarith [hW.lower y])
    have := mul_le_mul (h.form_le_energy hu y) (ple h.sk y) (p0 h.sk y) (E0 y)
    calc (2 * pform u (Fy y) (k y)) ^ 2 = 4 * pform u (Fy y) (k y) ^ 2 := by ring
      _ ≤ _ := by linarith [cs h.sy h.sk y]
  have key2 : ∫ y, W y * pform u (F y) (F y) ≤ (∫ y, W y * energy m u F Fy Fx y) / γ₁ ^ 2 := by
    refine hW.estimate' (R := fun y => 2 * pform u (F y) (Fy y)) (c := c) (σ := 0) (fun y => (h.deriv_form hu y).congr_deriv (by ring))
      (continuous_const.mul (cp h.s h.sy)) cE (p0 h.s) E0 (pz h.s h.s) zE (ebF.mono (ple h.s)) ebE (fun y => ?_) hγ₁
      (.inl fun y => by linarith [hW.lower y])
    have := mul_le_mul_of_nonneg_left (h.form_le_energy hu y) (p0 h.s y)
    calc (2 * pform u (F y) (Fy y)) ^ 2 = 4 * pform u (F y) (Fy y) ^ 2 := by ring
      _ ≤ _ := by linarith [cs h.s h.sy y]
  refine ⟨hW.integrable' (cp h.s h.s) (p0 h.s) (pz h.s h.s) (ebF.mono (ple h.s)), p0 h.s, ?_⟩
  refine (key2.trans (div_le_div_of_nonneg_right key1 (by positivity))).trans (le_of_eq ?_)
  field_simp

/-- **Duhamel's formula at the critical rate.** -/
theorem comp_ptw (hu : Bound m u) (h : Wave ((m : ℝ) ^ 2 - 1 / 4) c M F Fy Fyy Fx Fxx Fxy k) {γ₁ γ₂ K : ℝ} {W W' : ℝ → ℝ}
    (hW : IsWeight γ₁ γ₂ K W W') (hγ : γ₁ < 1) {P : ℝ → ℝ} (hP0 : ∀ y, 0 ≤ P y) (hP : ∀ y, HasDerivAt P (Real.exp y / W y) y) (j : Fin m) (y : ℝ) :
    Real.exp y * (∫ x, F y x * u j x) ^ 2 ≤ P y * (4 * ∫ y, W y * ∫ x, k y x * k y x) := by
  have hs := (hu.smooth j).continuous
  set μ : ℝ := (j : ℝ) + 1 / 2 with hμ
  have hμ0 : 1 / 2 ≤ μ := by rw [hμ]; linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))]
  have s0 := h.s.fn_mul hs
  have s1 := h.sy.fn_mul hs
  have s2 := h.syy.fn_mul hs
  have s3 := h.sk.fn_mul hs
  set a : ℝ → ℝ := fun y => ∫ x, F y x * u j x with ha
  set a1 : ℝ → ℝ := fun y => ∫ x, Fy y x * u j x with ha1
  set kj : ℝ → ℝ := fun y => ∫ x, k y x * u j x with hkj
  have da : ∀ y, HasDerivAt a (a1 y) y := s0.hasDerivAt s1 fun y x => (h.dy y x).mul_const _
  have da1 : ∀ y, HasDerivAt a1 (μ ^ 2 * a y + kj y) y := fun y => by
    rw [← h.comp_eq hu j y]; exact s1.hasDerivAt s2 (fun y x => (h.dyy y x).mul_const _) y
  have ca := s0.continuous_integral
  have ca1 := s1.continuous_integral
  have ckj := s3.continuous_integral
  have hγ₁ := hW.pos₁
  have ebF := h.s.eb hγ₁ h.b
  have ebFy := h.sy.eb hγ₁ h.by'
  have ebk := h.sk.eb hγ₁ h.bk
  set b : ℝ → ℝ := fun y => a1 y + μ * a y with hb
  have db : ∀ y, HasDerivAt b (μ * b y + kj y) y := fun y =>
    ((da1 y).add ((da y).const_mul μ)).congr_deriv (by simp only [hb]; ring)
  have cb : Continuous b := ca1.add (continuous_const.mul ca)
  have zb : ∀ y, c ≤ y → b y = 0 := fun y hy => by
    simp only [hb, ha, ha1]; rw [s0.integral_zero hy, s1.integral_zero hy]; ring
  have ebb : EB γ₁ fun y => b y ^ 2 := ((ebFy.const_mul (a := 2) (by norm_num)).add (ebF.const_mul (a := 2 * μ ^ 2) (by positivity))).mono fun y => by
    have e1 := comp_sq_le hu (h.sy.cont_right y) (h.sy.compact y) j
    have e2 := comp_sq_le hu (h.s.cont_right y) (h.s.compact y) j
    have e3 : b y ^ 2 ≤ 2 * a1 y ^ 2 + 2 * μ ^ 2 * a y ^ 2 := by simp only [hb]; nlinarith [sq_nonneg (a1 y - μ * a y)]
    refine e3.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left e1 (by norm_num)
    · exact mul_le_mul_of_nonneg_left e2 (by positivity)
  have ckk := (h.sk.mul h.sk).continuous_integral
  set B := ∫ y, W y * ∫ x, k y x * k y x with hB
  have hB0 : 0 ≤ B := integral_nonneg fun y => mul_nonneg (hW.pos y).le (integral_nonneg fun x => mul_self_nonneg _)
  have key1 : ∫ y, W y * b y ^ 2 ≤ 4 * B := by
    refine (hW.estimate' (D := fun y => b y ^ 2) (R := fun y => 2 * (b y * kj y)) (c := c) (σ := 2 * μ) (l := 1 / 2)
      (fun y => ((db y).pow 2).congr_deriv (by push_cast; ring)) (by fun_prop) ckk (fun y => sq_nonneg _)
      (fun y => integral_nonneg fun x => mul_self_nonneg _) (fun y hy => by simp only [zb y hy]; norm_num)
      (fun y hy => (h.sk.mul h.sk).integral_zero hy) ebb ebk (fun y => ?_) (by norm_num) (.inl fun y => ?_)).trans (le_of_eq (by rw [hB]; ring))
    · have := mul_le_mul_of_nonneg_left (comp_sq_le hu (h.sk.cont_right y) (h.sk.compact y) j) (sq_nonneg (b y))
      calc (2 * (b y * kj y)) ^ 2 = 4 * (b y ^ 2 * kj y ^ 2) := by ring
        _ ≤ _ := by linarith
    · have := hW.lower y; have := hW.pos y; have : 0 ≤ 2 * γ₁ * W y := by positivity
      nlinarith
  have iWb : Integrable fun y => W y * b y ^ 2 := hW.integrable' (c := c) (cb.pow 2) (fun y => sq_nonneg _) (fun y hy => by simp only [zb y hy]; norm_num) ebb
  -- the function `e^{μ y} a`
  have hWc := hW.continuous
  have step : ∀ l > 0, |Real.exp (y / 2) * a y| ≤ (l * P y + 4 * B / l) / 2 := fun l hl => by
    have hd : ∀ τ, HasDerivAt (fun τ => Real.exp (μ * τ) * a τ) (Real.exp (μ * τ) * b τ) τ := fun τ => by
      have h1 : HasDerivAt (fun τ => Real.exp (μ * τ)) (Real.exp (μ * τ) * μ) τ := by simpa using ((hasDerivAt_id τ).const_mul μ).exp
      exact (h1.mul (da τ)).congr_deriv (by simp only [hb]; ring)
    have hbd : ∀ y₀ ≤ y, |Real.exp (μ * y) * a y| ≤ |Real.exp (μ * y₀) * a y₀| + Real.exp ((μ - 1 / 2) * y) * ((l * P y + 4 * B / l) / 2) := fun y₀ hy₀ => by
      have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y₀) (b := y) (fun τ _ => hd τ)
        ((by fun_prop : Continuous fun τ => Real.exp (μ * τ) * b τ).intervalIntegrable _ _)
      have cP : Continuous fun τ => Real.exp τ / W τ := Real.continuous_exp.div hWc fun τ => (hW.pos τ).ne'
      have e2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y₀) (b := y) (fun τ _ => hP τ) (cP.intervalIntegrable _ _)
      have e3 : ∫ τ in y₀..y, W τ * b τ ^ 2 ≤ 4 * B := by
        rw [intervalIntegral.integral_of_le hy₀]
        exact (setIntegral_le_integral iWb (.of_forall fun τ => mul_nonneg (hW.pos τ).le (sq_nonneg _))).trans key1
      have cc : Continuous fun τ => W τ * b τ ^ 2 := hWc.mul (cb.pow 2)
      have e4 : |∫ τ in y₀..y, Real.exp (μ * τ) * b τ| ≤ ∫ τ in y₀..y, Real.exp ((μ - 1 / 2) * y) * ((l * (Real.exp τ / W τ) + W τ * b τ ^ 2 / l) / 2) := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hy₀ (.of_forall fun τ hτ => ?_)
          ((continuous_const.mul (((continuous_const.mul cP).add (cc.div_const _)).div_const _)).intervalIntegrable _ _)
        have hw := hW.pos τ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show μ * τ = (μ - 1 / 2) * τ + τ / 2 by ring, Real.exp_add, mul_assoc]
        refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτ.2 (by linarith))) ?_ (by positivity) (Real.exp_pos _).le
        have e5 : Real.exp τ = Real.exp (τ / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have e6 : (l * (Real.exp τ / W τ) + W τ * b τ ^ 2 / l) / 2 - Real.exp (τ / 2) * |b τ| = (l * Real.exp (τ / 2) - W τ * |b τ|) ^ 2 / (2 * l * W τ) := by
          rw [e5, ← sq_abs (b τ)]; field_simp; ring
        have : 0 ≤ (l * Real.exp (τ / 2) - W τ * |b τ|) ^ 2 / (2 * l * W τ) := by positivity
        linarith
      have i1 : IntervalIntegrable (fun τ => l * (Real.exp τ / W τ)) volume y₀ y := (continuous_const.mul cP).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun τ => W τ * b τ ^ 2 / l) volume y₀ y := (cc.div_const _).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_div, e2] at e4
      have e7 : (l * (P y - P y₀) + (∫ τ in y₀..y, W τ * b τ ^ 2) / l) / 2 ≤ (l * P y + 4 * B / l) / 2 := by
        have := mul_nonneg hl.le (hP0 y₀)
        have := div_le_div_of_nonneg_right e3 hl.le
        linarith
      have e8 : Real.exp (μ * y) * a y = Real.exp (μ * y₀) * a y₀ + ∫ τ in y₀..y, Real.exp (μ * τ) * b τ := by rw [e1]; ring
      rw [e8]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (e4.trans (mul_le_mul_of_nonneg_left e7 (Real.exp_pos _).le)))
    have hlim : Tendsto (fun y₀ => |Real.exp (μ * y₀) * a y₀|) atBot (𝓝 0) := by
      obtain ⟨A, hA⟩ := ebF
      have hA0 : 0 ≤ A := by
        have := (integral_nonneg fun x => mul_self_nonneg (F 0 x)).trans (hA 0)
        simpa using this
      have hle : ∀ y₀ ≤ 0, |Real.exp (μ * y₀) * a y₀| ≤ √A * Real.exp ((1 - γ₁) / 2 * y₀) := fun y₀ hy₀ => by
        have h1 : |a y₀| ≤ √(A * Real.exp (-γ₁ * y₀)) := Real.abs_le_sqrt ((comp_sq_le hu (h.s.cont_right y₀) (h.s.compact y₀) j).trans (hA y₀))
        rw [Real.sqrt_mul hA0, ← Real.exp_half] at h1
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc _ ≤ Real.exp (1 / 2 * y₀) * (√A * Real.exp (-γ₁ * y₀ / 2)) :=
              mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) h1 (abs_nonneg _) (Real.exp_pos _).le
          _ = √A * (Real.exp (1 / 2 * y₀) * Real.exp (-γ₁ * y₀ / 2)) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
      refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ((eventually_le_atBot 0).mono hle) ?_
      have : Tendsto (fun y₀ : ℝ => (1 - γ₁) / 2 * y₀) atBot atBot := tendsto_id.const_mul_atBot (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul √A
    have h2 := ge_of_tendsto (hlim.add_const (Real.exp ((μ - 1 / 2) * y) * ((l * P y + 4 * B / l) / 2))) ((eventually_le_atBot y).mono hbd)
    rw [zero_add, show μ * y = (μ - 1 / 2) * y + y / 2 by ring, Real.exp_add, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)] at h2
    exact le_of_mul_le_mul_left h2 (Real.exp_pos _)
  -- the best factor
  have e9 : Real.exp y * a y ^ 2 = |Real.exp (y / 2) * a y| ^ 2 := by
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [e9]
  have hq : ∀ (X p q : ℝ), 0 ≤ X → 0 ≤ p → 0 ≤ q → (∀ l > 0, X ≤ (l * p + q / l) / 2) → X ^ 2 ≤ p * q := fun X p q hX hp hq h => by
    rcases hX.eq_or_lt with h0 | hX0
    · rw [← h0]; simpa using mul_nonneg hp hq
    rcases hp.eq_or_lt with h0 | hp0
    · have := h (q / X + 1) (by positivity)
      rw [← h0, mul_zero, zero_add] at this
      have h3 : q / (q / X + 1) ≤ X := by rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith
      linarith
    · have := h (X / p) (by positivity)
      have e : (X / p * p + q / (X / p)) / 2 = (X + p * q / X) / 2 := by field_simp
      rw [e] at this
      have h3 : X ≤ p * q / X := by linarith
      rw [le_div_iff₀ hX0] at h3; linarith
  exact hq _ _ _ (abs_nonneg _) (hP0 y) (by positivity) step

end PrescribedMean.LeftDuhamel
