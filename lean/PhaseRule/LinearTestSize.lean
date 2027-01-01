/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: the size of the solutions at the corner `w = 0`.
The regular solution is comparable to `|w|^(1/2+m)`, every solution is `O(|w|^(-m))`, and a solution without a singular part is a multiple of the
regular one.
-/
import PhaseRule.LinearTestCorner

namespace PhaseRule.LinearTest

open Complex Filter Topology Set Metric HalfStrip MeasureTheory

/-- The regular solution `Y = w^(1/2+m) h(w)` near the corner, extended by zero. -/
structure IsReg (m : ℝ) (q Y h : ℂ → ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  sol : Sol Om q Y
  eq : ∀ w ∈ Om, ‖w‖ < δ → Y w = w ^ (1 / 2 + m : ℂ) * h w
  near : ∀ w : ℂ, ‖w‖ < δ → ‖h w - 1‖ ≤ 1 / 2
  turn : ∀ w ∈ Lo, Y (-w) = exp (Real.pi * I * (1 / 2 + m)) * Y w

theorem exists_reg {m : ℝ} (hm : 0 ≤ m) (n lam ρ : ℝ) (E : ℂ) : ∃ Y h δ, IsReg m (fun w => coeff m n lam ρ w + E) Y h δ := by
  obtain ⟨Y, h, δ, a1, a2, a3, _, a5, a6, a7⟩ := exists_corner hm n lam ρ E
  exact ⟨Y, h, δ, a1, a2, a3, a5, a6, a7⟩

variable {m δ : ℝ} {q Y h f y : ℂ → ℂ}

theorem half_mem {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w ≠ 0) (h2 : ‖w‖ < 1) : w ∈ Om := by
  refine Om_of_slit ?_ h2
  rcases h0.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr fun h3 => h1 (Complex.ext h.symm h3)

theorem norm_pow_half (m : ℝ) (w : ℂ) : ‖w ^ (1 / 2 + m : ℂ)‖ = ‖w‖ ^ (1 / 2 + m) := by
  rw [show (1 / 2 + m : ℂ) = ((1 / 2 + m : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]

theorem IsReg.upper (hY : IsReg m q Y h δ) {w : ℂ} (hw : w ∈ Om) (h1 : ‖w‖ < δ) : ‖Y w‖ ≤ 3 / 2 * ‖w‖ ^ (1 / 2 + m) := by
  have h2 := norm_add_le (h w - 1) 1
  have h3 := hY.near w h1
  rw [sub_add_cancel, norm_one] at h2
  rw [hY.eq w hw h1, norm_mul, norm_pow_half, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem IsReg.lower (hY : IsReg m q Y h δ) {w : ℂ} (hw : w ∈ Om) (h1 : ‖w‖ < δ) : 1 / 2 * ‖w‖ ^ (1 / 2 + m) ≤ ‖Y w‖ := by
  have h2 := norm_sub_norm_le (1 : ℂ) (1 - h w)
  have h3 := hY.near w h1
  rw [sub_sub_cancel, norm_one, norm_sub_rev] at h2
  rw [hY.eq w hw h1, norm_mul, norm_pow_half, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem IsReg.ne (hY : IsReg m q Y h δ) {w : ℂ} (hw : w ∈ Om) (h1 : ‖w‖ < δ) : Y w ≠ 0 := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 (slitPlane_ne_zero (slit_of_Om hw))
  exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hY.lower hw h1))

/-- The quotient by the regular solution. -/
theorem hasDerivAt_quot (hf : Sol Om q f) (hY : Sol Om q Y) {w : ℂ} (hw : w ∈ Om) (h0 : Y w ≠ 0) :
    HasDerivAt (fun w => f w / Y w) (wr Y f w / Y w ^ 2) w := by
  refine ((hf.hasDerivAt isOpen_Om hw).div (hY.hasDerivAt isOpen_Om hw) h0).congr_deriv ?_
  unfold wr; ring

/-- Every solution is `O(|w|^(-m))` in the closed half-disc. -/
theorem IsReg.size (hY : IsReg m q Y h δ) (hm : 0 ≤ m) (hf : Sol Om q f) :
    ∃ C, 0 ≤ C ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ / 2 → ‖f w‖ ≤ C * ‖w‖ ^ (-m) := by
  have hδ := hY.pos
  have hδ1 := hY.le
  set r := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hmem : ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ r → w ∈ Om := fun w h0 h1 h2 => half_mem h0 h1 (by linarith)
  have hK : IsCompact (sphere (0 : ℂ) r ∩ {w | 0 ≤ w.re}) := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const continuous_re)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun w => f w / Y w) fun w hw => by
    have h1 : ‖w‖ = r := by simpa using hw.1
    have h2 : w ∈ Om := hmem w hw.2 (fun h => by rw [h, norm_zero] at h1; linarith) h1.le
    exact (hasDerivAt_quot hf hY.sol h2 (hY.ne h2 (by linarith))).continuousAt.continuousWithinAt
  set W := wr Y f 1 with hW
  have h1Om : (1 : ℂ) ∈ Om := Or.inl (by simp [Rp])
  have hB0 : 0 ≤ |B| := abs_nonneg B
  refine ⟨3 / 2 * (|B| + 8 * ‖W‖), by positivity, fun w hw0 hw1 hw2 => ?_⟩
  set x := ‖w‖ with hx
  have hx0 : 0 < x := norm_pos_iff.2 hw1
  have hx1 : x ≤ 1 := by linarith
  set e : ℂ := w / x with he
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hen : ‖e‖ = 1 := by rw [he, norm_div, norm_real, Real.norm_of_nonneg hx0.le, div_self hx0.ne']
  have her : 0 ≤ e.re := by rw [he, div_ofReal_re]; positivity
  have hrow : ∀ t : ℝ, 0 < t → t ≤ r → (t * e : ℂ) ∈ Om ∧ ‖(t * e : ℂ)‖ = t := fun t h1 h2 => by
    have h3 : ‖(t * e : ℂ)‖ = t := by rw [norm_mul, hen, mul_one, norm_real, Real.norm_of_nonneg h1.le]
    refine ⟨hmem _ (by rw [re_ofReal_mul]; positivity) (norm_pos_iff.1 (by rw [h3]; exact h1)) (h3.le.trans h2), h3⟩
  have hwe : (x * e : ℂ) = w := by rw [he]; field_simp
  -- the derivative of the quotient along the ray
  have hd : ∀ t ∈ uIcc x r, HasDerivAt (fun t : ℝ => f (t * e) / Y (t * e)) (W / Y (t * e) ^ 2 * e) t := fun t ht => by
    rw [uIcc_of_le hw2] at ht
    obtain ⟨h1, h2⟩ := hrow t (hx0.trans_le ht.1) ht.2
    have h3 := hasDerivAt_quot hf hY.sol h1 (hY.ne h1 (by linarith [ht.2]))
    rw [hY.sol.wr_const hf isOpen_Om preconnected_Om h1 h1Om] at h3
    have h4 : HasDerivAt (fun t : ℝ => (t * e : ℂ)) e t := by simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const e
    exact h3.comp t h4
  have hc : ContinuousOn (fun t : ℝ => W / Y (t * e) ^ 2 * e) (uIcc x r) := fun t ht => by
    rw [uIcc_of_le hw2] at ht
    obtain ⟨h1, h2⟩ := hrow t (hx0.trans_le ht.1) ht.2
    have h3 : ContinuousAt (fun t : ℝ => Y (t * e)) t :=
      ContinuousAt.comp (f := fun t : ℝ => (t * e : ℂ)) (hY.sol.hasDerivAt isOpen_Om h1).continuousAt (by fun_prop)
    exact ((continuousAt_const.div (h3.pow 2) (pow_ne_zero 2 (hY.ne h1 (by linarith [ht.2])))).mul continuousAt_const).continuousWithinAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hbd : ‖∫ t in x..r, W / Y (t * e) ^ 2 * e‖ ≤ ∫ t in x..r, 4 * ‖W‖ * x ^ (-(1 / 2) - 2 * m) * t ^ (-(1 / 2) : ℝ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hw2 (Eventually.of_forall fun t ht => ?_)
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
    have ht0 : 0 < t := hx0.trans ht.1
    obtain ⟨h1, h2⟩ := hrow t ht0 ht.2
    have h3 := hY.lower h1 (by linarith [ht.2])
    rw [h2] at h3
    have h5 : 0 < t ^ (1 / 2 + m) := by positivity
    have h4 : t ^ (1 + 2 * m) / 4 ≤ ‖Y (t * e)‖ ^ 2 := by
      calc t ^ (1 + 2 * m) / 4 = (1 / 2 * t ^ (1 / 2 + m)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_mul_natCast ht0.le]; norm_num; ring_nf
        _ ≤ _ := by gcongr
    rw [norm_mul, hen, mul_one, norm_div, norm_pow]
    calc ‖W‖ / ‖Y (t * e)‖ ^ 2 ≤ ‖W‖ / (t ^ (1 + 2 * m) / 4) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h4
      _ = 4 * ‖W‖ * (t ^ (-(1 / 2) - 2 * m) * t ^ (-(1 / 2) : ℝ)) := by
          rw [← Real.rpow_add ht0, show -(1 / 2) - 2 * m + -(1 / 2) = -(1 + 2 * m) by ring, Real.rpow_neg ht0.le]; field_simp
      _ ≤ 4 * ‖W‖ * (x ^ (-(1 / 2) - 2 * m) * t ^ (-(1 / 2) : ℝ)) := by
          have := Real.rpow_le_rpow_of_nonpos hx0 ht.1.le (by linarith : -(1 / 2) - 2 * m ≤ 0)
          gcongr
      _ = _ := by ring
  have hint : (∫ t in x..r, 4 * ‖W‖ * x ^ (-(1 / 2) - 2 * m) * t ^ (-(1 / 2) : ℝ)) ≤ 8 * ‖W‖ * x ^ (-(1 / 2) - 2 * m) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have h1 : r ^ (-(1 / 2) + 1 : ℝ) ≤ 1 := Real.rpow_le_one hr0.le (by linarith) (by norm_num)
    have h2 : 0 ≤ x ^ (-(1 / 2) + 1 : ℝ) := by positivity
    have h3 : (r ^ (-(1 / 2) + 1 : ℝ) - x ^ (-(1 / 2) + 1 : ℝ)) / (-(1 / 2) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    calc _ ≤ 4 * ‖W‖ * x ^ (-(1 / 2) - 2 * m) * 2 := by gcongr
      _ = _ := by ring
  have hend : ‖f (r * e) / Y (r * e)‖ ≤ |B| :=
    (hB _ ⟨by rw [mem_sphere_zero_iff_norm]; exact (hrow r hr0 le_rfl).2, by simp only [mem_ofPred_eq, re_ofReal_mul]; positivity⟩).trans
      (le_abs_self B)
  have hquot : ‖f w / Y w‖ ≤ |B| + 8 * ‖W‖ * x ^ (-(1 / 2) - 2 * m) := by
    rw [hwe] at hI
    have : f w / Y w = f (r * e) / Y (r * e) - ∫ t in x..r, W / Y (t * e) ^ 2 * e := by rw [hI]; ring
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add hend (hbd.trans hint))
  have hwO := hmem w hw0 hw1 hw2
  have hYw := hY.ne hwO (by linarith : ‖w‖ < δ)
  have hup := hY.upper hwO (by linarith : ‖w‖ < δ)
  rw [← hx] at hup
  have p1 : x ^ (1 / 2 + m) ≤ x ^ (-m) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
  have p2 : x ^ (-(1 / 2) - 2 * m) * x ^ (1 / 2 + m) = x ^ (-m) := by rw [← Real.rpow_add hx0]; ring_nf
  calc ‖f w‖ = ‖f w / Y w‖ * ‖Y w‖ := by rw [← norm_mul, div_mul_cancel₀ _ hYw]
    _ ≤ (|B| + 8 * ‖W‖ * x ^ (-(1 / 2) - 2 * m)) * (3 / 2 * x ^ (1 / 2 + m)) := by gcongr
    _ = 3 / 2 * (|B| * x ^ (1 / 2 + m) + 8 * ‖W‖ * (x ^ (-(1 / 2) - 2 * m) * x ^ (1 / 2 + m))) := by ring
    _ ≤ 3 / 2 * (|B| * x ^ (-m) + 8 * ‖W‖ * x ^ (-m)) := by rw [p2]; gcongr
    _ = _ := by ring

/-- The product of the regular solution with any other solution is `O(|w|^(1/2))`. -/
theorem IsReg.cross (hY : IsReg m q Y h δ) (hm : 0 ≤ m) (hf : Sol Om q f) :
    ∃ C, 0 ≤ C ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ / 2 → ‖Y w‖ * ‖f w‖ ≤ C * ‖w‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h1⟩ := hY.size hm hf
  refine ⟨3 / 2 * C, by positivity, fun w a1 a2 a3 => ?_⟩
  have hx : 0 < ‖w‖ := norm_pos_iff.2 a2
  have h2 : ‖w‖ < δ := by linarith [hY.pos]
  calc ‖Y w‖ * ‖f w‖ ≤ (3 / 2 * ‖w‖ ^ (1 / 2 + m)) * (C * ‖w‖ ^ (-m)) :=
        mul_le_mul (hY.upper (half_mem a1 a2 (h2.trans_le hY.le)) h2) (h1 w a1 a2 a3) (norm_nonneg _) (by positivity)
    _ = 3 / 2 * C * (‖w‖ ^ (1 / 2 + m) * ‖w‖ ^ (-m)) := by ring
    _ = _ := by rw [← Real.rpow_add hx]; ring_nf

end PhaseRule.LinearTest
