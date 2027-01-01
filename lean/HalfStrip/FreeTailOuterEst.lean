/-
The outer part of a tail, 14: the estimates at fixed `v₀` for the symbols `μ χ_n x^{-j}`, `j = 0, 1, 2`, uniform in `n`.
-/
import HalfStrip.FreeTailOuterCut

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ} {f k : ℝ × ℝ → ℝ}

/-- The symbol `μ χ_n x^{-j}` in the variable `z = x² - b`. -/
noncomputable def alp (δ n b : ℝ) (j : ℕ) (z : ℝ) : ℂ := muc δ n z / ((√(z + b) : ℝ) : ℂ) ^ j

theorem alp_zero {n b : ℝ} (hn : 0 < n) (j : ℕ) : ∀ z, z ∉ Icc (1 / n) (2 * n) → alp δ n b j z = 0 := fun z hz => by rw [alp, muc_zero hn z hz, zero_div]

theorem alp_contDiff {n b : ℝ} (hδ : 0 < δ) (hn : 0 < n) (hb : 0 ≤ b) (j : ℕ) : ContDiff ℝ ∞ (alp δ n b j) :=
  contDiff_of_pos (η := 1 / n) (N := 2 * n) (by positivity) (alp_zero hn j) fun z hz => by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℝ => ((√(z + b) : ℝ) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_id.add contDiffAt_const).sqrt (by simp only [id]; positivity))
    have h2 : ((√(z + b) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    unfold alp; simp only [div_eq_mul_inv]
    exact (contDiff_muc hδ hn).contDiffAt.mul ((h1.pow j).inv (pow_ne_zero _ h2))

theorem alp_norm {n b z : ℝ} (j : ℕ) : ‖alp δ n b j z‖ = ‖muc δ n z‖ / √(z + b) ^ j := by
  rw [alp, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The bounds of `Amp` for `j = 0, 1`. -/
theorem alp_amp {A n b : ℝ} (hδ : 0 < δ) (hn : 0 < n) (hb : 0 ≤ b) (hbc : b ≤ c ^ 2) (hA : 0 ≤ A)
    (h : ∀ z, 0 < z → ‖muc δ n z‖ ≤ A ∧ ‖muc δ n z‖ * (1 + √(z + c ^ 2)) ≤ A * √z ^ 3 ∧ ‖muc' δ n z‖ * (1 + √(z + c ^ 2)) ≤ A * √z) {j : ℕ} (hj : j ≤ 1) :
    Amp b (2 * A) (alp δ n b j) (deriv (alp δ n b j)) := by
  have hs := alp_contDiff hδ hn hb j
  have base : ∀ z, 0 < z → 0 < √z ∧ √z ≤ √(z + b) ∧ √(z + b) ≤ √(z + c ^ 2) := fun z hz =>
    ⟨Real.sqrt_pos.mpr hz, Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith)⟩
  have m3 : ∀ z, 0 < z → ‖muc δ n z‖ ≤ A * √z ^ 3 ∧ ‖muc δ n z‖ * √(z + b) ≤ A * √z ^ 3 ∧ ‖muc' δ n z‖ ≤ A * √z ∧ ‖muc' δ n z‖ * √(z + b) ≤ A * √z := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := h z hz
    obtain ⟨t0, t1, t2⟩ := base z hz
    have := norm_nonneg (muc δ n z)
    have := norm_nonneg (muc' δ n z)
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  refine ⟨by positivity, fun z _ => (hs.differentiable (by simp) z).hasDerivAt, (hs.continuous_deriv (by simp)).continuousOn, ⟨1 / n, 2 * n, by positivity, alp_zero hn j⟩, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨h1, -, -⟩ := h z hz
    obtain ⟨t0, t1, t2⟩ := base z hz
    obtain ⟨k1, k2, k3, k4⟩ := m3 z hz
    have n0 := norm_nonneg (muc δ n z)
    have hy := t0.trans_le t1
    rw [alp_norm]
    interval_cases j
    · rw [pow_zero, div_one, sq, mul_assoc]
      calc _ ≤ A * (A * √z ^ 3) := mul_le_mul h1 k2 (by positivity) hA
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hA hA) (pow_nonneg t0.le 3)]
    · have e : (‖muc δ n z‖ / √(z + b) ^ 1) ^ 2 * √(z + b) = ‖muc δ n z‖ ^ 2 / √(z + b) := by field_simp
      rw [e, div_le_iff₀ hy]
      have g : ‖muc δ n z‖ ^ 2 ≤ A ^ 2 * √z ^ 4 := by
        rcases le_total (√z) 1 with ht | ht
        · calc _ ≤ (A * √z ^ 3) ^ 2 := pow_le_pow_left₀ n0 k1 2
            _ = A ^ 2 * √z ^ 4 * √z ^ 2 := by ring
            _ ≤ A ^ 2 * √z ^ 4 * 1 := by gcongr; exact pow_le_one₀ t0.le ht
            _ = _ := mul_one _
        · calc _ ≤ A ^ 2 := pow_le_pow_left₀ n0 h1 2
            _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)
      calc _ ≤ A ^ 2 * √z ^ 4 := g
        _ = A ^ 2 * √z ^ 3 * √z := by ring
        _ ≤ A ^ 2 * √z ^ 3 * √(z + b) := by gcongr
        _ ≤ _ := by nlinarith [show 0 ≤ A ^ 2 * √z ^ 3 * √(z + b) by positivity]
  · intro z hz
    obtain ⟨t0, t1, t2⟩ := base z hz
    obtain ⟨k1, k2, k3, k4⟩ := m3 z hz
    have hy := t0.trans_le t1
    have hp : 0 ≤ A * √z ^ 3 := by positivity
    rw [alp_norm]
    interval_cases j
    · rw [pow_zero, div_one]; linarith
    · rw [pow_one, div_mul_cancel₀ _ hy.ne']; linarith
  · intro z hz
    obtain ⟨t0, t1, t2⟩ := base z hz
    obtain ⟨k1, k2, k3, k4⟩ := m3 z hz
    have hy := t0.trans_le t1
    have hp : 0 ≤ A * √z := by positivity
    have hyc : ((√(z + b) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    interval_cases j
    · have : alp δ n b 0 = muc δ n := by ext z; simp [alp]
      rw [this, (hasDerivAt_muc hδ n hz).deriv]; linarith
    · have d1 : HasDerivAt (fun z : ℝ => ((√(z + b) : ℝ) : ℂ)) ((1 / (2 * √(z + b)) : ℝ) : ℂ) z :=
        (((hasDerivAt_id z).add_const b).sqrt (by simp only [id]; positivity)).ofReal_comp
      have d2 : HasDerivAt (alp δ n b 1) (muc' δ n z / ((√(z + b) : ℝ) : ℂ) - muc δ n z / (2 * ((√(z + b) : ℝ) : ℂ) ^ 3)) z := by
        have : alp δ n b 1 = fun z => muc δ n z / ((√(z + b) : ℝ) : ℂ) := by ext z; simp [alp]
        rw [this]
        refine ((hasDerivAt_muc hδ n hz).div d1 hyc).congr_deriv ?_
        push_cast; field_simp
      rw [d2.deriv]
      calc _ ≤ (‖muc' δ n z‖ / √(z + b) + ‖muc δ n z‖ / (2 * √(z + b) ^ 3)) * √(z + b) := by
            refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (le_of_eq ?_)) hy.le
            rw [norm_div, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le]; simp
        _ = ‖muc' δ n z‖ + ‖muc δ n z‖ / (2 * √(z + b) ^ 2) := by field_simp
        _ ≤ A * √z + A * √z ^ 3 / (2 * √z ^ 2) := by gcongr
        _ = 3 / 2 * (A * √z) := by field_simp; norm_num
        _ ≤ _ := by linarith

/-- The norm of the transposed symbol. -/
theorem norm_tr {v v₀ x : ℝ} (hv : v ^ 2 ≤ c ^ 2) (hv₀ : v₀ ^ 2 ≤ c ^ 2) (α : ℝ → ℂ) (hx : √(c ^ 2 - v ^ 2) < x) :
    ‖tr (c ^ 2 - v ^ 2) (c ^ 2 - v₀ ^ 2) (ysym (c ^ 2 - v₀ ^ 2) (wsym c lam v v₀ α)) x‖ =
      ‖α (x ^ 2 - (c ^ 2 - v ^ 2))‖ / (2 * cv (c ^ 2 - v ^ 2) (c ^ 2 - v₀ ^ 2) x) := by
  have ha : 0 ≤ c ^ 2 - v ^ 2 := by linarith
  have hb : 0 ≤ c ^ 2 - v₀ ^ 2 := by linarith
  have p3 := (cv_arg hb hx).2.2
  have p5 := cv_pos ha hb hx
  rw [tr, ite_eq_left hx, ysym, ite_eq_left (cv_gt ha hb hx), norm_mul, norm_wsym, cv_sq ha hb hx, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show x ^ 2 - (c ^ 2 - v ^ 2) + (c ^ 2 - v₀ ^ 2) - (c ^ 2 - v₀ ^ 2) = x ^ 2 - (c ^ 2 - v ^ 2) by ring, sub_add_cancel, Real.sqrt_sq p3.le]
  field_simp

theorem bdd_tr {v v₀ : ℝ} (hv : v ^ 2 ≤ c ^ 2) (hv₀ : v₀ ^ 2 ≤ c ^ 2) {α : ℝ → ℂ} (hα : Continuous α) {η N : ℝ} (hη : 0 < η)
    (h0 : ∀ z, z ∉ Icc η N → α z = 0) : Bdd (tr (c ^ 2 - v ^ 2) (c ^ 2 - v₀ ^ 2) (ysym (c ^ 2 - v₀ ^ 2) (wsym c lam v v₀ α))) := by
  have ha : 0 ≤ c ^ 2 - v ^ 2 := by linarith
  have hb : 0 ≤ c ^ 2 - v₀ ^ 2 := by linarith
  obtain ⟨C, hC⟩ := (bdd_of_cont hα h0).bdd
  have hm := hα.measurable
  have ma : ∀ w, Measurable (ang c w) := fun w => by unfold ang; fun_prop
  have m1 := ma v
  have m2 := ma v₀
  have m3 : Measurable (wsym c lam v v₀ α) := by unfold wsym; fun_prop
  have m4 : Measurable (ysym (c ^ 2 - v₀ ^ 2) (wsym c lam v v₀ α)) := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have m5 := measurable_cv (c ^ 2 - v ^ 2) (c ^ 2 - v₀ ^ 2)
  refine ⟨Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const, ⟨|C| / (2 * √η), fun x => ?_⟩, √(N + c ^ 2), fun x hx => ?_⟩
  · by_cases hx : √(c ^ 2 - v ^ 2) < x
    · rw [norm_tr hv hv₀ α hx]
      by_cases hz : x ^ 2 - (c ^ 2 - v ^ 2) ∈ Icc η N
      · have : √η ≤ cv (c ^ 2 - v ^ 2) (c ^ 2 - v₀ ^ 2) x := Real.sqrt_le_sqrt (by linarith [hz.1])
        have h2 := Real.sqrt_pos.mpr hη
        exact div_le_div₀ (abs_nonneg _) ((hC _).trans (le_abs_self _)) (by positivity) (by linarith)
      · rw [h0 _ hz, norm_zero, zero_div]; positivity
    · rw [tr_zero x (not_lt.mp hx), norm_zero]; positivity
  · by_cases hx' : √(c ^ 2 - v ^ 2) < x
    · rw [← norm_eq_zero, norm_tr hv hv₀ α hx', h0 _ fun hz => ?_, norm_zero, zero_div]
      exact absurd (Real.abs_le_sqrt (show x ^ 2 ≤ N + c ^ 2 by linarith [hz.2, sq_nonneg v])) (not_le.mpr hx)
    · exact tr_zero x (not_lt.mp hx')

theorem sq_le_of_mem {v : ℝ} (hv : v ∈ Ioo (-c) c) : v ^ 2 ≤ c ^ 2 := by nlinarith [hv.1, hv.2]

/-- The estimate with the weight `1/⟨U⟩`, for `j = 0, 1`. -/
theorem est01 (hc : 0 < c) (hU : 1 ≤ U₀) (hδ : 0 < δ) (ht : IsTail c lam U₀ f k) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, 0 < n → ∀ j ≤ 1, ∀ v₀ ∈ Ioo (-c) c, ∀ u, Bdd u →
    ‖∫ U, (f (U, v₀) : ℂ) * mult (c ^ 2 - v₀ ^ 2) (alp δ n (c ^ 2 - v₀ ^ 2) j) u U‖ₑ ≤
      C * (∫⁻ v in Ioo (-c) v₀, Nk k v) * (∫⁻ U, ENNReal.ofReal (bra U)⁻¹ * ‖u U‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, hb⟩ := muc_bound c hδ
  refine ⟨ENNReal.ofReal (18 * (4 * Real.pi) ^ 2 * (4 * (2 * A) ^ 2 * (1 + |lam|) ^ 2)) ^ (1 / 2 : ℝ), by simp, fun n hn j hj v₀ hv₀ u hu => ?_⟩
  have h2 := sq_le_of_mem hv₀
  have hb0 : 0 ≤ c ^ 2 - v₀ ^ 2 := by linarith
  have H := alp_amp (c := c) hδ hn hb0 (by nlinarith [sq_nonneg v₀]) hA (hb n hn) hj
  have := slice_le hc hU ht hv₀ (alp_contDiff hδ hn hb0 j) (η := 1 / n) (N := 2 * n) (by positivity) (alp_zero hn j) hu
    (M := ENNReal.ofReal (18 * (4 * Real.pi) ^ 2 * (4 * (2 * A) ^ 2 * (1 + |lam|) ^ 2)) * ∫⁻ U, ENNReal.ofReal (bra U)⁻¹ * ‖u U‖ₑ ^ 2) fun v hv => ?_
  · refine this.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; ring
  · have S := H.sym (lam := lam) (sq_le_of_mem ⟨hv.1, hv.2.trans hv₀.2⟩) h2
    exact ⟨(S.op_cont hu).aestronglyMeasurable, S.op_weight hu⟩

/-- The estimate in `L²`, for `j = 2`. -/
theorem est2 (hc : 0 < c) (hU : 1 ≤ U₀) (hδ : 0 < δ) (ht : IsTail c lam U₀ f k) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, 0 < n → ∀ v₀ ∈ Ioo (-c) c, ∀ u, Bdd u →
    ‖∫ U, (f (U, v₀) : ℂ) * mult (c ^ 2 - v₀ ^ 2) (alp δ n (c ^ 2 - v₀ ^ 2) 2) u U‖ₑ ≤
      C * (∫⁻ v in Ioo (-c) v₀, Nk k v) * (∫⁻ U, ‖u U‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, hb⟩ := muc_bound c hδ
  refine ⟨ENNReal.ofReal ((4 * Real.pi) ^ 2 * A ^ 2) ^ (1 / 2 : ℝ), by simp, fun n hn v₀ hv₀ u hu => ?_⟩
  have h2 := sq_le_of_mem hv₀
  have hb0 : 0 ≤ c ^ 2 - v₀ ^ 2 := by linarith
  have hs := alp_contDiff hδ hn hb0 2
  have := slice_le hc hU ht hv₀ hs (η := 1 / n) (N := 2 * n) (by positivity) (alp_zero hn 2) hu
    (M := ENNReal.ofReal ((4 * Real.pi) ^ 2 * A ^ 2) * ∫⁻ U, ‖u U‖ₑ ^ 2) fun v hv => ?_
  · refine this.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; ring
  · have h1 := sq_le_of_mem (c := c) ⟨hv.1, hv.2.trans hv₀.2⟩
    have ha0 : 0 ≤ c ^ 2 - v ^ 2 := by linarith
    have B := bdd_tr (lam := lam) h1 h2 hs.continuous (η := 1 / n) (N := 2 * n) (by positivity) (alp_zero (δ := δ) hn 2)
    refine ⟨(continuous_wv (B.wv_mul hu.integrable (measurable_cv _ _).neg).integrable).aestronglyMeasurable, ?_⟩
    refine le_trans (lintegral_mono fun U => ?_) (op_sq ha0 hb0 B tr_zero (sq_nonneg A) (fun x hx => ?_) hu)
    · refine mul_le_of_le_one_left (by simp) ?_
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_bra U))
    · have p := cv_pos ha0 hb0 hx
      have hx2 := (cv_arg hb0 hx).2.2
      rw [norm_tr h1 h2 _ hx, alp_norm]
      set z := x ^ 2 - (c ^ 2 - v ^ 2) with hz
      have z0 : 0 < z := by have := (cv_arg (b := 0) le_rfl hx).1; linarith
      have t0 : 0 < √z := Real.sqrt_pos.mpr z0
      have t2 : √z ^ 2 = z := Real.sq_sqrt z0.le
      set X := cv (c ^ 2 - v ^ 2) (c ^ 2 - v₀ ^ 2) x with hX
      have e : √(z + (c ^ 2 - v₀ ^ 2)) = X := rfl
      have hX2 : X ^ 2 = z + (c ^ 2 - v₀ ^ 2) := cv_sq ha0 hb0 hx
      rw [e]
      have m := (hb n hn z z0).2.1
      have m1 : ‖muc δ n z‖ ≤ A * √z ^ 3 := by nlinarith [norm_nonneg (muc δ n z), Real.sqrt_nonneg (z + c ^ 2)]
      have m2 : ‖muc δ n z‖ / X ^ 2 ≤ A * √z := by
        rw [div_le_iff₀ (by positivity), hX2]
        refine m1.trans ?_
        rw [pow_succ, t2]
        have : 0 ≤ A * √z := by positivity
        nlinarith
      have m3 : z ≤ x * X := by
        have a1 : √z ≤ x := Real.sqrt_le_iff.mpr ⟨hx2.le, by linarith⟩
        have a2 : √z ≤ X := Real.sqrt_le_iff.mpr ⟨p.le, by linarith⟩
        calc z = √z * √z := by rw [← sq, t2]
          _ ≤ _ := mul_le_mul a1 a2 t0.le hx2.le
      calc _ ≤ (A * √z / (2 * X)) ^ 2 := by gcongr
        _ = A ^ 2 * z / (4 * X ^ 2) := by rw [div_pow, mul_pow, mul_pow, t2]; norm_num
        _ ≤ A ^ 2 * (x * X) / (4 * X ^ 2) := by gcongr
        _ = A ^ 2 * (x / X) / 4 := by field_simp
        _ ≤ _ := by linarith [show 0 ≤ A ^ 2 * (x / X) by positivity]

end HalfStrip.FreeTail.Outer
