/-
The outer part of a tail, 12: the pairing of `f(·, v₀)` with a function whose Fourier transform is supported in `z > 0` is an integral of `k` against waves; with the
bounds of the wave operators this gives the main estimate at fixed `v₀`.
-/
import HalfStrip.FreeTailOuterArc

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ContDiff

variable {c lam U₀ : ℝ} {f k : ℝ × ℝ → ℝ}

theorem contDiff_wv {u : ℝ → ℂ} (hu : Bdd u) : ContDiff ℝ ∞ (wv u) := by
  have h1 : ContDiff ℝ ∞ (𝓕 u) := by
    refine Real.contDiff_fourier (N := ⊤) fun n _ => ?_
    refine ((hu.mul (m := fun x : ℝ => ((x ^ n : ℝ) : ℂ)) (by fun_prop)).integrable.norm).congr (ae_of_all _ fun x => ?_)
    simp only [norm_mul, Complex.norm_real, norm_pow]
  rw [show wv u = fun U => 𝓕 u (-(U / (4 * Real.pi))) from funext fun U => wv_eq_fourier u U]
  exact h1.comp ((contDiff_id.div_const _).neg)

/-- The Fourier transform of `mult`. -/
noncomputable def multSym (b : ℝ) (α u : ℝ → ℂ) (x : ℝ) : ℂ := if √b < x then α (x ^ 2 - b) * wv u (-x) else 0

/-- The image of `u` under the multiplier with the symbol `α(x² - b)` on `x > √b`. -/
noncomputable def mult (b : ℝ) (α u : ℝ → ℂ) (U : ℝ) : ℂ := wv (multSym b α u) U

/-- The symbol of the wave operator from `v₀` to `v`. -/
noncomputable def wop (c lam v v₀ : ℝ) (α u : ℝ → ℂ) : ℝ → ℂ :=
  op (c ^ 2 - v ^ 2) (c ^ 2 - v₀ ^ 2) (tr (c ^ 2 - v ^ 2) (c ^ 2 - v₀ ^ 2) (ysym (c ^ 2 - v₀ ^ 2) (wsym c lam v v₀ α))) u

theorem slice_id (hc : 0 < c) (hU : 1 ≤ U₀) (ht : IsTail c lam U₀ f k) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (-c) c) {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) {η N : ℝ}
    (hη : 0 < η) (h0 : ∀ z, z ∉ Icc η N → α z = 0) {u : ℝ → ℂ} (hu : Bdd u) :
    ∫ U, (f (U, v₀) : ℂ) * mult (c ^ 2 - v₀ ^ 2) α u U = -∫ v in Ioo (-c) v₀, ∫ U, (k (U, v) : ℂ) * wop c lam v v₀ α u U := by
  set b := c ^ 2 - v₀ ^ 2 with hb
  have hb0 : 0 < b := by nlinarith [hv₀.1, hv₀.2]
  have hsq : ∀ v ∈ Icc (-c) c, 0 ≤ c ^ 2 - v ^ 2 := fun v hv => by nlinarith [hv.1, hv.2]
  set B : ℝ → ℂ := fun z => α z * Complex.exp (Complex.I * (-(lam / 2 * ang c v₀ z) : ℝ)) / (2 * Complex.I * (√(z + b) : ℝ)) * wv u (-√(z + b)) with hBd
  have hB0 : ∀ z, z ∉ Icc η N → B z = 0 := fun z hz => by rw [hBd]; simp only; rw [h0 z hz]; simp
  have hB : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.mpr fun z => by
    rcases lt_or_ge z η with hz | hz
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hz] with x hx using hB0 x fun hh => absurd hh.1 (not_le.mpr hx)
    · have z0 : 0 < z := hη.trans_le hz
      have s1 : ContDiffAt ℝ ∞ (fun z => √(z + b)) z := (contDiffAt_id.add contDiffAt_const).sqrt (by simp only [id]; positivity)
      have n1 : √(z + b) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hz2 : v₀ ^ 2 < z + c ^ 2 := by linarith
      have s2 : ContDiffAt ℝ ∞ (fun z => √(z + c ^ 2)) z := (contDiffAt_id.add contDiffAt_const).sqrt (by simp only [id]; positivity)
      have n2 : √(z + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      obtain ⟨g1, g2⟩ := ang_arg hz2
      have s3 : ContDiffAt ℝ ∞ (ang c v₀) z := (Real.contDiffAt_arcsin g2.ne' g1.ne).comp z (contDiffAt_const.div s2 n2)
      have s4 := (contDiffAt_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_const (c := lam / 2)).mul s3).neg)
      have s5 : ContDiffAt ℝ ∞ (fun z : ℝ => 2 * Complex.I * ((√(z + b) : ℝ) : ℂ)) z :=
        (contDiffAt_const (c := 2 * Complex.I)).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z s1)
      have n3 : 2 * Complex.I * ((√(z + b) : ℝ) : ℂ) ≠ 0 := mul_ne_zero (by simp) (by exact_mod_cast n1)
      have s6 : ContDiffAt ℝ ∞ (fun z : ℝ => wv u (-√(z + b))) z := (contDiff_wv hu).contDiffAt.comp z s1.neg
      rw [hBd]; simp only [div_eq_mul_inv]
      exact ((hα.contDiffAt.mul s4.cexp).mul (s5.inv n3)).mul s6
  obtain ⟨h, S, val, hZ⟩ := exists_arc c lam hB hη hB0
  have G := green hc hU ht S (y := v₀) ⟨hv₀.1.le, hv₀.2.le⟩
  have e1 : ∀ U, 4 * W (mU h) (U, v₀) = mult b α u U := by
    intro U
    rw [← W_const_mul, W, mult]
    congr 1; ext x
    simp only [mU, multSym]
    rw [val v₀ ⟨hv₀.1.le, hv₀.2.le⟩ x]
    by_cases hx : 0 < x
    · rw [ite_eq_left hx]
      have e : x ^ 2 + v₀ ^ 2 - c ^ 2 = x ^ 2 - b := by rw [hb]; ring
      rw [e]
      split_ifs with hx2
      · rw [hBd]; simp only
        rw [sub_add_cancel, Real.sqrt_sq hx.le]
        have : Complex.exp (Complex.I * (-(lam / 2 * ang c v₀ (x ^ 2 - b)) : ℝ)) * Complex.exp (Complex.I * (lam / 2 * ang c v₀ (x ^ 2 - b) : ℝ)) = 1 := by
          rw [← Complex.exp_add]; push_cast; ring_nf; simp
        have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
        have hI := Complex.I_ne_zero
        calc _ = (Complex.exp (Complex.I * (-(lam / 2 * ang c v₀ (x ^ 2 - b)) : ℝ)) * Complex.exp (Complex.I * (lam / 2 * ang c v₀ (x ^ 2 - b) : ℝ))) *
              (α (x ^ 2 - b) * wv u (-x)) := by field_simp; norm_num
          _ = _ := by rw [this, one_mul]
      · rw [hB0 _ fun hh => ?_]
        · simp
        · have : x ^ 2 ≤ b := (Real.le_sqrt hx.le hb0.le).mp (not_lt.mp hx2)
          linarith [hh.1]
    · rw [ite_eq_right hx, ite_eq_right (not_lt.mpr ((not_lt.mp hx).trans (Real.sqrt_nonneg b)))]; simp
  have e2 : ∀ v ∈ Ioo (-c) v₀, ∀ U, W h (U, v) = wop c lam v v₀ α u U := by
    intro v hv U
    have hvc : v ∈ Icc (-c) c := ⟨hv.1.le, hv.2.le.trans hv₀.2.le⟩
    set a := c ^ 2 - v ^ 2 with ha
    rw [W, wop, op, ← hb, ← ha]
    congr 1; ext x
    rw [val v hvc x]
    have ha0 : 0 ≤ a := hsq v hvc
    have e : x ^ 2 + v ^ 2 - c ^ 2 = x ^ 2 - a := by rw [ha]; ring
    rw [e]
    by_cases hx : √a < x
    · obtain ⟨-, p2, p3⟩ := cv_arg hb0.le hx
      have p4 := cv_gt ha0 hb0.le hx
      have p5 := cv_pos ha0 hb0.le hx
      have e3 : cv a b x ^ 2 - b = x ^ 2 - a := by rw [cv_sq ha0 hb0.le hx]; ring
      rw [ite_eq_left p3, tr, ite_eq_left hx, ysym, ite_eq_left p4, e3, wsym, hBd]; simp only
      rw [show √(x ^ 2 - a + b) = cv a b x from rfl, ← ha, sub_add_cancel, Real.sqrt_sq p3.le]
      have : Complex.exp (Complex.I * (lam / 2 * (ang c v (x ^ 2 - a) - ang c v₀ (x ^ 2 - a)) : ℝ)) =
          Complex.exp (Complex.I * (-(lam / 2 * ang c v₀ (x ^ 2 - a)) : ℝ)) * Complex.exp (Complex.I * (lam / 2 * ang c v (x ^ 2 - a) : ℝ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]
      have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast p3.ne'
      have hyc : ((cv a b x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p5.ne'
      have hI := Complex.I_ne_zero
      push_cast
      field_simp
    · rw [tr, ite_eq_right hx, zero_mul]
      split_ifs with hx0
      · have : x ^ 2 ≤ a := (Real.le_sqrt hx0.le ha0).mp (not_lt.mp hx)
        rw [hB0 _ fun hh => by linarith [hh.1], zero_mul]
      · rfl
  simp only [e1] at G
  rw [G, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hv' : v ∈ Ioo (-c) c := ⟨hv.1, hv.2.trans hv₀.2⟩
  have z : ∀ U, W (ZS lam h) (U, v) = 0 := by
    intro U; rw [W, wv]; simp only [hZ v hv', mul_zero, integral_zero]
  simp only [z, mul_zero, zero_sub, integral_neg, e2 v hv]

/-- The norm of a slice of `k`. -/
noncomputable def Nk (k : ℝ × ℝ → ℝ) (v : ℝ) : ℝ≥0∞ := (∫⁻ U, ENNReal.ofReal (bra U * k (U, v) ^ 2)) ^ (1 / 2 : ℝ)

theorem le_rpow_half {X Y : ℝ≥0∞} (h : X ^ 2 ≤ Y) : X ≤ Y ^ (1 / 2 : ℝ) := by
  have := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at this

theorem rpow_half_sq (Y : ℝ≥0∞) : (Y ^ (1 / 2 : ℝ)) ^ 2 = Y := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem measurable_Nk {k : ℝ × ℝ → ℝ} (hk : Measurable k) : Measurable (Nk k) := by
  have := continuous_bra.measurable
  unfold Nk
  exact (Measurable.lintegral_prod_left' (f := fun p : ℝ × ℝ => ENNReal.ofReal (bra p.1 * k p ^ 2)) (by fun_prop)).pow_const _

/-- Cauchy-Schwarz on a slice with the weight `⟨U⟩`. -/
theorem cs_bra {g : ℝ → ℝ} (hg : Measurable g) {G : ℝ → ℂ} (hG : AEStronglyMeasurable G) :
    ∫⁻ U, ‖(g U : ℂ) * G U‖ₑ ≤ (∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2)) ^ (1 / 2 : ℝ) * (∫⁻ U, ENNReal.ofReal (bra U)⁻¹ * ‖G U‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hb := continuous_bra.measurable
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine le_rpow_half ?_
  have h := lintegral_cs (μ := volume) (f := fun U => ENNReal.ofReal (√(bra U) * |g U|)) (g := fun U => ENNReal.ofReal (√(bra U)⁻¹) * ‖G U‖ₑ) (by fun_prop)
    (by have := hG.enorm; fun_prop)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 2; ext U
    have hp := bra_pos U
    rw [enorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm, ← Real.sqrt_mul hp.le, mul_inv_cancel₀ hp.ne', Real.sqrt_one, one_mul,
      ← ofReal_norm (g U : ℂ), Complex.norm_real, Real.norm_eq_abs]
  · congr 1
    · congr 1; ext U
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (bra_pos U).le, sq_abs]
    · congr 1; ext U
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (inv_pos.mpr (bra_pos U)).le]

/-- The estimate at fixed `v₀`, from a bound of the wave operators. -/
theorem slice_le (hc : 0 < c) (hU : 1 ≤ U₀) (ht : IsTail c lam U₀ f k) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (-c) c) {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) {η N : ℝ}
    (hη : 0 < η) (h0 : ∀ z, z ∉ Icc η N → α z = 0) {u : ℝ → ℂ} (hu : Bdd u) {M : ℝ≥0∞}
    (hM : ∀ v ∈ Ioo (-c) v₀, AEStronglyMeasurable (wop c lam v v₀ α u) ∧ ∫⁻ U, ENNReal.ofReal (bra U)⁻¹ * ‖wop c lam v v₀ α u U‖ₑ ^ 2 ≤ M) :
    ‖∫ U, (f (U, v₀) : ℂ) * mult (c ^ 2 - v₀ ^ 2) α u U‖ₑ ≤ (∫⁻ v in Ioo (-c) v₀, Nk k v) * M ^ (1 / 2 : ℝ) := by
  have hk := ht.meas'
  rw [slice_id hc hU ht hv₀ hα hη h0 hu, enorm_neg, ← lintegral_mul_const _ (measurable_Nk hk)]
  refine (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' measurableSet_Ioo fun v hv => ?_)
  refine (enorm_integral_le_lintegral_enorm _).trans ((cs_bra (hk.comp (by fun_prop)) (hM v hv).1).trans ?_)
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (hM v hv).2 (by norm_num)) _

theorem Nk_int (hc : 0 < c) (ht : IsTail c lam U₀ f k) : ∫⁻ v in Ioo (-c) c, Nk k v < ⊤ := by
  have hk := ht.meas'
  have hb := continuous_bra.measurable
  have hw := measurable_wall c
  have hN := measurable_Nk hk
  have h := lintegral_cs (μ := volume.restrict (Ioo (-c) c)) (f := fun v => Nk k v * ENNReal.ofReal (√(wall c v))) (g := fun v => ENNReal.ofReal (√(wall c v)⁻¹))
    (by fun_prop) (by fun_prop)
  have e0 : ∫⁻ v in Ioo (-c) c, Nk k v * ENNReal.ofReal (√(wall c v)) * ENNReal.ofReal (√(wall c v)⁻¹) = ∫⁻ v in Ioo (-c) c, Nk k v := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_mul (wall_pos hv).le, mul_inv_cancel₀ (wall_pos hv).ne']; simp
  have e1 : ∫⁻ v in Ioo (-c) c, (Nk k v * ENNReal.ofReal (√(wall c v))) ^ 2 = ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) := by
    rw [band_measure, lintegral_prod_symm' _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    rw [mul_pow, Nk, rpow_half_sq, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (wall_pos hv).le, ← lintegral_mul_const _ (by fun_prop)]
    congr 1; ext U
    rw [← ENNReal.ofReal_mul (mul_nonneg (bra_pos U).le (sq_nonneg _))]; congr 1; ring
  have e2 : ∫⁻ v in Ioo (-c) c, ENNReal.ofReal (√(wall c v)⁻¹) ^ 2 < ⊤ := by
    refine lt_of_eq_of_lt ?_ (integrable_inv_wall hc).lintegral_lt_top
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    rw [← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (inv_pos.mpr (wall_pos hv)).le]
  rw [e0, e1] at h
  by_contra hh
  rw [not_lt, top_le_iff] at hh
  rw [hh] at h
  exact absurd (h.trans_lt (ENNReal.mul_lt_top ht.normk e2)) (by simp)

end HalfStrip.FreeTail.Outer
