/-
The outer part of a tail, 5: the bound of `op` on `L²(dU/⟨U⟩)`.
-/
import HalfStrip.FreeTailOuterWeight

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

variable {a b A : ℝ} {s s' : ℝ → ℂ}

theorem enorm_sq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem Sym.adj_meas (h : Sym a b A s s') {κ : ℝ → ℂ} (hκ : Bdd κ) : Continuous (adj a b s κ) :=
  continuous_wv (h.bdd.wv_mul hκ.integrable (measurable_cv b a)).integrable

/-- A factor `U` is a derivative of the symbol. -/
theorem Sym.adj_mul (h : Sym a b A s s') {κ : ℝ → ℂ} (hκ : Bdd κ) (U : ℝ) :
    wv (fun y => s' y * wv κ (cv b a y) + mulY a b s y * wv (fun V => Complex.I * V / 2 * κ V) (cv b a y)) U = -(Complex.I * U / 2) * adj a b s κ U := by
  obtain ⟨r₁, r₂, hr, h0⟩ := h.zero'
  have hκ1 : Bdd fun V : ℝ => Complex.I * V / 2 * κ V := hκ.mul (by fun_prop)
  have hκ2 : Bdd fun V : ℝ => (V : ℂ) * κ V := hκ.mul (by fun_prop)
  have hd : ∀ y, HasDerivAt (fun y => s y * wv κ (cv b a y)) (s' y * wv κ (cv b a y) + mulY a b s y * wv (fun V => Complex.I * V / 2 * κ V) (cv b a y)) y := by
    intro y
    by_cases hy : √b < y
    · have h1 := (hasDerivAt_wv hκ.integrable hκ2.integrable (cv b a y)).scomp y (cv_deriv h.hb h.ha hy)
      have h2 := (h.der y).mul h1
      refine h2.congr_deriv ?_
      simp only [mulY, Function.comp, Complex.real_smul]; ring
    · have hy' : y ∉ Icc r₁ r₂ := fun hh => hy (hr.trans_le hh.1)
      rw [mulY, (h0 y hy').1, (h0 y hy').2]
      simp only [zero_mul, add_zero]
      refine (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy'] with x hx
      rw [(h0 x hx).1, zero_mul]
  have hder : deriv (fun y => s y * wv κ (cv b a y)) = fun y => s' y * wv κ (cv b a y) + mulY a b s y * wv (fun V => Complex.I * V / 2 * κ V) (cv b a y) :=
    funext fun y => (hd y).deriv
  have i1 := (h.bdd.wv_mul hκ.integrable (measurable_cv b a)).integrable
  have i2 := (h.bdd'.wv_mul hκ.integrable (measurable_cv b a)).integrable
  have i3 := (h.bddY.wv_mul hκ1.integrable (measurable_cv b a)).integrable
  rw [← hder, wv_deriv i1 (fun y => (hd y).differentiableAt) (by rw [hder]; exact i2.add i3), adj]

/-- The bound of the adjoint operator on `L²(⟨U⟩² dU)`. -/
theorem Sym.adj_bound (h : Sym a b A s s') {κ : ℝ → ℂ} (hκ : Bdd κ) :
    ∫⁻ U, ENNReal.ofReal (1 + U ^ 2) * ‖adj a b s κ U‖ₑ ^ 2 ≤ ENNReal.ofReal (9 * (4 * Real.pi) ^ 2 * A) * ∫⁻ U, ENNReal.ofReal (1 + U ^ 2) * ‖κ U‖ₑ ^ 2 := by
  have hpi := Real.pi_pos
  have hA := h.hA
  have hκ1 : Bdd fun V : ℝ => Complex.I * V / 2 * κ V := hκ.mul (by fun_prop)
  have b1 := h.bdd.wv_mul hκ.integrable (measurable_cv b a)
  have b2 := h.bdd'.wv_mul hκ.integrable (measurable_cv b a)
  have b3 := h.bddY.wv_mul hκ1.integrable (measurable_cv b a)
  have z1 := h.zero
  have z2 : ∀ y ≤ √b, s' y = 0 := by
    obtain ⟨r₁, r₂, hr, h0⟩ := h.zero'
    intro y hy; exact (h0 y fun hh => absurd (hr.trans_le hh.1) (not_lt.mpr hy)).2
  have z3 : ∀ y ≤ √b, mulY a b s y = 0 := fun y hy => by rw [mulY, z1 y hy, zero_mul]
  set I0 := ∫⁻ U, ‖κ U‖ₑ ^ 2
  set I1 := ∫⁻ U, ‖Complex.I * U / 2 * κ U‖ₑ ^ 2
  have p0 : ∫⁻ x, ‖wv κ x‖ₑ ^ 2 = ENNReal.ofReal (4 * Real.pi) * I0 := lintegral_wv hκ.integrable (hκ.memLp 2)
  have p1 : ∫⁻ x, ‖wv (fun V => Complex.I * V / 2 * κ V) x‖ₑ ^ 2 = ENNReal.ofReal (4 * Real.pi) * I1 := lintegral_wv hκ1.integrable (hκ1.memLp 2)
  have q0 : ∫⁻ U, ‖adj a b s κ U‖ₑ ^ 2 ≤ ENNReal.ofReal ((4 * Real.pi) ^ 2 * A) * I0 := by
    rw [adj, lintegral_wv b1.integrable (b1.memLp 2)]
    calc _ ≤ ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal A * (ENNReal.ofReal (4 * Real.pi) * I0)) := by
          rw [← p0]; gcongr; exact lintegral_comp_le h.hb h.ha z1 hA h.b1 _
      _ = _ := by rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  have q1 : ∫⁻ U : ℝ, ‖-(Complex.I * U / 2) * adj a b s κ U‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * (4 * Real.pi) ^ 2 * A) * (I0 + I1) := by
    simp only [← h.adj_mul hκ]
    have L := lintegral_wv (h := fun y => s' y * wv κ (cv b a y) + mulY a b s y * wv (fun V => Complex.I * V / 2 * κ V) (cv b a y))
      (b2.integrable.add b3.integrable) ((b2.memLp 2).add (b3.memLp 2))
    rw [L]
    calc _ ≤ ENNReal.ofReal (4 * Real.pi) * (2 * (ENNReal.ofReal A * (ENNReal.ofReal (4 * Real.pi) * I0) + ENNReal.ofReal A * (ENNReal.ofReal (4 * Real.pi) * I1))) := by
          refine mul_le_mul_right ?_ _
          calc _ ≤ ∫⁻ y, 2 * (‖s' y * wv κ (cv b a y)‖ₑ ^ 2 + ‖mulY a b s y * wv (fun V => Complex.I * V / 2 * κ V) (cv b a y)‖ₑ ^ 2) :=
                lintegral_mono fun y => enorm_add_sq_le _ _
            _ = 2 * ((∫⁻ y, ‖s' y * wv κ (cv b a y)‖ₑ ^ 2) + ∫⁻ y, ‖mulY a b s y * wv (fun V => Complex.I * V / 2 * κ V) (cv b a y)‖ₑ ^ 2) := by
                have := b2.meas
                rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (by fun_prop)]
            _ ≤ _ := by
                rw [← p0, ← p1]
                exact mul_le_mul_right (add_le_add (lintegral_comp_le h.hb h.ha z2 hA h.b2 _) (lintegral_comp_le h.hb h.ha z3 hA h.b3 _)) _
      _ = _ := by
          rw [← mul_add, ← mul_add, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hm := (h.adj_meas hκ).measurable
  have hkm := hκ.meas
  have e1 : ∀ U : ℝ, ∀ z : ℂ, ENNReal.ofReal (1 + U ^ 2) * ‖z‖ₑ ^ 2 = ‖z‖ₑ ^ 2 + 4 * ‖Complex.I * U / 2 * z‖ₑ ^ 2 := by
    intro U z
    rw [enorm_sq, enorm_sq, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_pow, div_pow, sq_abs]
    norm_num; ring
  have e2 : ∫⁻ U, ENNReal.ofReal (1 + U ^ 2) * ‖κ U‖ₑ ^ 2 = I0 + 4 * I1 := by
    simp only [e1]; rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (by simp)]
  calc _ = (∫⁻ U, ‖adj a b s κ U‖ₑ ^ 2) + 4 * ∫⁻ U : ℝ, ‖-(Complex.I * U / 2) * adj a b s κ U‖ₑ ^ 2 := by
        simp only [e1, neg_mul, enorm_neg]; rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (by simp)]
    _ ≤ ENNReal.ofReal ((4 * Real.pi) ^ 2 * A) * I0 + 4 * (ENNReal.ofReal (2 * (4 * Real.pi) ^ 2 * A) * (I0 + I1)) := by gcongr
    _ = ENNReal.ofReal (9 * (4 * Real.pi) ^ 2 * A) * I0 + ENNReal.ofReal (8 * (4 * Real.pi) ^ 2 * A) * I1 := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_add, ← add_assoc, ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 3 <;> ring
    _ ≤ ENNReal.ofReal (9 * (4 * Real.pi) ^ 2 * A) * I0 + ENNReal.ofReal (9 * (4 * Real.pi) ^ 2 * A) * (4 * I1) := by
        refine add_le_add le_rfl ?_
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
        · gcongr; norm_num
        · exact le_mul_of_one_le_left (by simp) (by norm_num)
    _ = _ := by rw [e2, mul_add]

theorem Sym.op_cont (h : Sym a b A s s') {u : ℝ → ℂ} (hu : Bdd u) : Continuous (op a b (tr a b s) u) :=
  continuous_wv (h.bddT.wv_mul hu.integrable (measurable_cv a b).neg).integrable

/-- The bound on `L²(dU/⟨U⟩²)`. -/
theorem Sym.op_bound2 (h : Sym a b A s s') {u : ℝ → ℂ} (hu : Bdd u) :
    ∫⁻ U, ENNReal.ofReal ((1 + U ^ 2)⁻¹) * ‖op a b (tr a b s) u U‖ₑ ^ 2 ≤
      ENNReal.ofReal (9 * (4 * Real.pi) ^ 2 * A) * ∫⁻ U, ENNReal.ofReal ((1 + U ^ 2)⁻¹) * ‖u U‖ₑ ^ 2 := by
  set g := op a b (tr a b s) u with hg
  have hgc : Continuous g := h.op_cont hu
  have hum := hu.meas
  set P := ∫⁻ U, ENNReal.ofReal ((1 + U ^ 2)⁻¹) * ‖u U‖ₑ ^ 2 with hP
  have loc : ∀ n : ℕ, ∫⁻ U in Icc (-(n : ℝ)) n, ENNReal.ofReal ((1 + U ^ 2)⁻¹) * ‖g U‖ₑ ^ 2 ≤ ENNReal.ofReal (9 * (4 * Real.pi) ^ 2 * A) * P := by
    intro n
    have hrc : Continuous fun U : ℝ => (1 + U ^ 2)⁻¹ := Continuous.inv₀ (by fun_prop) fun U => by positivity
    set κ : ℝ → ℂ := (Icc (-(n : ℝ)) n).indicator fun U => (((1 + U ^ 2)⁻¹ : ℝ) : ℂ) * conj (g U) with hκd
    have hκ : Bdd κ := by
      have hc : Continuous fun U : ℝ => (((1 + U ^ 2)⁻¹ : ℝ) : ℂ) * conj (g U) :=
        (Complex.continuous_ofReal.comp hrc).mul (Complex.continuous_conj.comp hgc)
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(n : ℝ)) (b := n)).exists_bound_of_continuousOn hc.continuousOn
      refine ⟨hc.measurable.indicator measurableSet_Icc, ⟨|C|, fun y => ?_⟩, n, fun y hy => indicator_of_notMem (fun hh => ?_) _⟩
      · by_cases hy : y ∈ Icc (-(n : ℝ)) n
        · rw [hκd, indicator_of_mem hy]; exact (hC y hy).trans (le_abs_self _)
        · rw [hκd, indicator_of_notMem hy, norm_zero]; positivity
      · exact absurd (abs_le.mpr hh) (not_le.mpr hy)
    set X := ∫⁻ U in Icc (-(n : ℝ)) n, ENNReal.ofReal ((1 + U ^ 2)⁻¹) * ‖g U‖ₑ ^ 2 with hX
    have eX : X = ∫⁻ U, (Icc (-(n : ℝ)) n).indicator (fun U => ENNReal.ofReal ((1 + U ^ 2)⁻¹) * ‖g U‖ₑ ^ 2) U := (lintegral_indicator measurableSet_Icc _).symm
    have hfin : X < ⊤ := by
      have : ContinuousOn (fun U : ℝ => (1 + U ^ 2)⁻¹ * ‖g U‖ ^ 2) (Icc (-(n : ℝ)) n) := (hrc.mul (by fun_prop)).continuousOn
      have h1 := (this.integrableOn_Icc (μ := volume)).lintegral_lt_top
      refine lt_of_eq_of_lt ?_ h1
      rw [hX]; congr 1; ext U; rw [enorm_sq, ← ENNReal.ofReal_mul (by positivity)]
    have e1 : ‖∫ U, g U * κ U‖ₑ = X := by
      have : ∫ U, g U * κ U = ((∫ U, (Icc (-(n : ℝ)) n).indicator (fun U => (1 + U ^ 2)⁻¹ * ‖g U‖ ^ 2) U : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]; congr 1; ext U
        by_cases hy : U ∈ Icc (-(n : ℝ)) n
        · rw [hκd, indicator_of_mem hy, indicator_of_mem hy, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
        · rw [hκd, indicator_of_notMem hy, indicator_of_notMem hy]; simp
      have hnn : ∀ U, 0 ≤ (Icc (-(n : ℝ)) n).indicator (fun U => (1 + U ^ 2)⁻¹ * ‖g U‖ ^ 2) U := fun U => indicator_nonneg (fun U _ => by positivity) U
      rw [this, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hnn), ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ hnn), eX]
      · congr 1; ext U
        by_cases hy : U ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem hy, indicator_of_mem hy, enorm_sq, ← ENNReal.ofReal_mul (by positivity)]
        · rw [indicator_of_notMem hy, indicator_of_notMem hy]; simp
      · rw [integrable_indicator_iff measurableSet_Icc]
        exact (hrc.mul (by fun_prop)).continuousOn.integrableOn_Icc
    have e2 : ∫⁻ U, ENNReal.ofReal (1 + U ^ 2) * ‖κ U‖ₑ ^ 2 = X := by
      rw [eX]; congr 1; ext U
      by_cases hy : U ∈ Icc (-(n : ℝ)) n
      · rw [hκd, indicator_of_mem hy, indicator_of_mem hy, enorm_mul, mul_pow, enorm_sq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        congr 2
        · field_simp
        · rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
      · rw [hκd, indicator_of_notMem hy, indicator_of_notMem hy]; simp
    have hadj := (h.adj_meas hκ).measurable
    have e3 : X ^ 2 ≤ P * (ENNReal.ofReal (9 * (4 * Real.pi) ^ 2 * A) * X) := by
      calc X ^ 2 = ‖∫ U, u U * adj a b s κ (-U)‖ₑ ^ 2 := by rw [← h.exchange hu hκ, ← hg, e1]
        _ ≤ (∫⁻ U, ‖u U * adj a b s κ (-U)‖ₑ) ^ 2 := by gcongr; exact enorm_integral_le_lintegral_enorm _
        _ = (∫⁻ U, (ENNReal.ofReal (√(1 + U ^ 2)⁻¹) * ‖u U‖ₑ) * (ENNReal.ofReal (√(1 + U ^ 2)) * ‖adj a b s κ (-U)‖ₑ)) ^ 2 := by
            congr 2; ext U
            rw [enorm_mul, mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_mul (by positivity), inv_mul_cancel₀ (by positivity)]
            simp
        _ ≤ (∫⁻ U, (ENNReal.ofReal (√(1 + U ^ 2)⁻¹) * ‖u U‖ₑ) ^ 2) * ∫⁻ U, (ENNReal.ofReal (√(1 + U ^ 2)) * ‖adj a b s κ (-U)‖ₑ) ^ 2 :=
            lintegral_cs (by fun_prop) (by fun_prop)
        _ = P * ∫⁻ U : ℝ, ENNReal.ofReal (1 + U ^ 2) * ‖adj a b s κ U‖ₑ ^ 2 := by
            congr 1
            · rw [hP]; congr 1; ext U; rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity)]
            · rw [← lintegral_neg_eq_self]; congr 1; ext U
              rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity), neg_neg, neg_sq]
        _ ≤ _ := by rw [← e2]; exact mul_le_mul_right (h.adj_bound hκ) _
    rcases eq_or_ne X 0 with h0 | h0
    · rw [h0]; simp
    · rw [sq, ← mul_assoc, mul_comm P] at e3
      exact (ENNReal.mul_le_mul_iff_left h0 hfin.ne).mp e3
  have hcov : ⋃ n : ℕ, Icc (-(n : ℝ)) n = univ := by
    refine eq_univ_of_forall fun U => mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |U|
    exact ⟨n, abs_le.mp hn⟩
  rw [← setLIntegral_univ, ← hcov, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun m n hmn => Icc_subset_Icc (by simpa using hmn) (by simpa using hmn))]
  exact iSup_le loc

end HalfStrip.FreeTail.Outer
