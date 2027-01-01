/-
The outer part of a tail, 18: the limit in which the cut-off is removed, at fixed `v`, in `L²(⟨U⟩ dU)`.
-/
import HalfStrip.FreeTailOuterUni

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c δ : ℝ} {Ψ : ℝ × ℝ → ℝ}

/-- The Fourier transform of a slice and its derivative. -/
noncomputable def ph (Ψ : ℝ × ℝ → ℝ) (v x : ℝ) : ℂ := Ft Ψ (x, v)
noncomputable def ph' (Ψ : ℝ × ℝ → ℝ) (v x : ℝ) : ℂ := -(Complex.I / 2) * Ft (fun q => q.1 * Ψ q) (x, v)

/-- The derivative of the symbol `multSym`. -/
noncomputable def dSym (b : ℝ) (α α' φ φ' : ℝ → ℂ) (x : ℝ) : ℂ := if √b < x then (2 * x : ℝ) * α' (x ^ 2 - b) * φ x + α (x ^ 2 - b) * φ' x else 0

theorem multSym_ph (b : ℝ) (α : ℝ → ℂ) (v x : ℝ) : multSym b α (sl Ψ v) x = if √b < x then α (x ^ 2 - b) * ph Ψ v x else 0 := rfl

theorem arg_pos {b x : ℝ} (hx : √b < x) : 0 < x ^ 2 - b := by
  have := (Real.sqrt_lt' ((Real.sqrt_nonneg b).trans_lt hx)).mp hx; linarith

theorem muc'_zero (hδ : 0 < δ) {n z : ℝ} (hn : 0 < n) (hz0 : 0 < z) (hz : z < 1 / n) : muc' δ n z = 0 := by
  have : muc δ n =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hz] with y hy using muc_zero hn y fun hh => absurd hh.1 (not_le.mpr hy)
  exact (hasDerivAt_muc hδ n hz0).unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq this)

theorem hasDerivAt_sym (hδ : 0 < δ) (hΨ : Tst c Ψ) {n b : ℝ} (hn : 0 < n) (hb : 0 ≤ b) (v x : ℝ) :
    HasDerivAt (multSym b (muc δ n) (sl Ψ v)) (dSym b (muc δ n) (muc' δ n) (ph Ψ v) (ph' Ψ v) x) x := by
  by_cases hx : √b < x
  · have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - b) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).sub_const b
    have h2 := ((hasDerivAt_muc hδ n (arg_pos hx)).scomp x h1).mul (hΨ.ft_mulU x v)
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [multSym_ph, ite_eq_left (mem_Ioi.mp hy)]; rfl
    · rw [dSym, ite_eq_left hx]; simp only [Complex.real_smul, Function.comp]; rfl
  · rw [dSym, ite_eq_right hx]
    refine (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_
    have : x < √(b + 1 / n) := (not_lt.mp hx).trans_lt (Real.sqrt_lt_sqrt hb (by linarith [show 0 < 1 / n by positivity]))
    filter_upwards [Iio_mem_nhds this] with y hy
    rw [multSym_ph]; split_ifs with h
    · have h2 : y ^ 2 < b + 1 / n := (Real.lt_sqrt ((Real.sqrt_nonneg b).trans h.le)).mp hy
      rw [muc_zero hn _ fun hh => by linarith [hh.1], zero_mul]
    · rfl

theorem ev_chi {z : ℝ} (hz : 0 < z) : ∀ᶠ n : ℕ in atTop, muc δ ((n : ℝ) + 1) z = mu δ z ∧ muc' δ ((n : ℝ) + 1) z = mu' δ z := by
  obtain ⟨D, _, hD⟩ := smooth_deriv_bound
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / z) z)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : max (2 / z) z < (n : ℝ) + 1 := hN.trans_le (by have : (N : ℝ) ≤ n := by exact_mod_cast hn
                                                           linarith)
  have h2 : 1 < ((n : ℝ) + 1) * z - 1 := by
    have := (le_max_left _ _).trans_lt h1; rw [div_lt_iff₀ hz] at this; linarith
  have h3 : z / ((n : ℝ) + 1) - 1 < 0 := by
    have := (le_max_right _ _).trans_lt h1; rw [sub_neg, div_lt_one (by positivity)]; exact this
  have c1 : chi ((n : ℝ) + 1) z = 1 := by
    rw [chi, Real.smoothTransition.one_of_one_le h2.le, Real.smoothTransition.zero_of_nonpos h3.le]; simp
  have c2 : chi' ((n : ℝ) + 1) z = 0 := by
    rw [chi', (hD _).2 fun hh => absurd hh.2 (not_le.mpr h2), (hD (z / _ - 1)).2 fun hh => absurd hh.1 (not_le.mpr h3)]; simp
  rw [muc, muc', c1, c2]; simp

/-- The dominating function. -/
theorem sym_dom (hδ : 0 < δ) (hΨ : Tst c Ψ) : ∃ C, 0 ≤ C ∧ ∀ n, 0 < n → ∀ v ∈ Ioo (-c) c, ∀ x,
    ‖multSym (c ^ 2 - v ^ 2) (muc δ n) (sl Ψ v) x‖ ≤ C * (1 + x ^ 2)⁻¹ ∧
      ‖dSym (c ^ 2 - v ^ 2) (muc δ n) (muc' δ n) (ph Ψ v) (ph' Ψ v) x‖ ≤ C * (1 + x ^ 2)⁻¹ := by
  obtain ⟨A, hA, hb⟩ := muc_bound c hδ
  obtain ⟨C₀, h0, e0⟩ := hΨ.ft_decay (-c) c
  obtain ⟨C₁, h1, e1⟩ := hΨ.mulU.ft_decay (-c) c
  refine ⟨A * (2 * C₀ + C₁), by positivity, fun n hn v hv x => ?_⟩
  have p0 : ‖ph Ψ v x‖ ≤ C₀ * r2 x := e0 x v ⟨hv.1.le, hv.2.le⟩
  have p1 : ‖ph' Ψ v x‖ ≤ C₁ * r2 x := by
    rw [ph', norm_mul, norm_neg, norm_div, Complex.norm_I]
    have := e1 x v ⟨hv.1.le, hv.2.le⟩
    change ‖Ft (fun q => q.1 * Ψ q) (x, v)‖ ≤ C₁ * r2 x at this
    have n0 := norm_nonneg (Ft (fun q => q.1 * Ψ q) (x, v))
    norm_num; linarith
  have q1 : r2 x ≤ (1 + x ^ 2)⁻¹ := inv_anti₀ (by positivity) (le_self_pow₀ (by nlinarith [sq_nonneg x]) (by norm_num))
  have q2 : |x| * r2 x ≤ (1 + x ^ 2)⁻¹ := by
    have : |x| ≤ 1 + x ^ 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1)]
    calc _ ≤ (1 + x ^ 2) * r2 x := by gcongr; exact (r2_pos x).le
      _ = _ := by rw [r2]; field_simp
  have rp := (r2_pos x).le
  have ip : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
  by_cases hx : √(c ^ 2 - v ^ 2) < x
  · have hz := arg_pos hx
    obtain ⟨b1, -, b3⟩ := hb n hn _ hz
    have hx0 : 0 < x := (Real.sqrt_nonneg _).trans_lt hx
    set z := x ^ 2 - (c ^ 2 - v ^ 2) with hzd
    have s1 : √z ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by linarith [sq_le_of_mem hv]⟩
    have s2 : x ≤ 1 + √(z + c ^ 2) := by
      have : x ≤ √(z + c ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg v]); linarith
    have b4 : ‖muc' δ n z‖ * x ≤ A * |x| := by
      rw [abs_of_pos hx0]
      calc _ ≤ ‖muc' δ n z‖ * (1 + √(z + c ^ 2)) := by gcongr
        _ ≤ A * √z := b3
        _ ≤ _ := by gcongr
    constructor
    · rw [multSym_ph, ite_eq_left hx, norm_mul]
      calc _ ≤ A * (C₀ * r2 x) := mul_le_mul b1 p0 (norm_nonneg _) hA
        _ ≤ A * (C₀ * (1 + x ^ 2)⁻¹) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hA h0) ip, mul_nonneg (mul_nonneg hA h1) ip]
    · rw [dSym, ite_eq_left hx]
      calc _ ≤ 2 * (‖muc' δ n z‖ * x) * ‖ph Ψ v x‖ + ‖muc δ n z‖ * ‖ph' Ψ v x‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
        _ ≤ 2 * (A * |x|) * (C₀ * r2 x) + A * (C₁ * r2 x) := by gcongr
        _ = 2 * A * C₀ * (|x| * r2 x) + A * C₁ * r2 x := by ring
        _ ≤ 2 * A * C₀ * (1 + x ^ 2)⁻¹ + A * C₁ * (1 + x ^ 2)⁻¹ := by gcongr
        _ = _ := by ring
  · rw [multSym_ph, dSym, ite_eq_right hx, ite_eq_right hx, norm_zero]
    constructor <;> positivity

theorem sym_lim (Ψ : ℝ × ℝ → ℝ) (b v x : ℝ) : ∀ᶠ n : ℕ in atTop, multSym b (muc δ ((n : ℝ) + 1)) (sl Ψ v) x = multSym b (mu δ) (sl Ψ v) x ∧
    dSym b (muc δ ((n : ℝ) + 1)) (muc' δ ((n : ℝ) + 1)) (ph Ψ v) (ph' Ψ v) x = dSym b (mu δ) (mu' δ) (ph Ψ v) (ph' Ψ v) x := by
  by_cases hx : √b < x
  · filter_upwards [ev_chi (δ := δ) (arg_pos hx)] with n hn
    rw [multSym_ph, multSym_ph, dSym, dSym, hn.1, hn.2]; exact ⟨rfl, rfl⟩
  · refine Eventually.of_forall fun n => ?_
    simp only [multSym_ph, dSym, ite_eq_right hx, and_self]

theorem meas_syms (hδ : 0 < δ) (hΨ : Tst c Ψ) {n b : ℝ} (hn : 0 < n) (hb : 0 ≤ b) (v : ℝ) :
    Measurable (multSym b (muc δ n) (sl Ψ v)) ∧ Measurable (dSym b (muc δ n) (muc' δ n) (ph Ψ v) (ph' Ψ v)) := by
  have h1 : Continuous (multSym b (muc δ n) (sl Ψ v)) := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_sym hδ hΨ hn hb v x).continuousAt
  refine ⟨h1.measurable, ?_⟩
  have : dSym b (muc δ n) (muc' δ n) (ph Ψ v) (ph' Ψ v) = deriv (multSym b (muc δ n) (sl Ψ v)) := funext fun x => (hasDerivAt_sym hδ hΨ hn hb v x).deriv.symm
  rw [this]; exact measurable_deriv _

/-- The distance of the cut-off multiplier from its limit. -/
noncomputable def Ed (c δ : ℝ) (Ψ : ℝ × ℝ → ℝ) (n : ℕ) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ U, ENNReal.ofReal (bra U) * ‖mult (c ^ 2 - v ^ 2) (muc δ ((n : ℝ) + 1)) (sl Ψ v) U - mult (c ^ 2 - v ^ 2) (mu δ) (sl Ψ v) U‖ₑ ^ 2

theorem wv_lim {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ} {g : ℝ → ℝ} (hF : ∀ n, Measurable (F n)) (hg : Integrable g) (hb : ∀ n x, ‖F n x‖ ≤ g x)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) (U : ℝ) : Tendsto (fun n => wv (F n) U) atTop (𝓝 (wv G U)) := by
  refine tendsto_integral_of_dominated_convergence g (fun n => ((by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * x * U / 2)).measurable.mul (hF n)).aestronglyMeasurable)
    hg (fun n => ae_of_all _ fun x => by rw [norm_mul, norm_wexp, one_mul]; exact hb n x) (ae_of_all _ fun x => (hl x).const_mul _)

theorem Ed_lim (hδ : 0 < δ) (hΨ : Tst c Ψ) : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ v ∈ Ioo (-c) c, (∀ n, Ed c δ Ψ n v ≤ B) ∧ Tendsto (fun n => Ed c δ Ψ n v) atTop (𝓝 0) ∧
    ∀ U, Tendsto (fun n : ℕ => mult (c ^ 2 - v ^ 2) (muc δ ((n : ℝ) + 1)) (sl Ψ v) U) atTop (𝓝 (mult (c ^ 2 - v ^ 2) (mu δ) (sl Ψ v) U)) := by
  obtain ⟨C, hC, hdom⟩ := sym_dom (c := c) hδ hΨ
  have ig : Integrable fun x : ℝ => C * (1 + x ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul C
  have ig2 : ∫⁻ x : ℝ, ENNReal.ofReal ((2 * (C * (1 + x ^ 2)⁻¹)) ^ 2) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) (integrable_inv_one_add_sq.const_mul (4 * C ^ 2)).lintegral_lt_top
    have h1 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    have h2 : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
    have : (2 * (C * (1 + x ^ 2)⁻¹)) ^ 2 = 4 * C ^ 2 * ((1 + x ^ 2)⁻¹ * (1 + x ^ 2)⁻¹) := by ring
    rw [this]; gcongr; exact mul_le_of_le_one_right h2 h1
  set J := ∫⁻ x : ℝ, ENNReal.ofReal ((2 * (C * (1 + x ^ 2)⁻¹)) ^ 2) with hJ
  have np : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n => by positivity
  refine ⟨ENNReal.ofReal (4 * Real.pi) * J + 4 * (ENNReal.ofReal (4 * Real.pi) * J), by simp [ENNReal.mul_eq_top, ig2.ne], fun v hv => ?_⟩
  have hb : 0 ≤ c ^ 2 - v ^ 2 := by linarith [sq_le_of_mem hv]
  set b := c ^ 2 - v ^ 2 with hbd
  set S : ℕ → ℝ → ℂ := fun n => multSym b (muc δ ((n : ℝ) + 1)) (sl Ψ v) with hS
  set S' : ℕ → ℝ → ℂ := fun n => dSym b (muc δ ((n : ℝ) + 1)) (muc' δ ((n : ℝ) + 1)) (ph Ψ v) (ph' Ψ v) with hS'
  set Z := multSym b (mu δ) (sl Ψ v) with hZ
  set Z' := dSym b (mu δ) (mu' δ) (ph Ψ v) (ph' Ψ v) with hZ'
  have mS : ∀ n, Measurable (S n) := fun n => (meas_syms hδ hΨ (np n) hb v).1
  have mS' : ∀ n, Measurable (S' n) := fun n => (meas_syms hδ hΨ (np n) hb v).2
  have lS : ∀ x, Tendsto (fun n => S n x) atTop (𝓝 (Z x)) := fun x =>
    tendsto_const_nhds.congr' (by filter_upwards [sym_lim (δ := δ) Ψ b v x] with n hn using hn.1.symm)
  have lS' : ∀ x, Tendsto (fun n => S' n x) atTop (𝓝 (Z' x)) := fun x =>
    tendsto_const_nhds.congr' (by filter_upwards [sym_lim (δ := δ) Ψ b v x] with n hn using hn.2.symm)
  have bS : ∀ n x, ‖S n x‖ ≤ C * (1 + x ^ 2)⁻¹ := fun n x => (hdom _ (np n) v hv x).1
  have bS' : ∀ n x, ‖S' n x‖ ≤ C * (1 + x ^ 2)⁻¹ := fun n x => (hdom _ (np n) v hv x).2
  have bZ : ∀ x, ‖Z x‖ ≤ C * (1 + x ^ 2)⁻¹ := fun x => le_of_tendsto (lS x).norm (Eventually.of_forall fun n => bS n x)
  have bZ' : ∀ x, ‖Z' x‖ ≤ C * (1 + x ^ 2)⁻¹ := fun x => le_of_tendsto (lS' x).norm (Eventually.of_forall fun n => bS' n x)
  have mZ : Measurable Z := measurable_of_tendsto_metrizable mS (tendsto_pi_nhds.mpr lS)
  have mZ' : Measurable Z' := measurable_of_tendsto_metrizable mS' (tendsto_pi_nhds.mpr lS')
  have iS : ∀ n, Integrable (S n) := fun n => ig.mono' (mS n).aestronglyMeasurable (ae_of_all _ (bS n))
  have iS' : ∀ n, Integrable (S' n) := fun n => ig.mono' (mS' n).aestronglyMeasurable (ae_of_all _ (bS' n))
  have iZ : Integrable Z := ig.mono' mZ.aestronglyMeasurable (ae_of_all _ bZ)
  have iZ' : Integrable Z' := ig.mono' mZ'.aestronglyMeasurable (ae_of_all _ bZ')
  have wS := wv_lim mS ig bS lS
  have wS' := wv_lim mS' ig bS' lS'
  have parts : ∀ n U, wv (S' n) U = -(Complex.I * U / 2) * wv (S n) U := by
    intro n U
    have e : deriv (S n) = S' n := funext fun x => (hasDerivAt_sym hδ hΨ (np n) hb v x).deriv
    rw [← e]
    exact wv_deriv (iS n) (fun x => (hasDerivAt_sym hδ hΨ (np n) hb v x).differentiableAt) (by rw [e]; exact iS' n) U
  have partsZ : ∀ U, wv Z' U = -(Complex.I * U / 2) * wv Z U := fun U =>
    tendsto_nhds_unique (wS' U) (by simp only [parts]; exact (wS U).const_mul _)
  have l2 : ∀ {G : ℝ → ℂ}, Measurable G → (∀ x, ‖G x‖ ≤ 2 * (C * (1 + x ^ 2)⁻¹)) → ∫⁻ U, ‖wv G U‖ₑ ^ 2 = ENNReal.ofReal (4 * Real.pi) * ∫⁻ x, ‖G x‖ₑ ^ 2 := by
    intro G hG hb
    refine lintegral_wv ((ig.const_mul 2).mono' hG.aestronglyMeasurable (ae_of_all _ hb)) ?_
    rw [memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable]
    refine ⟨by fun_prop, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) ig2
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
  have d1 : ∀ n x, ‖S n x - Z x‖ ≤ 2 * (C * (1 + x ^ 2)⁻¹) := fun n x => (norm_sub_le _ _).trans (by linarith [bS n x, bZ x])
  have d2 : ∀ n x, ‖S' n x - Z' x‖ ≤ 2 * (C * (1 + x ^ 2)⁻¹) := fun n x => (norm_sub_le _ _).trans (by linarith [bS' n x, bZ' x])
  have main : ∀ n, Ed c δ Ψ n v ≤ ENNReal.ofReal (4 * Real.pi) * (∫⁻ x, ‖S n x - Z x‖ₑ ^ 2) + 4 * (ENNReal.ofReal (4 * Real.pi) * ∫⁻ x, ‖S' n x - Z' x‖ₑ ^ 2) := by
    intro n
    have q1 : ∫⁻ U, ‖wv (S n - Z) U‖ₑ ^ 2 = ENNReal.ofReal (4 * Real.pi) * ∫⁻ x, ‖S n x - Z x‖ₑ ^ 2 := l2 ((mS n).sub mZ) (d1 n)
    have q2 : ∫⁻ U, ‖wv (S' n - Z') U‖ₑ ^ 2 = ENNReal.ofReal (4 * Real.pi) * ∫⁻ x, ‖S' n x - Z' x‖ₑ ^ 2 := l2 ((mS' n).sub mZ') (d2 n)
    rw [← q1, ← q2, ← lintegral_const_mul' _ _ (by simp), ← lintegral_add_left
      ((continuous_wv ((iS n).sub iZ)).measurable.enorm.pow_const 2)]
    refine lintegral_mono fun U => ?_
    have e1 : mult (c ^ 2 - v ^ 2) (muc δ ((n : ℝ) + 1)) (sl Ψ v) U - mult (c ^ 2 - v ^ 2) (mu δ) (sl Ψ v) U = wv (S n - Z) U := (wv_sub (iS n) iZ U).symm
    have e2 : wv (S' n - Z') U = -(Complex.I * U / 2) * wv (S n - Z) U := by
      have a1 : wv (S' n - Z') U = wv (S' n) U - wv Z' U := wv_sub (iS' n) iZ' U
      have a2 : wv (S n - Z) U = wv (S n) U - wv Z U := wv_sub (iS n) iZ U
      rw [a1, a2, parts, partsZ]; ring
    rw [e1, e2, enorm_mul, mul_pow, enorm_neg, enorm_sq (Complex.I * U / 2), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    have : 4 * ‖Complex.I * (U : ℂ) / 2‖ ^ 2 = U ^ 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, div_pow, sq_abs]; norm_num; ring
    rw [this]
    calc _ ≤ ENNReal.ofReal (1 + U ^ 2) * ‖wv (S n - Z) U‖ₑ ^ 2 := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have := bra_sq U; have := one_le_bra U; nlinarith
      _ = _ := by rw [ENNReal.ofReal_add zero_le_one (sq_nonneg U), add_mul, ENNReal.ofReal_one, one_mul]
  have le1 : ∀ {G : ℝ → ℂ}, (∀ x, ‖G x‖ ≤ 2 * (C * (1 + x ^ 2)⁻¹)) → ∀ x, ‖G x‖ₑ ^ 2 ≤ ENNReal.ofReal ((2 * (C * (1 + x ^ 2)⁻¹)) ^ 2) := by
    intro G hb x; rw [enorm_sq]; exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
  have t : ∀ {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ}, (∀ n, Measurable (F n)) → Measurable G → (∀ n x, ‖F n x - G x‖ ≤ 2 * (C * (1 + x ^ 2)⁻¹)) →
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) → Tendsto (fun n => ∫⁻ x, ‖F n x - G x‖ₑ ^ 2) atTop (𝓝 0) := by
    intro F G hF hG hb hl
    have := tendsto_lintegral_of_dominated_convergence (μ := volume) (F := fun n x => ‖F n x - G x‖ₑ ^ 2) (f := fun _ => 0) (fun x => ENNReal.ofReal ((2 * (C * (1 + x ^ 2)⁻¹)) ^ 2))
      (fun n => by have := hF n; fun_prop) (fun n => ae_of_all _ (le1 (hb n))) ig2.ne (ae_of_all _ fun x => ?_)
    · simpa using this
    · have h1 : Tendsto (fun n => F n x - G x) atTop (𝓝 0) := by simpa using (hl x).sub_const (G x)
      have h2 := (ENNReal.continuous_pow 2).tendsto _ |>.comp h1.enorm
      simpa [Function.comp_def] using h2
  refine ⟨fun n => (main n).trans ?_, ?_, wS⟩
  · have a1 : ∫⁻ x, ‖S n x - Z x‖ₑ ^ 2 ≤ J := lintegral_mono (le1 (d1 n))
    have a2 : ∫⁻ x, ‖S' n x - Z' x‖ₑ ^ 2 ≤ J := lintegral_mono (le1 (d2 n))
    gcongr
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le) main
    have t1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (4 * Real.pi)) (t mS mZ d1 lS) (Or.inr ENNReal.ofReal_ne_top)
    have t2 := ENNReal.Tendsto.const_mul (a := 4) (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (4 * Real.pi)) (t mS' mZ' d2 lS') (Or.inr ENNReal.ofReal_ne_top)) (Or.inr ENNReal.ofNat_ne_top)
    simpa using t1.add t2

end HalfStrip.FreeTail.Outer
