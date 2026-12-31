/-
"The Sharp Five-Valent Gap at Common Spin One Half", Sections 4.1 and 4.3: the solution `F, G` of the
differential equations at the right end, as the generating function of the discrete solution with `d = 1`,
and its behaviour `F + i G = C t^{-i r} + O(t (1 + log (1/t)))` at `t = 0`.
-/
import SharpHalfGap.PhaseArg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries

namespace SharpHalfGap

open Finset Filter Topology

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a : ℕ → E} {B w : ℝ}

lemma summable_pow_smul (ha : ∀ n, ‖a n‖ ≤ B) (hw : |w| < 1) : Summable fun n => w ^ n • a n := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg w) hw).mul_right B)
    fun n => ?_
  rw [norm_smul, norm_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ha n) (by positivity)

lemma summable_int_smul (ha : ∀ n, ‖a n‖ ≤ B) (hw : |w| < 1) :
    Summable fun n : ℕ => (w ^ (n + 1) / ((n : ℝ) + 1)) • a n := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (ha 0)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg w) hw).mul_right B)
    fun n => ?_
  rw [norm_smul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (n : ℝ) + 1), pow_succ]
  refine mul_le_mul ?_ (ha n) (norm_nonneg _) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have h0 : 0 ≤ |w| ^ n := by positivity
  nlinarith [n.cast_nonneg (α := ℝ)]

/-- Differentiation of `∑ a_n w^(n+1)/(n+1)`. -/
lemma hasDerivAt_int (ha : ∀ n, ‖a n‖ ≤ B) (hw : |w| < 1) :
    HasDerivAt (fun x : ℝ => ∑' n : ℕ, (x ^ (n + 1) / ((n : ℝ) + 1)) • a n) (∑' n, w ^ n • a n) w := by
  obtain ⟨s, h1, h2⟩ := exists_between hw
  have hs0 : 0 < s := (abs_nonneg w).trans_lt h1
  have hB : 0 ≤ B := (norm_nonneg _).trans (ha 0)
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-s) s) (y₀ := w)
    (g := fun (n : ℕ) (x : ℝ) => (x ^ (n + 1) / ((n : ℝ) + 1)) • a n)
    (g' := fun (n : ℕ) (x : ℝ) => x ^ n • a n)
    ((summable_geometric_of_lt_one hs0.le h2).mul_right B) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => ?_) (fun n y hy => ?_) (abs_lt.1 h1) (summable_int_smul ha hw) (abs_lt.1 h1)
  · have h := ((hasDerivAt_pow (n + 1) y).div_const ((n : ℝ) + 1)).smul_const (a n)
    have e : ((n + 1 : ℕ) : ℝ) * y ^ (n + 1 - 1) / ((n : ℝ) + 1) = y ^ n := by
      push_cast; field_simp
    rwa [e] at h
  · rw [norm_smul, norm_pow, Real.norm_eq_abs]
    have := (abs_lt.2 hy).le
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) this n) (ha n) (norm_nonneg _) (by positivity)

/-- Summation by parts. -/
lemma one_sub_smul_tsum (ha : ∀ n, ‖a n‖ ≤ B) (hw : |w| < 1) :
    (1 - w) • ∑' n, w ^ n • a n = a 0 + ∑' n, w ^ (n + 1) • (a (n + 1) - a n) := by
  have h := summable_pow_smul ha hw
  have h1 : Summable fun n => w ^ (n + 1) • a (n + 1) := (summable_nat_add_iff 1).2 h
  have h2 : Summable fun n => w ^ (n + 1) • a n := by
    refine (h.const_smul w).congr fun n => ?_
    rw [smul_smul, pow_succ']
  have e : ∑' n, w ^ (n + 1) • (a (n + 1) - a n) =
      ∑' n, w ^ (n + 1) • a (n + 1) - ∑' n, w ^ (n + 1) • a n := by
    rw [← h1.tsum_sub h2]; exact tsum_congr fun n => smul_sub _ _ _
  have e2 : w • ∑' n, w ^ n • a n = ∑' n, w ^ (n + 1) • a n := by
    rw [← h.tsum_const_smul]; exact tsum_congr fun n => by rw [smul_smul, pow_succ']
  rw [e, sub_smul, one_smul, e2, h.tsum_eq_zero_add, pow_zero, one_smul]
  abel

omit [CompleteSpace E] in
lemma norm_tsum_pow_le (ha : ∀ n, ‖a n‖ ≤ B) (h0 : 0 ≤ w) (hw : w < 1) :
    ‖∑' n, w ^ n • a n‖ ≤ B / (1 - w) := by
  have h := ((hasSum_geometric_of_lt_one h0 hw).mul_right B)
  rw [div_eq_inv_mul]
  refine tsum_of_norm_bounded h fun n => ?_
  rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (ha n) (by positivity)

end Series

/-! ### The functions -/

noncomputable def zI1 (r : ℝ) : ℕ → ℝ := sZ rI (mI 1) r
noncomputable def yI1 (r : ℝ) : ℕ → ℝ := sY rI (mI 1) r

lemma yI1_succ (r : ℝ) (n : ℕ) : yI1 r (n + 1) - yI1 r n = 1 / ((n : ℝ) + 1) * (r * zI1 r n) := by
  unfold yI1 zI1; rw [sY_succ, rI]; ring

lemma zI1_succ (r : ℝ) (n : ℕ) : zI1 r (n + 1) - zI1 r n = 1 / ((n : ℝ) + 1) * (-(r * yI1 r (n + 1))) := by
  unfold yI1 zI1; rw [sZ_succ, mI, ite_eq_left rfl]; ring

/-- `F(t)`. -/
noncomputable def fF (r t : ℝ) : ℝ := t * ∑' n, (1 - t) ^ n • zI1 r n

/-- `G(t)`. -/
noncomputable def gG (r t : ℝ) : ℝ := t * ∑' n, (1 - t) ^ n • yI1 r n

/-- `t^{-i r}`. -/
noncomputable def tp (r t : ℝ) : ℂ := Complex.exp ((-(r * Real.log t) : ℝ) * Complex.I)

variable {r t : ℝ}

lemma zy_bounded (hr : 0 ≤ r) : ∃ B, 1 ≤ B ∧ (∀ n, ‖zI1 r n‖ ≤ B) ∧ ∀ n, ‖yI1 r n‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := vI_bounds hr
  exact ⟨B, hB, fun n => (abs_le_cv _ _).1.trans (h 1 r hr le_rfl n).1,
    fun n => (abs_le_cv _ _).2.trans (h 1 r hr le_rfl n).1⟩

lemma abs_one_sub_lt (h0 : 0 < t) (h2 : t < 2) : |1 - t| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩

lemma fF_eq (hr : 0 ≤ r) (h0 : 0 < t) (h2 : t < 2) :
    fF r t = 1 + ∑' n : ℕ, ((1 - t) ^ (n + 1) / ((n : ℝ) + 1)) • (-(r * yI1 r (n + 1))) := by
  obtain ⟨B, -, hz, -⟩ := zy_bounded hr
  have h := one_sub_smul_tsum hz (abs_one_sub_lt h0 h2)
  rw [sub_sub_cancel, smul_eq_mul] at h
  rw [fF, h]
  congr 1
  refine tsum_congr fun n => ?_
  rw [zI1_succ, smul_eq_mul, smul_eq_mul]; ring

lemma gG_eq (hr : 0 ≤ r) (h0 : 0 < t) (h2 : t < 2) :
    gG r t = ∑' n : ℕ, ((1 - t) ^ (n + 1) / ((n : ℝ) + 1)) • (r * zI1 r n) := by
  obtain ⟨B, -, -, hy⟩ := zy_bounded hr
  have h := one_sub_smul_tsum hy (abs_one_sub_lt h0 h2)
  rw [sub_sub_cancel, smul_eq_mul] at h
  rw [gG, h, show yI1 r 0 = 0 from rfl, zero_add]
  refine tsum_congr fun n => ?_
  rw [yI1_succ, smul_eq_mul, smul_eq_mul]; ring

/-- The series of `G / (t (1 - t))`. -/
lemma gG_div (hr : 0 ≤ r) (h0 : 0 < t) (h2 : t < 2) :
    gG r t = t * (1 - t) * ∑' n, (1 - t) ^ n • yI1 r (n + 1) := by
  obtain ⟨B, -, -, hy⟩ := zy_bounded hr
  have hs := summable_pow_smul hy (abs_one_sub_lt h0 h2)
  rw [gG, hs.tsum_eq_zero_add, show yI1 r 0 = 0 from rfl, smul_zero, zero_add, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul, smul_eq_mul]; ring

lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
  simpa using (hasDerivAt_id t).const_sub 1

lemma fF_deriv' (hr : 0 ≤ r) (h0 : 0 < t) (h2 : t < 2) :
    HasDerivAt (fF r) (r * ∑' n, (1 - t) ^ n • yI1 r (n + 1)) t := by
  obtain ⟨B, -, -, hy⟩ := zy_bounded hr
  have hb : ∀ n, ‖-(r * yI1 r (n + 1))‖ ≤ r * B := fun n => by
    rw [norm_neg, norm_mul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hy _) hr
  have h1 := (HasDerivAt.scomp t (hasDerivAt_int hb (abs_one_sub_lt h0 h2)) (hasDerivAt_one_sub t)).const_add 1
  have h3 : HasDerivAt (fF r) ((-1 : ℝ) • ∑' n, (1 - t) ^ n • (-(r * yI1 r (n + 1)))) t := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 h2] with x hx
    exact fF_eq hr hx.1 hx.2
  convert h3 using 1
  rw [← tsum_mul_left, smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul, smul_eq_mul]; ring

/-- `F' = r G / (t (1 - t))`. -/
lemma fF_deriv (hr : 0 ≤ r) (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fF r) (r * gG r t / (t * (1 - t))) t := by
  convert fF_deriv' hr h0 (h1.trans one_lt_two) using 1
  have : 1 - t ≠ 0 := by linarith
  rw [gG_div hr h0 (h1.trans one_lt_two)]; field_simp

/-- `G' = -r F / t`. -/
lemma gG_deriv (hr : 0 ≤ r) (h0 : 0 < t) (h2 : t < 2) :
    HasDerivAt (gG r) (-(r * fF r t / t)) t := by
  obtain ⟨B, -, hz, -⟩ := zy_bounded hr
  have hb : ∀ n, ‖r * zI1 r n‖ ≤ r * B := fun n => by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hz _) hr
  have h1 := HasDerivAt.scomp t (hasDerivAt_int hb (abs_one_sub_lt h0 h2)) (hasDerivAt_one_sub t)
  have h3 : HasDerivAt (gG r) ((-1 : ℝ) • ∑' n, (1 - t) ^ n • (r * zI1 r n)) t := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 h2] with x hx
    exact gG_eq hr hx.1 hx.2
  convert h3 using 1
  have e : r * fF r t / t = r * ∑' n, (1 - t) ^ n • zI1 r n := by rw [fF]; field_simp
  rw [e, ← tsum_mul_left, smul_eq_mul, neg_one_mul]
  congr 1
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul, smul_eq_mul]; ring

/-! ### The binomial series -/

lemma tp_eq {K : ℝ} (hP : ∀ n, ‖pP r n‖ ≤ K) (h0 : 0 < t) (h1 : t ≤ 1) :
    t • ∑' n, (1 - t) ^ n • pP r n = tp r t := by
  have hb : ∀ n, ‖((r : ℂ) * Complex.I) * pP r n‖ ≤ |r| * K := fun n => by
    rw [norm_mul]
    have : ‖(r : ℂ) * Complex.I‖ = |r| := by simp
    rw [this]; exact mul_le_mul_of_nonneg_left (hP n) (abs_nonneg r)
  have hk : ∀ x ∈ Set.Ioo (0 : ℝ) 2, x • ∑' n, (1 - x) ^ n • pP r n =
      1 + ∑' n : ℕ, ((1 - x) ^ (n + 1) / ((n : ℝ) + 1)) • (((r : ℂ) * Complex.I) * pP r n) := fun x hx => by
    have h := one_sub_smul_tsum hP (abs_one_sub_lt hx.1 hx.2)
    rw [sub_sub_cancel] at h
    rw [h, show pP r 0 = 1 by simp [pP]]
    congr 1
    refine tsum_congr fun n => ?_
    rw [pP_succ, Complex.real_smul, Complex.real_smul]; push_cast; ring
  set k : ℝ → ℂ := fun x => x • ∑' n, (1 - x) ^ n • pP r n with hkd
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt k (-(((r : ℂ) * Complex.I) * k x / x)) x := fun x hx => by
    have h1 := (HasDerivAt.scomp x (hasDerivAt_int hb (abs_one_sub_lt hx.1 hx.2))
      (hasDerivAt_one_sub x)).const_add 1
    have h3 : HasDerivAt k ((-1 : ℝ) • ∑' n, (1 - x) ^ n • (((r : ℂ) * Complex.I) * pP r n)) x := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hk y hy
    convert h3 using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    have e : ((r : ℂ) * Complex.I) * k x / x = ((r : ℂ) * Complex.I) * ∑' n, (1 - x) ^ n • pP r n := by
      rw [hkd]; dsimp only; rw [Complex.real_smul]; field_simp
    rw [e, ← tsum_mul_left, neg_one_smul]
    congr 1
    refine tsum_congr fun n => ?_
    rw [Complex.real_smul, Complex.real_smul]; ring
  have hq : ∀ x ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt (fun x => k x / tp r x) 0 x := fun x hx => by
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    have h1 : HasDerivAt (fun x => tp r x) (tp r x * ((-(r * x⁻¹) : ℝ) * Complex.I)) x := by
      have h2 := (((Real.hasDerivAt_log hx.1.ne').const_mul r).neg).ofReal_comp.mul_const Complex.I
      exact h2.cexp
    have hne : tp r x ≠ 0 := Complex.exp_ne_zero _
    convert (hd x hx).div h1 hne using 1
    push_cast; field_simp; ring
  have hc : k t / tp r t = k 1 / tp r 1 := by
    have h := (convex_Ioo (0 : ℝ) 2).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun x => k x / tp r x)
      (fun x hx => (hq x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hx]
        have := (hq x hx).hasFDerivAt.fderiv
        rw [this]; ext; simp) (x := t) (y := 1) ⟨h0, by linarith⟩ ⟨one_pos, one_lt_two⟩
    exact h
  have h11 : k 1 = 1 := by
    refine (hk 1 ⟨one_pos, one_lt_two⟩).trans ?_; simp
  have h12 : tp r 1 = 1 := by simp [tp]
  rw [h11, h12, div_one, div_eq_one_iff_eq (show tp r t ≠ 0 from Complex.exp_ne_zero _)] at hc
  exact hc

/-! ### The asymptotics at zero -/

lemma log_series_le (h0 : 0 < t) (h1 : t ≤ 1) :
    ∑' n : ℕ, (1 - t) ^ n * (1 / ((n : ℝ) + 1)) ≤ 1 - Real.log t ∧
      Summable fun n : ℕ => (1 - t) ^ n * (1 / ((n : ℝ) + 1)) := by
  have hw : |1 - t| < 1 := abs_one_sub_lt h0 (by linarith)
  have hs : Summable fun n : ℕ => (1 - t) ^ n * (1 / ((n : ℝ) + 1)) :=
    summable_pow_smul (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) (B := 1) (fun n => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact one_div_succ_le n) hw
  refine ⟨?_, hs⟩
  have hl := Real.hasSum_pow_div_log_of_abs_lt_one hw
  rw [sub_sub_cancel] at hl
  rw [hs.tsum_eq_zero_add, show 1 - Real.log t = 1 + -Real.log t by ring, ← hl.tsum_eq]
  refine add_le_add (by simp) (((summable_nat_add_iff 1).2 hs).tsum_le_tsum (fun n => ?_) hl.summable)
  rw [div_eq_mul_one_div ((1 - t) ^ (n + 1))]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.2 h1) _)
  exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)

lemma norm_tp (r t : ℝ) : ‖tp r t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- `F + i G` is the generating function of the complex sequence. -/
lemma cv_fF (hr : 0 ≤ r) (h0 : 0 < t) (h2 : t < 2) :
    cv (fF r t) (gG r t) = t • ∑' n, (1 - t) ^ n • vI 1 r n := by
  obtain ⟨B, -, h⟩ := vI_bounds hr
  have hs := summable_pow_smul (fun n => (h 1 r hr le_rfl n).1) (abs_one_sub_lt h0 h2)
  apply Complex.ext
  · rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.re_tsum hs]
    simp only [Complex.real_smul, Complex.re_ofReal_mul]; rfl
  · rw [Complex.real_smul, Complex.im_ofReal_mul, Complex.im_tsum hs]
    simp only [Complex.real_smul, Complex.im_ofReal_mul]; rfl

/-- **The solution at the right end**, with constants uniform for `r ≤ W`. -/
theorem right_solution {W : ℝ} (hW : 0 ≤ W) : ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → r ≤ W →
    ∃ C : ℂ, ‖C‖ ≤ K ∧ 1 ≤ K * ‖C‖ ∧ (∀ n, ‖vI 1 r n - C * pP r n‖ ≤ K / ((n : ℝ) + 1)) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → |fF r t| ≤ K ∧ |gG r t| ≤ K * (1 - t) ∧ |fF r t - 1| ≤ K * (1 - t) ∧
        ‖cv (fF r t) (gG r t) - C * tp r t‖ ≤ K * (t * (1 - Real.log t)) := by
  obtain ⟨B, hB, hv⟩ := vI_bounds hW
  obtain ⟨K1, hK1, h1⟩ := vI_asymp hW
  obtain ⟨K2, hK2, h2⟩ := pP_asymp hW
  obtain ⟨L, hL⟩ : ∃ L, L = K1 + K1 * K2 := ⟨_, rfl⟩
  have hK10 : 0 < K1 := by linarith
  have hK20 : 0 < K2 := by linarith
  have hB0 : 0 < B := by linarith
  have hL0 : 0 < L := by rw [hL]; positivity
  refine ⟨L + 2 * (1 + B) * (1 + W), ?_, fun r hr hrW => ?_⟩
  · have : 0 < K1 * K2 := by positivity
    have : 0 ≤ 2 * (1 + B) * (1 + W) := by positivity
    linarith
  have hx : 0 ≤ 2 * (1 + B) * (1 + W) := by positivity
  obtain ⟨c, c1, c2, c3⟩ := h1 1 r hr hrW
  obtain ⟨p1, b, b1, b2, -, b3⟩ := h2 r hr hrW
  set u := (b : ℂ) * Complex.exp ((sS r : ℝ) * Complex.I) with hu
  have hun : ‖u‖ = b := by
    rw [hu, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have hu0 : u ≠ 0 := by rw [← norm_pos_iff, hun]; linarith
  have hC : ‖c / u‖ ≤ K1 := by
    rw [norm_div, hun, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg c]
  have hCP : ∀ n, ‖vI 1 r n - c / u * pP r n‖ ≤ L / ((n : ℝ) + 1) := fun n => by
    have e : vI 1 r n - c / u * pP r n = (vI 1 r n - c * eH r n) - c / u * (pP r n - u * eH r n) := by
      field_simp; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hL, add_div]
    refine add_le_add (c3 n) ?_
    rw [mul_div_assoc]
    exact mul_le_mul hC (b3 n) (norm_nonneg _) hK10.le
  refine ⟨c / u, hC.trans ?_, ?_, fun n => (hCP n).trans ?_, fun t h0 h1 => ?_⟩
  · rw [hL]; have : 0 < K1 * K2 := by positivity
    linarith
  · have h3 : 1 ≤ L * ‖c / u‖ := by
      rw [norm_div, hun, mul_div_assoc', le_div_iff₀ (by linarith), one_mul, hL]
      have := mul_le_mul_of_nonneg_left c2 hK20.le
      have := mul_nonneg hK10.le (norm_nonneg c)
      linarith
    have := mul_nonneg hx (norm_nonneg (c / u))
    linarith
  · gcongr; linarith
  have hB' : ∀ n, ‖vI 1 r n‖ ≤ B := fun n => (hv 1 r hr hrW n).1
  have hy : ∀ n, ‖yI1 r (n + 1)‖ ≤ B := fun n => (abs_le_cv _ _).2.trans (hB' (n + 1))
  have ht2 : t < 2 := by linarith
  have hw0 : 0 ≤ 1 - t := by linarith
  have hw1 : 1 - t < 1 := by linarith
  have hBK : B ≤ 2 * (1 + B) * (1 + W) := by nlinarith
  have f1 : |fF r t| ≤ B := by
    have h3 : ‖cv (fF r t) (gG r t)‖ ≤ B := by
      rw [cv_fF hr h0 ht2, norm_smul, Real.norm_eq_abs, abs_of_pos h0]
      have := norm_tsum_pow_le hB' hw0 hw1
      rw [sub_sub_cancel] at this
      calc _ ≤ t * (B / t) := by gcongr
        _ = B := by field_simp
    exact (abs_le_cv _ _).1.trans h3
  have hyt := norm_tsum_pow_le hy hw0 hw1
  rw [sub_sub_cancel, Real.norm_eq_abs] at hyt
  refine ⟨f1.trans (by linarith), ?_, ?_, ?_⟩
  · rw [gG_div hr h0 ht2, abs_mul, abs_of_nonneg (mul_nonneg h0.le hw0)]
    calc _ ≤ t * (1 - t) * (B / t) := by gcongr
      _ = B * (1 - t) := by field_simp
      _ ≤ _ := by gcongr; linarith
  · have hgoal : |fF r t - 1| ≤ 2 * (1 + B) * (1 + W) * (1 - t) := by
      rcases le_total t (1 / 2) with h | h
      · have h3 : |fF r t - 1| ≤ 1 + B := by
          have := abs_sub (fF r t) 1; rw [abs_one] at this; linarith
        have h4 : 1 + B ≤ 2 * (1 + B) * (1 - t) := by nlinarith
        have h5 : 0 ≤ 2 * (1 + B) * (1 - t) := by positivity
        nlinarith [mul_nonneg h5 hW]
      · have h3 : fF r t - 1 = -(r * (1 - t)) * ∑' n : ℕ, (1 - t) ^ n • (1 / ((n : ℝ) + 1) * yI1 r (n + 1)) := by
          rw [fF_eq hr h0 ht2, add_sub_cancel_left, ← tsum_mul_left]
          refine tsum_congr fun n => ?_
          rw [smul_eq_mul, smul_eq_mul]; ring
        have h4 := norm_tsum_pow_le (a := fun n : ℕ => 1 / ((n : ℝ) + 1) * yI1 r (n + 1)) (B := B)
          (fun n => by
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            exact (mul_le_of_le_one_left (norm_nonneg _) (one_div_succ_le n)).trans (hy n)) hw0 hw1
        rw [sub_sub_cancel, Real.norm_eq_abs] at h4
        have h5 : B / t ≤ 2 * B := by rw [div_le_iff₀ h0]; nlinarith
        rw [h3, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hr hw0)]
        calc _ ≤ W * (1 - t) * (2 * B) := by gcongr; exact h4.trans h5
          _ ≤ _ := by nlinarith [mul_nonneg hW hw0, mul_nonneg hB0.le hw0]
    refine hgoal.trans ?_; gcongr; linarith
  · obtain ⟨l1, l2⟩ := log_series_le h0 h1
    have hP : ∀ n, ‖pP r n‖ ≤ K2 := fun n => (p1 n).2
    have s1 := summable_pow_smul hB' (abs_one_sub_lt h0 ht2)
    have s2 := summable_pow_smul hP (abs_one_sub_lt h0 ht2)
    have e : cv (fF r t) (gG r t) - c / u * tp r t =
        t • ∑' n, (1 - t) ^ n • (vI 1 r n - c / u * pP r n) := by
      rw [cv_fF hr h0 ht2, ← tp_eq hP h0 h1, mul_smul_comm, ← smul_sub, ← tsum_mul_left,
        ← s1.tsum_sub (s2.mul_left _)]
      congr 1
      refine tsum_congr fun n => ?_
      rw [smul_sub, mul_smul_comm]
    have h3 : ‖∑' n, (1 - t) ^ n • (vI 1 r n - c / u * pP r n)‖ ≤ L * (1 - Real.log t) := by
      refine (tsum_of_norm_bounded (l2.mul_left L).hasSum fun n => ?_).trans ?_
      · rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hw0]
        calc _ ≤ (1 - t) ^ n * (L / ((n : ℝ) + 1)) := by gcongr; exact hCP n
          _ = _ := by ring
      · rw [tsum_mul_left]; gcongr
    have h4 : 0 ≤ t * (1 - Real.log t) := mul_nonneg h0.le (by have := Real.log_nonpos h0.le h1; linarith)
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    calc _ ≤ t * (L * (1 - Real.log t)) := by gcongr
      _ = L * (t * (1 - Real.log t)) := by ring
      _ ≤ _ := by gcongr; linarith

end SharpHalfGap
