/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the function `x(ζ; y, t) = e^{iθ} (ζ f_{-κ}) (f_κ)‾` and all its derivatives in `y` and `t`, for complex energies
`ζ`: finite sums of products of series. Bounds, uniform for large `y`. The same formulas with the potential zero give the free wave.
-/
import ZeroWaves.WaveProd

namespace ZeroWaves.H

open Finset Complex PhaseRule.Connection ZeroWaves.Coeff ZeroWaves.Series ZeroWaves.Prod

/-- The weighted coefficients. -/
noncomputable def lv (z : ℂ) (e : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => e
  | i + 1 => wt z (lv z e i)

theorem lv_zero (z : ℂ) (e : ℕ → ℂ) (i : ℕ) : lv z e i 0 = (z / 2) ^ i * e 0 := by
  induction i with
  | zero => simp [lv]
  | succ i ih => rw [lv, wt, ih, pow_succ]; push_cast; ring

theorem lv_bound (i : ℕ) : ∀ {K K' : ℝ}, 0 < K → K < K' → ∃ D, 0 ≤ D ∧ ∀ (z : ℂ) (e : ℕ → ℂ) (C : ℝ), 0 ≤ C → (∀ j, ‖e j‖ ≤ C * K ^ j) →
    ∀ j, ‖lv z e i j‖ ≤ D * (1 + ‖z‖) ^ i * C * K' ^ j := by
  induction i with
  | zero =>
    intro K K' hK h
    exact ⟨1, zero_le_one, fun z e C hC hb j => (hb j).trans (by rw [pow_zero, one_mul, one_mul]; gcongr)⟩
  | succ i ih =>
    intro K K' hK h
    obtain ⟨L, h1, h2⟩ := exists_between h
    obtain ⟨D, hD, h3⟩ := ih hK h1
    obtain ⟨D', hD', h4⟩ := wt_bound (hK.trans h1) h2
    refine ⟨D' * D, by positivity, fun z e C hC hb j => ?_⟩
    exact (h4 z (lv z e i) (D * (1 + ‖z‖) ^ i * C) (by positivity) (h3 z e C hC hb) j).trans (le_of_eq (by ring))

theorem lv_diff {Ω : Set ℂ} {z : ℂ → ℂ} {e : ℂ → ℕ → ℂ} (hz : Differentiable ℂ z) (he : ∀ j, DifferentiableOn ℂ (fun ζ => e ζ j) Ω) (i j : ℕ) :
    DifferentiableOn ℂ (fun ζ => lv (z ζ) (e ζ) i j) Ω := by
  induction i with
  | zero => exact he j
  | succ i ih => exact ((hz.differentiableOn.div_const 2).add_const _).mul ih

/-- `a` grows at most like some smaller power. -/
def Gb (a : ℕ → ℂ) (K : ℝ) : Prop := ∃ K₀, 0 < K₀ ∧ K₀ < K ∧ ∃ M, 0 ≤ M ∧ ∀ j, ‖a j‖ ≤ M * K₀ ^ j

/-- The radial interval of a series. -/
def Ok (a : ℕ → ℂ) (y : ℝ) : Prop := ∃ K, 0 < K ∧ Gb a K ∧ Real.exp (-y) * K < 1

theorem Ok.mono {a : ℕ → ℂ} {y y' : ℝ} (h : Ok a y) (hy : y ≤ y') : Ok a y' := by
  obtain ⟨K, h1, h2, h3⟩ := h
  exact ⟨K, h1, h2, lt_of_le_of_lt (by gcongr) h3⟩

theorem ok_zero (y : ℝ) : Ok 0 y :=
  ⟨Real.exp y / 2, by positivity, ⟨Real.exp y / 4, by positivity, by linarith [Real.exp_pos y], 0, le_rfl, fun j => by simp⟩, by
    rw [mul_div_assoc', ← Real.exp_add]; norm_num⟩

theorem ok_open {a : ℕ → ℂ} {y : ℝ} (h : Ok a y) : ∃ y' < y, Ok a y' := by
  obtain ⟨K, h1, h2, h3⟩ := h
  have hc : ContinuousAt (fun y => Real.exp (-y) * K) y := by fun_prop
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_lt_const h3)
  exact ⟨y - ε / 2, by linarith, K, h1, h2, h4 (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)⟩

variable (a : ℕ → ℂ) (R : ℕ) (Θ : ℂ → ℂ)

/-- One product of the family. -/
noncomputable def T1 (i j : ℕ) (ζ : ℂ) (y t : ℝ) : ℂ := exp (I * Θ ζ) * TT R ζ (lv (zm R ζ) (ee a R ζ) i) (lv (zp R ζ) (cc a (zp R ζ)) j) y t

/-- Finite sums. -/
noncomputable def HH (l : List (ℂ × ℕ × ℕ)) (ζ : ℂ) (y t : ℝ) : ℂ := (l.map fun q => q.1 * T1 a R Θ q.2.1 q.2.2 ζ y t).sum

/-- The derivatives of the sums, as sums. -/
noncomputable def Dy (l : List (ℂ × ℕ × ℕ)) : List (ℂ × ℕ × ℕ) := l.flatMap fun q => [(-q.1, q.2.1 + 1, q.2.2), (-q.1, q.2.1, q.2.2 + 1)]
noncomputable def Dt (l : List (ℂ × ℕ × ℕ)) : List (ℂ × ℕ × ℕ) := l.flatMap fun q => [(-I * q.1, q.2.1 + 1, q.2.2), (I * q.1, q.2.1, q.2.2 + 1)]

theorem HH_cons (q : ℂ × ℕ × ℕ) (l : List (ℂ × ℕ × ℕ)) (ζ : ℂ) (y t : ℝ) : HH a R Θ (q :: l) ζ y t = q.1 * T1 a R Θ q.2.1 q.2.2 ζ y t + HH a R Θ l ζ y t := by
  simp [HH]

variable {a R Θ} (hR : 0 < R)
include hR

/-- The bounds of all coefficients near a real energy. -/
theorem coeffs {K : ℝ} (hK : Gb a K) (i : ℕ) (σ₀ : ℝ) : ∃ A, 0 ≤ A ∧ ∀ ζ ∈ Metric.ball (σ₀ : ℂ) (1 / 4),
    (∀ j, ‖lv (zm R ζ) (ee a R ζ) i j‖ ≤ A * K ^ j) ∧ ∀ j, ‖lv (zp R ζ) (cc a (zp R ζ)) i j‖ ≤ A * K ^ j := by
  obtain ⟨K₀, h0, h1, M, hM, h2⟩ := hK
  obtain ⟨D, hD, h3⟩ := lv_bound i h0 h1
  obtain ⟨C, hC, h4⟩ := ee_bound hR h0 hM h2
  obtain ⟨C', hC', h5⟩ := cc_bound hR h0 hM h2
  have hK' := h0.trans h1
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set Z : ℝ := |σ₀| + 1 with hZ
  have hZ0 : 0 ≤ Z := by positivity
  refine ⟨D * (1 + (R + Z)) ^ i * (C * (1 + Z) + C'), by positivity, fun ζ hζ => ?_⟩
  have b1 : ‖ζ‖ ≤ Z := by
    have := norm_sub_norm_le ζ σ₀
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    rw [norm_real, Real.norm_eq_abs] at this
    linarith
  have b2 : |ζ.im| ≤ 1 / 4 := by
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    have := (abs_im_le_norm (ζ - σ₀)).trans hζ.le
    simpa using this
  have b3 : ‖ζ / R * I‖ ≤ Z := by
    rw [norm_mul, norm_I, mul_one, norm_div, norm_natCast]
    exact (div_le_self (norm_nonneg _) hR').trans b1
  have b4 : ‖(R / 2 : ℂ)‖ ≤ R := by
    rw [norm_div, norm_natCast]; simp only [RCLike.norm_ofNat]; linarith
  have b5 : ‖zm R ζ‖ ≤ R + Z := by rw [zm, norm_neg]; exact (norm_add_le _ _).trans (add_le_add b4 b3)
  have b6 : ‖zp R ζ‖ ≤ R + Z := (norm_sub_le _ _).trans (add_le_add b4 b3)
  constructor <;> intro j
  · refine (h3 (zm R ζ) (ee a R ζ) (C * (1 + ‖ζ‖)) (by positivity) (h4 ζ b2) j).trans ?_
    gcongr
    exact (by gcongr : C * (1 + ‖ζ‖) ≤ C * (1 + Z)).trans (le_add_of_nonneg_right hC')
  · refine (h3 (zp R ζ) (cc a (zp R ζ)) C' hC' (h5 ζ b2) j).trans ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)

theorem conv_lv {y : ℝ} (hy : Ok a y) {ζ : ℂ} (hζ : ζ ∈ St) : ∃ S, Real.exp (-y) < S ∧ (∀ i, Conv (lv (zm R ζ) (ee a R ζ) i) S) ∧ ∀ i, Conv (lv (zp R ζ) (cc a (zp R ζ)) i) S := by
  obtain ⟨K, h1, ⟨K₀, h0, h2, M, hM, h3⟩, h4⟩ := hy
  obtain ⟨C, hC, h5⟩ := ee_bound (R := R) hR h0 hM h3
  obtain ⟨C', hC', h6⟩ := cc_bound hR h0 hM h3
  refine ⟨K⁻¹, by rwa [← one_div, lt_div_iff₀ h1], fun i => ?_, fun i => ?_⟩
  all_goals obtain ⟨D, hD, h7⟩ := lv_bound i h0 h2
  · exact conv_of_bound h1 (h7 _ _ _ (by positivity) (h5 ζ (le_of_lt hζ)))
  · exact conv_of_bound h1 (h7 _ _ _ hC' (h6 ζ (le_of_lt hζ)))

theorem T1_y {y : ℝ} (hy : Ok a y) {ζ : ℂ} (hζ : ζ ∈ St) (i j : ℕ) (t : ℝ) :
    HasDerivAt (fun y => T1 a R Θ i j ζ y t) (-(T1 a R Θ (i + 1) j ζ y t + T1 a R Θ i (j + 1) ζ y t)) y := by
  obtain ⟨S, h1, h2, h3⟩ := conv_lv hR hy hζ
  refine ((TT_y (h2 i) (h3 j) h1 t).const_mul (exp (I * Θ ζ))).congr_deriv ?_
  simp only [T1, lv]; ring

theorem T1_t {y : ℝ} (hy : Ok a y) {ζ : ℂ} (hζ : ζ ∈ St) (i j : ℕ) (t : ℝ) :
    HasDerivAt (fun t => T1 a R Θ i j ζ y t) (-I * (T1 a R Θ (i + 1) j ζ y t - T1 a R Θ i (j + 1) ζ y t)) t := by
  obtain ⟨S, h1, h2, h3⟩ := conv_lv hR hy hζ
  refine ((TT_t (h2 i) (h3 j) h1 t).const_mul (exp (I * Θ ζ))).congr_deriv ?_
  simp only [T1, lv]; ring

theorem HH_y {y : ℝ} (hy : Ok a y) {ζ : ℂ} (hζ : ζ ∈ St) (l : List (ℂ × ℕ × ℕ)) (t : ℝ) :
    HasDerivAt (fun y => HH a R Θ l ζ y t) (HH a R Θ (Dy l) ζ y t) y := by
  induction l with
  | nil => simpa [HH, Dy] using hasDerivAt_const y (0 : ℂ)
  | cons q l ih =>
    simp only [HH_cons]
    refine (((T1_y hR hy hζ q.2.1 q.2.2 t).const_mul q.1).add ih).congr_deriv ?_
    change _ = HH a R Θ ((-q.1, q.2.1 + 1, q.2.2) :: (-q.1, q.2.1, q.2.2 + 1) :: Dy l) ζ y t
    rw [HH_cons, HH_cons]; ring

theorem HH_t {y : ℝ} (hy : Ok a y) {ζ : ℂ} (hζ : ζ ∈ St) (l : List (ℂ × ℕ × ℕ)) (t : ℝ) :
    HasDerivAt (fun t => HH a R Θ l ζ y t) (HH a R Θ (Dt l) ζ y t) t := by
  induction l with
  | nil => simpa [HH, Dt] using hasDerivAt_const t (0 : ℂ)
  | cons q l ih =>
    simp only [HH_cons]
    refine (((T1_t hR hy hζ q.2.1 q.2.2 t).const_mul q.1).add ih).congr_deriv ?_
    change _ = HH a R Θ ((-I * q.1, q.2.1 + 1, q.2.2) :: (I * q.1, q.2.1, q.2.2 + 1) :: Dt l) ζ y t
    rw [HH_cons, HH_cons]; ring

/-- Holomorphy in the energy. -/
theorem HH_diff {y : ℝ} (hy : Ok a y) {σ₀ δ : ℝ} (hδ : δ ≤ 1 / 4) (hΘ : DifferentiableOn ℂ Θ (Metric.ball σ₀ δ)) (l : List (ℂ × ℕ × ℕ)) (t : ℝ) :
    DifferentiableOn ℂ (fun ζ => HH a R Θ l ζ y t) (Metric.ball σ₀ δ) := by
  have hs : Metric.ball (σ₀ : ℂ) (1 / 4) ⊆ St := fun ζ hζ => by
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    have := (abs_im_le_norm (ζ - σ₀)).trans_lt hζ
    simpa [St] using this
  have hs' := Metric.ball_subset_ball (x := (σ₀ : ℂ)) hδ
  obtain ⟨K, h1, h2, h3⟩ := hy
  induction l with
  | nil => simp only [HH, List.map_nil, List.sum_nil]; exact differentiableOn_const _
  | cons q l ih =>
    simp only [HH_cons]
    refine DifferentiableOn.add (DifferentiableOn.const_mul ?_ _) ih
    refine DifferentiableOn.mul ((hΘ.const_mul I).cexp) ?_
    obtain ⟨A, hA, h4⟩ := coeffs hR h2 q.2.1 σ₀
    obtain ⟨A', hA', h5⟩ := coeffs hR h2 q.2.2 σ₀
    exact (fn_param Metric.isOpen_ball (diff_zm R).differentiableOn (fun j => lv_diff (diff_zm R) (fun j => (ee_diff hR j).mono (hs'.trans hs)) _ j)
      (fun ζ hζ j => (h4 ζ (hs' hζ)).1 j) h1 (by rwa [norm_exp_pt])).mul
      (fn_param Metric.isOpen_ball (diff_zp R).differentiableOn (fun j => lv_diff (diff_zp R) (fun j => (cc_diff hR j).mono (hs'.trans hs)) _ j)
      (fun ζ hζ j => (h5 ζ (hs' hζ)).2 j) h1 (by rwa [norm_exp_pc]))

/-- The bounds, and the difference to the free wave. -/
theorem HH_bound {y₁ : ℝ} (hy : Ok a y₁) {σ₀ δ B : ℝ} (hδ : δ ≤ 1 / 4) (hΘ : ∀ ζ ∈ Metric.ball (σ₀ : ℂ) δ, ‖Θ ζ‖ ≤ B) (l : List (ℂ × ℕ × ℕ)) :
    ∃ M, 0 ≤ M ∧ ∀ y, y₁ ≤ y → ∀ t, ∀ ζ ∈ Metric.ball (σ₀ : ℂ) δ, ‖HH a R Θ l ζ y t‖ ≤ M * Real.exp (|y| / 4) ∧
      ‖HH a R Θ l ζ y t - HH 0 R Θ l ζ y t‖ ≤ M * Real.exp (|y| / 4) * Real.exp (-y) := by
  obtain ⟨K, h1, ⟨K₀, h0, h01, M, hM, h2⟩, h3⟩ := hy
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have g0 : Gb 0 K := ⟨K₀, h0, h01, M, hM, fun j => by simp only [Pi.zero_apply, norm_zero]; positivity⟩
  have g1 : Gb a K := ⟨K₀, h0, h01, M, hM, h2⟩
  induction l with
  | nil => exact ⟨0, le_rfl, fun y _ t ζ _ => by simp [HH]⟩
  | cons q l ih =>
    obtain ⟨M', hM', h4⟩ := ih
    obtain ⟨D, hD, h5⟩ := TT_bound h1 h3
    obtain ⟨A, hA, h6⟩ := coeffs hR g1 q.2.1 σ₀
    obtain ⟨A', hA', h7⟩ := coeffs hR g1 q.2.2 σ₀
    obtain ⟨F, hF, h8⟩ := coeffs hR g0 q.2.1 σ₀
    obtain ⟨F', hF', h9⟩ := coeffs hR g0 q.2.2 σ₀
    refine ⟨‖q.1‖ * (Real.exp B * (D * A * A' + D * F * F')) + M', by positivity, fun y hy t ζ hζ => ?_⟩
    have hζ' := Metric.ball_subset_ball hδ hζ
    have hy' : Real.exp (-y) * K ≤ Real.exp (-y₁) * K := by gcongr
    obtain ⟨c1, c2⟩ := h5 R ζ _ _ A A' y t hA hA' (h6 ζ hζ').1 (h7 ζ hζ').2 hy'
    obtain ⟨c3, c4⟩ := h5 R ζ _ _ F F' y t hF hF' (h8 ζ hζ').1 (h9 ζ hζ').2 hy'
    obtain ⟨c5, c6⟩ := h4 y hy t ζ hζ
    rw [lv_zero, lv_zero, ee_zero, cc_zero] at c2 c4
    have e1 : ‖exp (I * Θ ζ)‖ ≤ Real.exp B := by
      refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, norm_I, one_mul]; exact hΘ ζ hζ
    have e2 : Real.exp (-(ζ.im * y / R)) ≤ Real.exp (|y| / 4) := by
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      have b2 : |ζ.im| ≤ 1 / 4 := by
        rw [Metric.mem_ball, dist_eq_norm] at hζ'
        have := (abs_im_le_norm (ζ - σ₀)).trans hζ'.le
        simpa using this
      rw [abs_neg, abs_div, abs_mul, Nat.abs_cast]
      calc _ ≤ |ζ.im| * |y| := div_le_self (by positivity) hR'
        _ ≤ 1 / 4 * |y| := by gcongr
        _ = _ := by ring
    have hx := Real.exp_pos (-y)
    have hE := Real.exp_pos (|y| / 4)
    constructor
    · rw [HH_cons]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, T1, norm_mul]
      calc _ ≤ ‖q.1‖ * (Real.exp B * (D * A * A' * Real.exp (|y| / 4))) + M' * Real.exp (|y| / 4) := by
            gcongr; exact c1.trans (by gcongr)
        _ ≤ ‖q.1‖ * (Real.exp B * ((D * A * A' + D * F * F') * Real.exp (|y| / 4))) + M' * Real.exp (|y| / 4) := by
            gcongr; exact le_add_of_nonneg_right (by positivity)
        _ = _ := by ring
    · rw [HH_cons, HH_cons]
      set X := TT R ζ (lv (zm R ζ) (ee a R ζ) q.2.1) (lv (zp R ζ) (cc a (zp R ζ)) q.2.2) y t with hX
      set X₀ := TT R ζ (lv (zm R ζ) (ee 0 R ζ) q.2.1) (lv (zp R ζ) (cc 0 (zp R ζ)) q.2.2) y t with hX₀
      have e3 : ‖X - X₀‖ ≤ (D * A * A' + D * F * F') * (Real.exp (|y| / 4) * Real.exp (-y)) := by
        have := norm_sub_le (X - ph R ζ y t * ((zm R ζ / 2) ^ q.2.1 * ζ * ((zp R ζ / 2) ^ q.2.2 * 1))) (X₀ - ph R ζ y t * ((zm R ζ / 2) ^ q.2.1 * ζ * ((zp R ζ / 2) ^ q.2.2 * 1)))
        rw [sub_sub_sub_cancel_right] at this
        refine this.trans ?_
        calc _ ≤ D * A * A' * Real.exp (|y| / 4) * Real.exp (-y) + D * F * F' * Real.exp (|y| / 4) * Real.exp (-y) :=
              add_le_add (c2.trans (by gcongr)) (c4.trans (by gcongr))
          _ = _ := by ring
      rw [show q.1 * T1 a R Θ q.2.1 q.2.2 ζ y t + HH a R Θ l ζ y t - (q.1 * T1 0 R Θ q.2.1 q.2.2 ζ y t + HH 0 R Θ l ζ y t) =
        q.1 * (exp (I * Θ ζ) * (X - X₀)) + (HH a R Θ l ζ y t - HH 0 R Θ l ζ y t) by simp only [T1, hX, hX₀]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ ‖q.1‖ * (Real.exp B * ((D * A * A' + D * F * F') * (Real.exp (|y| / 4) * Real.exp (-y)))) + M' * Real.exp (|y| / 4) * Real.exp (-y) := by gcongr
        _ = _ := by ring

end ZeroWaves.H
