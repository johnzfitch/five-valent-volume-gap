/-
"Square-root growth in the five-spin crossover", Section 9: the operator and the two norms on one cell `a ≤ U e^{-s} ≤ a + h`,
where the trial function is a half-odd sine series with polynomial coefficients in the variable `Z = U e^{-s}`.
-/
import SquareRootGrowth.CertPoly
import SquareRootGrowth.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace SquareRootGrowth.Cert

open MeasureTheory Set

/-! ### Orthogonality -/

theorem integral_cos_int {k : ℤ} (hk : k ≠ 0) : ∫ t in (0 : ℝ)..Real.pi, Real.cos (k * t) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hk', integral_cos, Real.sin_int_mul_pi]
  simp

/-- the two families are orthogonal with squared norm `π/2` -/
def Ortho (φ : ℝ → ℕ → ℝ) : Prop := (∀ n, Continuous fun t => φ t n) ∧
  ∀ i j, ∫ t in (0 : ℝ)..Real.pi, φ t i * φ t j = if i = j then Real.pi / 2 else 0

theorem int_cc (k l : ℤ) (c : ℝ) : ∫ t in (0 : ℝ)..Real.pi, (Real.cos (k * t) + c * Real.cos (l * t)) / 2 =
    ((∫ t in (0 : ℝ)..Real.pi, Real.cos (k * t)) + c * ∫ t in (0 : ℝ)..Real.pi, Real.cos (l * t)) / 2 := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem int_diag (i j : ℕ) (c : ℝ) : ∫ t in (0 : ℝ)..Real.pi,
    (Real.cos (((i : ℤ) - j : ℤ) * t) + c * Real.cos (((i : ℤ) + j + 1 : ℤ) * t)) / 2 = if i = j then Real.pi / 2 else 0 := by
  rw [int_cc, integral_cos_int (k := (i : ℤ) + j + 1) (by omega)]
  split_ifs with h
  · subst h; simp
  · rw [integral_cos_int (by omega)]; simp

theorem ortho_sn : Ortho sn := by
  refine ⟨fun n => by unfold sn; fun_prop, fun i j => ?_⟩
  rw [← int_diag i j (-1)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [sn]
  have e1 : ((((i : ℤ) - j : ℤ) : ℝ)) * t = ((i : ℝ) + 1 / 2) * t - ((j : ℝ) + 1 / 2) * t := by push_cast; ring
  have e2 : ((((i : ℤ) + j + 1 : ℤ) : ℝ)) * t = ((i : ℝ) + 1 / 2) * t + ((j : ℝ) + 1 / 2) * t := by push_cast; ring
  rw [e1, e2, Real.cos_sub, Real.cos_add]; ring

theorem ortho_cn : Ortho cn := by
  refine ⟨fun n => by unfold cn; fun_prop, fun i j => ?_⟩
  rw [← int_diag i j 1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [cn]
  have e1 : ((((i : ℤ) - j : ℤ) : ℝ)) * t = ((i : ℝ) + 1 / 2) * t - ((j : ℝ) + 1 / 2) * t := by push_cast; ring
  have e2 : ((((i : ℤ) + j + 1 : ℤ) : ℝ)) * t = ((i : ℝ) + 1 / 2) * t + ((j : ℝ) + 1 / 2) * t := by push_cast; ring
  rw [e1, e2, Real.cos_sub, Real.cos_add]; ring

theorem continuous_pv (p : P) : Continuous (pv p) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pv p x).continuousAt

theorem continuous_ser (L : List P) : ∀ {X : Type} [TopologicalSpace X] {φ : ℕ → X → ℝ} {y : X → ℝ}, (∀ n, Continuous (φ n)) →
    Continuous y → Continuous fun p => ser (fun n => φ n p) L (y p) := by
  induction L with
  | nil => intros; exact continuous_const
  | cons a L ih =>
    intro X _ φ y h hy
    exact (((continuous_pv a).comp hy).mul (h 0)).add (ih (fun n => h (n + 1)) hy)

theorem cross_zero {φ : ℝ → ℕ → ℝ} (hφ : Ortho φ) (x : ℝ) (i : ℕ) (L : List P) : ∀ k, i < k →
    ∫ t in (0 : ℝ)..Real.pi, φ t i * ser (fun n => φ t (n + k)) L x = 0 := by
  induction L with
  | nil => intro k _; simp [ser]
  | cons a L ih =>
    intro k hk
    have e : ∀ t, φ t i * ser (fun n => φ t (n + k)) (a :: L) x =
        pv a x * (φ t i * φ t k) + φ t i * ser (fun n => φ t (n + (k + 1))) L x := by
      intro t; simp only [ser]
      have : (fun n => φ t (n + 1 + k)) = fun n => φ t (n + (k + 1)) := by funext n; congr 1; ring
      rw [this, zero_add]; ring
    simp only [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, hφ.2, ite_eq_right (by omega), ih _ (by omega)]
    · simp
    · exact (continuous_const.mul ((hφ.1 i).mul (hφ.1 k))).intervalIntegrable _ _
    · exact ((hφ.1 i).mul (continuous_ser L (fun n => hφ.1 _) continuous_const)).intervalIntegrable _ _

theorem parseval {φ : ℝ → ℕ → ℝ} (hφ : Ortho φ) (x : ℝ) (L : List P) : ∀ k,
    ∫ t in (0 : ℝ)..Real.pi, ser (fun n => φ t (n + k)) L x ^ 2 = Real.pi / 2 * sq2 L x := by
  induction L with
  | nil => intro k; simp [ser, sq2]
  | cons a L ih =>
    intro k
    have e : ∀ t, ser (fun n => φ t (n + k)) (a :: L) x ^ 2 = pv a x ^ 2 * (φ t k * φ t k) +
        (2 * pv a x * (φ t k * ser (fun n => φ t (n + (k + 1))) L x) + ser (fun n => φ t (n + (k + 1))) L x ^ 2) := by
      intro t; simp only [ser]
      have : (fun n => φ t (n + 1 + k)) = fun n => φ t (n + (k + 1)) := by funext n; congr 1; ring
      rw [this, zero_add]; ring
    have c := continuous_ser (φ := fun n t => φ t (n + (k + 1))) (y := fun _ : ℝ => x) L (fun n => hφ.1 _) continuous_const
    simp only [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hφ.2, ite_eq_left rfl, ih, cross_zero hφ x k L (k + 1) (by omega), sq2]
    · ring
    · exact (continuous_const.mul ((hφ.1 k).mul c)).intervalIntegrable _ _
    · exact (c.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul ((hφ.1 k).mul (hφ.1 k))).intervalIntegrable _ _
    · exact ((continuous_const.mul ((hφ.1 k).mul c)).add (c.pow 2)).intervalIntegrable _ _

/-! ### The cell -/

/-- `Z = U e^{-s}` -/
noncomputable def zz (U s : ℝ) : ℝ := U * Real.exp (-s)
/-- the inverse function -/
noncomputable def sg (U b : ℝ) : ℝ := Real.log (U / b)

theorem zz_sg {U b : ℝ} (hU : 0 < U) (hb : 0 < b) : zz U (sg U b) = b := by
  unfold zz sg
  rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

theorem zz_pos {U : ℝ} (hU : 0 < U) (s : ℝ) : 0 < zz U s := mul_pos hU (Real.exp_pos _)

theorem zz_lt {U b s : ℝ} (hU : 0 < U) (hb : 0 < b) : zz U s < b ↔ sg U b < s := by
  constructor
  · intro h
    by_contra h2
    have : b ≤ zz U s := by
      rw [← zz_sg hU hb]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hU.le
    linarith
  · intro h
    have : zz U s < zz U (sg U b) := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hU
    rwa [zz_sg hU hb] at this

theorem lt_zz {U b s : ℝ} (hU : 0 < U) (hb : 0 < b) : b < zz U s ↔ s < sg U b := by
  constructor
  · intro h
    by_contra h2
    have : zz U s ≤ zz U (sg U b) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hU.le
    rw [zz_sg hU hb] at this; linarith
  · intro h
    have : zz U (sg U b) < zz U s := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hU
    rwa [zz_sg hU hb] at this

theorem hasDerivAt_zz (U s : ℝ) : HasDerivAt (zz U) (-zz U s) s := by
  have := ((hasDerivAt_neg s).exp).const_mul U
  refine this.congr_deriv ?_; unfold zz; ring

theorem continuous_zz (U : ℝ) : Continuous (zz U) := by unfold zz; fun_prop

/-- the domain of the cell -/
def box (s₁ s₂ : ℝ) : Set (ℝ × ℝ) := Ioo s₁ s₂ ×ˢ Ioo 0 Real.pi

/-- **The energy of one cell.** -/
theorem cell_energy {φ : ℝ → ℕ → ℝ} (hφ : Ortho φ) {U a h κ : ℝ} (hU : 0 < U) (ha : 0 < a) (hh : 0 < h) (L : List P) (q : P)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hq : ∀ s, ρ s ^ 2 * sq2 L ((zz U s - a) / h) = κ * (zz U s * pv q ((zz U s - a) / h))) :
    IntegrableOn (fun p : ℝ × ℝ => (ρ p.1 * ser (φ p.2) L ((zz U p.1 - a) / h)) ^ 2) (box (sg U (a + h)) (sg U a)) ∧
      ∫ p in box (sg U (a + h)) (sg U a), (ρ p.1 * ser (φ p.2) L ((zz U p.1 - a) / h)) ^ 2 =
        Real.pi / 2 * (κ * (h * pJ q 1 1)) := by
  have hy : Continuous fun s => (zz U s - a) / h := ((continuous_zz U).sub continuous_const).div_const h
  have hc : Continuous fun p : ℝ × ℝ => (ρ p.1 * ser (φ p.2) L ((zz U p.1 - a) / h)) ^ 2 :=
    ((hρ.comp continuous_fst).mul (continuous_ser (φ := fun n (p : ℝ × ℝ) => φ p.2 n) L
      (fun n => (hφ.1 n).comp continuous_snd) (hy.comp continuous_fst))).pow 2
  have hi : IntegrableOn (fun p : ℝ × ℝ => (ρ p.1 * ser (φ p.2) L ((zz U p.1 - a) / h)) ^ 2)
      (box (sg U (a + h)) (sg U a)) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  refine ⟨hi, ?_⟩
  have hle : sg U (a + h) ≤ sg U a := Real.log_le_log (by positivity) (by gcongr; linarith)
  unfold box at hi ⊢
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  have h1 : ∀ s, ∫ t in Ioo 0 Real.pi, (ρ s * ser (φ t) L ((zz U s - a) / h)) ^ 2 =
      Real.pi / 2 * (κ * (zz U s * pv q ((zz U s - a) / h))) := by
    intro s
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le, ← hq]
    have := parseval hφ ((zz U s - a) / h) L 0
    simp only [add_zero] at this
    simp only [mul_pow]
    rw [intervalIntegral.integral_const_mul, this]; ring
  simp only [h1]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  congr 2
  have h2 : ∀ s, HasDerivAt (fun s => -h * pJ q 1 ((zz U s - a) / h)) (zz U s * pv q ((zz U s - a) / h)) s := by
    intro s
    have h3 := (((hasDerivAt_zz U s).sub_const a).div_const h)
    have h4 := ((hasDerivAt_pJ q ((zz U s - a) / h) 0).comp s h3).const_mul (-h)
    refine h4.congr_deriv ?_
    simp only [pow_zero, one_mul]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h2 s)
    (((continuous_zz U).mul ((continuous_pv q).comp hy)).intervalIntegrable _ _), zz_sg hU ha, zz_sg hU (by positivity),
    show (a - a) / h = 0 by simp, show (a + h - a) / h = 1 by field_simp; ring, pJ_zero]
  ring

/-! ### The operator -/

/-- the trial function on the cell -/
noncomputable def cF (U a h : ℝ) (f : List P) (p : ℝ × ℝ) : ℝ := zz U p.1 ^ 3 * ser (sn p.2) f ((zz U p.1 - a) / h)

theorem hasDerivAt_sn (t : ℝ) (n : ℕ) : HasDerivAt (fun t => sn t n) (1 / 2 * fr t n) t := by
  unfold sn fr cn
  have := (((hasDerivAt_id t).const_mul ((n : ℝ) + 1 / 2))).sin
  refine this.congr_deriv ?_
  simp only [id]; push_cast; ring

theorem stripOp_cell {U a h : ℝ} (hU : 0 < U) (hh : 0 < h) {f g u : List P}
    (hf : ∀ x t, ser (sn t) f x = (U ^ 2 + (a + h * x) ^ 2 - 2 * U * (a + h * x) * Real.cos t) ^ 2 * ser (sn t) u x)
    (hg : ∀ x t, ser (cn t) g x = h * (U ^ 2 - (a + h * x) ^ 2) * (2 * Real.sin t *
        (2 * U * (a + h * x) * ser (sn t) f x + (U ^ 2 + (a + h * x) ^ 2) * (2 * Real.cos t * ser (sn t) f x) +
          4 * U ^ 3 * (a + h * x) ^ 3 * ser (sn t) u x)) -
        8 * U ^ 2 * (a + h * x) ^ 2 * (3 * h * ser (fr t) f x + (a + h * x) * serd (fr t) f x))
    {s : ℝ} (hs : 0 < s) (t : ℝ) :
    stripOp (√2) (cF U a h f) (s, t) = zz U s / (8 * U ^ 2 * h) * ser (cn t) g ((zz U s - a) / h) := by
  have hZ := zz_pos hU s
  have hZU : zz U s < U := by
    have : Real.exp (-s) < 1 := by simpa using Real.exp_lt_exp.2 (show -s < 0 by linarith)
    unfold zz; nlinarith
  have d1 : ∀ s', deriv (fun t => cF U a h f (s', t)) t =
      zz U s' ^ 3 * (1 / 2 * ser (fr t) f ((zz U s' - a) / h)) := by
    intro s'
    have := (hasDerivAt_ser' f ((zz U s' - a) / h) fun n => hasDerivAt_sn t n).const_mul (zz U s' ^ 3)
    rw [ser_smul] at this
    exact this.deriv
  have d2 : deriv (fun s' => zz U s' ^ 3 * (1 / 2 * ser (fr t) f ((zz U s' - a) / h))) s =
      -(1 / 2) * zz U s ^ 3 * (3 * ser (fr t) f ((zz U s - a) / h) + zz U s / h * serd (fr t) f ((zz U s - a) / h)) := by
    have h3 := (((hasDerivAt_zz U s).sub_const a).div_const h)
    have h4 := ((hasDerivAt_ser f ((zz U s - a) / h) (fr t)).comp s h3).const_mul (1 / 2 : ℝ)
    have h5 := ((hasDerivAt_zz U s).pow 3).mul h4
    refine (h5.congr_deriv ?_).deriv
    simp only [Function.comp, Pi.pow_apply]; push_cast; field_simp; ring
  unfold stripOp
  simp only [d1]
  rw [d2]
  have hx : a + h * ((zz U s - a) / h) = zz U s := by field_simp; ring
  have hf' := hf ((zz U s - a) / h) t
  rw [hg, hx]
  rw [hx] at hf'
  have hE : Real.exp (-s) = zz U s / U := by unfold zz; field_simp
  have hE' : Real.exp s = U / zz U s := by
    have : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    rw [hE] at this; field_simp at this ⊢; linarith
  have hsh : Real.sinh s = (U ^ 2 - zz U s ^ 2) / (2 * U * zz U s) := by
    rw [Real.sinh_eq, hE, hE']; field_simp
  have hch : Real.cosh s = (U ^ 2 + zz U s ^ 2) / (2 * U * zz U s) := by
    rw [Real.cosh_eq, hE, hE']; field_simp
  unfold cF
  simp only []
  have hpos : 0 < U ^ 2 + zz U s ^ 2 - 2 * U * zz U s * Real.cos t := by
    have := Real.cos_le_one t
    nlinarith [mul_pos hU hZ, sq_pos_of_pos (sub_pos.2 hZU)]
  have hcc : Real.cosh s - Real.cos t = (U ^ 2 + zz U s ^ 2 - 2 * U * zz U s * Real.cos t) / (2 * U * zz U s) := by
    rw [hch]; field_simp
  rw [hcc, hch, hsh]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : (√2) ^ 4 = 4 := by rw [show (√2) ^ 4 = ((√2) ^ 2) ^ 2 by ring, h2]; norm_num
  rw [h2, h4]
  generalize ser (fr t) f ((zz U s - a) / h) = A
  generalize serd (fr t) f ((zz U s - a) / h) = B
  generalize hDd : U ^ 2 + zz U s ^ 2 - 2 * U * zz U s * Real.cos t = D at *
  generalize ser (sn t) u ((zz U s - a) / h) = V at *
  have key : 1 / (D / (2 * U * zz U s)) ^ 2 * ser (sn t) f ((zz U s - a) / h) = 4 * U ^ 2 * zz U s ^ 2 * V := by
    rw [hf']; field_simp; ring
  generalize ser (sn t) f ((zz U s - a) / h) = Φ at *
  generalize zz U s = Z at *
  have e : ∀ P1 P2 R : ℝ, P1 * (2 + P2 + R) * (Z ^ 3 * Φ) = P1 * Z ^ 3 * ((2 + P2) * Φ + R * Φ) := by intros; ring
  rw [e, key]
  field_simp
  ring

end SquareRootGrowth.Cert
