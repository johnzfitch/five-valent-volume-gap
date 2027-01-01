/-
"Which Wave at Zero?" (`masses.tex`), Section 3: the overlaps of the free waves with a cutoff.
-/
import ZeroWaves.WaveOvA

namespace ZeroWaves.OvB

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Pair ZeroWaves.LeftC
open scoped ContDiff

theorem int_cos (n : ℤ) : ∫ t in (0 : ℝ)..Real.pi, Real.cos (n * t) = if n = 0 then Real.pi else 0 := by
  split_ifs with h
  · simp [h]
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hn, integral_cos, mul_zero, Real.sin_zero, Real.sin_int_mul_pi]; simp

/-- The integrals over the angle. -/
theorem trig {R L : ℕ} (hR : 0 < R) (h : Even R ↔ Even L) :
    ∫ t in (0 : ℝ)..Real.pi, Real.sin (R / 2 * t) * Real.sin (L / 2 * t) = (if R = L then Real.pi / 2 else 0) ∧
    ∫ t in (0 : ℝ)..Real.pi, Real.cos (R / 2 * t) * Real.cos (L / 2 * t) = (if R = L then Real.pi / 2 else 0) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (R : ℤ) + L = 2 * n := by
    have : Even (R + L) := Nat.even_add.2 h
    obtain ⟨k, hk⟩ := this; exact ⟨k, by exact_mod_cast (by omega : R + L = 2 * k)⟩
  have h1 : ((R : ℝ) + L) = 2 * n := by exact_mod_cast hn
  have e1 : ∀ t : ℝ, Real.cos ((n : ℤ) * t) = Real.cos (R / 2 * t) * Real.cos (L / 2 * t) - Real.sin (R / 2 * t) * Real.sin (L / 2 * t) := fun t => by
    rw [← Real.cos_add]; congr 1; linear_combination (-(t / 2)) * h1
  have e2 : ∀ t : ℝ, Real.cos ((R - n : ℤ) * t) = Real.cos (R / 2 * t) * Real.cos (L / 2 * t) + Real.sin (R / 2 * t) * Real.sin (L / 2 * t) := fun t => by
    rw [← Real.cos_sub]; congr 1; push_cast; linear_combination (t / 2) * h1
  have i1 : IntervalIntegrable (fun t : ℝ => Real.cos (R / 2 * t) * Real.cos (L / 2 * t)) volume 0 Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t : ℝ => Real.sin (R / 2 * t) * Real.sin (L / 2 * t)) volume 0 Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
  have j1 := int_cos n
  have j2 := int_cos (R - n)
  simp only [e1] at j1
  simp only [e2] at j2
  rw [intervalIntegral.integral_sub i1 i2, ite_eq_right (by omega)] at j1
  rw [intervalIntegral.integral_add i1 i2] at j2
  have h3 : ((R : ℤ) - n = 0) ↔ R = L := by omega
  simp only [h3] at j2
  split_ifs at j2 ⊢ <;> constructor <;> linarith

/-- The two densities of the free waves. -/
noncomputable def fd (R L : ℕ) (σ τ a b : ℝ) (p : ℝ × ℝ) : ℝ := (freeWave R σ a).1 p * (freeWave L τ b).1 p + (freeWave R σ a).2 p * (freeWave L τ b).2 p
noncomputable def fb (R L : ℕ) (σ τ a b : ℝ) (p : ℝ × ℝ) : ℝ := bdry (freeWave R σ a).1 (freeWave R σ a).2 (freeWave L τ b).1 (freeWave L τ b).2 p

theorem dfree (R : ℕ) (σ a : ℝ) (p : ℝ × ℝ) : dt (freeWave R σ a).1 p = Real.sin (σ / R * p.1 + a) * (√(2 / Real.pi) * (Real.cos (R / 2 * p.2) * (R / 2))) ∧
    dt (freeWave R σ a).2 p = Real.cos (σ / R * p.1 + a) * (√(2 / Real.pi) * (-Real.sin (R / 2 * p.2) * (R / 2))) := by
  have h : HasDerivAt (fun t : ℝ => (R : ℝ) / 2 * t) (R / 2) p.2 := by simpa using (hasDerivAt_id p.2).const_mul ((R : ℝ) / 2)
  constructor
  · exact ((h.sin.const_mul √(2 / Real.pi)).const_mul (Real.sin (σ / R * p.1 + a))).deriv
  · exact ((h.cos.const_mul √(2 / Real.pi)).const_mul (Real.cos (σ / R * p.1 + a))).deriv

theorem fd_cont (R L : ℕ) (σ τ a b : ℝ) : Continuous (fd R L σ τ a b) := by unfold fd freeWave; fun_prop

theorem fb_eq (R L : ℕ) (σ τ a b : ℝ) (p : ℝ × ℝ) : fb R L σ τ a b p = 2 / Real.pi * (
    (R / 2 * (Real.sin (τ / L * p.1 + b) * Real.cos (σ / R * p.1 + a)) - L / 2 * (Real.sin (σ / R * p.1 + a) * Real.cos (τ / L * p.1 + b))) * (Real.sin (R / 2 * p.2) * Real.sin (L / 2 * p.2)) +
    (L / 2 * (Real.sin (τ / L * p.1 + b) * Real.cos (σ / R * p.1 + a)) - R / 2 * (Real.sin (σ / R * p.1 + a) * Real.cos (τ / L * p.1 + b))) * (Real.cos (R / 2 * p.2) * Real.cos (L / 2 * p.2))) := by
  have h : √(2 / Real.pi) * √(2 / Real.pi) = 2 / Real.pi := Real.mul_self_sqrt (by positivity)
  rw [fb, bdry, (dfree R σ a p).1, (dfree R σ a p).2, (dfree L τ b p).1, (dfree L τ b p).2]
  simp only [freeWave]
  generalize √(2 / Real.pi) = c at h ⊢
  rw [← h]; ring

theorem fb_cont (R L : ℕ) (σ τ a b : ℝ) : Continuous (fb R L σ τ a b) := by
  rw [show fb R L σ τ a b = _ from funext (fb_eq R L σ τ a b)]; fun_prop

theorem fd_int {R L : ℕ} (hR : 0 < R) (h : Even R ↔ Even L) (σ τ a b y : ℝ) :
    ∫ t in (0 : ℝ)..Real.pi, fd R L σ τ a b (y, t) = if R = L then Real.cos ((σ - τ) / R * y + (a - b)) else 0 := by
  have h0 : √(2 / Real.pi) * √(2 / Real.pi) = 2 / Real.pi := Real.mul_self_sqrt (by positivity)
  have e : ∀ t, fd R L σ τ a b (y, t) = (2 / Real.pi * (Real.sin (σ / R * y + a) * Real.sin (τ / L * y + b))) * (Real.sin (R / 2 * t) * Real.sin (L / 2 * t)) +
      (2 / Real.pi * (Real.cos (σ / R * y + a) * Real.cos (τ / L * y + b))) * (Real.cos (R / 2 * t) * Real.cos (L / 2 * t)) := fun t => by
    rw [fd, freeWave, freeWave]
    generalize √(2 / Real.pi) = c at h0 ⊢
    rw [← h0]; ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, (trig hR h).1, (trig hR h).2]
  split_ifs with hL
  · subst hL
    rw [show (σ - τ) / R * y + (a - b) = (σ / R * y + a) - (τ / R * y + b) by ring, Real.cos_sub]; field_simp; ring
  · ring

theorem fb_int {R L : ℕ} (hR : 0 < R) (h : Even R ↔ Even L) (σ τ a b y : ℝ) :
    ∫ t in (0 : ℝ)..Real.pi, fb R L σ τ a b (y, t) = if R = L then -R * Real.sin ((σ - τ) / R * y + (a - b)) else 0 := by
  simp only [fb_eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, (trig hR h).1, (trig hR h).2]
  split_ifs with hL
  · subst hL
    rw [show (σ - τ) / R * y + (a - b) = (σ / R * y + a) - (τ / R * y + b) by ring, Real.sin_sub]; field_simp; ring
  · ring

/-- Fubini on the strip. -/
theorem strip {φ : ℝ → ℝ} (hφ : Continuous φ) {h : ℝ × ℝ → ℝ} (hh : Continuous h) {Y : ℝ} (hY : 0 ≤ Y) :
    ∫ p in cyl (Ioo 0 Y), φ p.1 * h p = ∫ y in (0 : ℝ)..Y, φ y * ∫ t in (0 : ℝ)..Real.pi, h (y, t) := by
  have hi : IntegrableOn (fun p : ℝ × ℝ => φ p.1 * h p) (Ioo 0 Y ×ˢ Ioo 0 Real.pi) :=
    ((show Continuous fun p : ℝ × ℝ => φ p.1 * h p by fun_prop).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [cyl, Measure.volume_eq_prod, setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hi), intervalIntegral.integral_of_le hY, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
  simp only
  rw [integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

variable {R L : ℕ} {χ : ℝ → ℝ} {Y : ℝ}

/-- The overlap of the free waves with the cutoff, as a function of the second energy. -/
theorem J_eq (hR : 0 < R) (h : Even R ↔ Even L) (hχ : Cut χ Y (Y + 1)) (hY : 0 ≤ Y) (σ τ a b : ℝ) :
    ∫ p in cyl (Ioo 0 (Y + 1)), χ p.1 ^ 2 * fd R L σ τ a b p = ∫ y in (0 : ℝ)..(Y + 1), χ y ^ 2 * if R = L then Real.cos ((σ - τ) / R * y + (a - b)) else 0 := by
  rw [strip (φ := fun y => χ y ^ 2) (hχ.smooth.continuous.pow 2) (fd_cont ..) (by linarith)]
  simp only [fd_int hR h]

theorem J_cont (hR : 0 < R) (h : Even R ↔ Even L) (hχ : Cut χ Y (Y + 1)) (hY : 0 ≤ Y) (σ a : ℝ) {θ : ℝ → ℝ} (hθ : Continuous θ) :
    Continuous fun τ => ∫ p in cyl (Ioo 0 (Y + 1)), χ p.1 ^ 2 * fd R L σ τ a (θ τ) p := by
  have hc := hχ.smooth.continuous
  simp only [J_eq hR h hχ hY]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  split_ifs <;> fun_prop

/-- The identity of the pairing for the free waves. -/
theorem J_pair (hR : 0 < R) (h : Even R ↔ Even L) (hχ : Cut χ Y (Y + 1)) (hY : 0 ≤ Y) (σ τ a b : ℝ) :
    (σ - τ) * ∫ p in cyl (Ioo 0 (Y + 1)), χ p.1 ^ 2 * fd R L σ τ a b p =
      (∫ p in cyl (Ioo 0 (Y + 1)), (2 * χ p.1 * deriv χ p.1) * fb R L σ τ a b p) - if R = L then R * Real.sin (a - b) else 0 := by
  have hc := hχ.smooth.continuous
  have hc' := hχ.cont'
  rw [J_eq hR h hχ hY, strip (φ := fun y => 2 * χ y * deriv χ y) (by fun_prop) (fb_cont ..) (by linarith)]
  simp only [fb_int hR h]
  split_ifs with hL
  · have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    have d1 : ∀ y, HasDerivAt (fun y => R * (χ y ^ 2 * Real.sin ((σ - τ) / R * y + (a - b))))
        ((σ - τ) * (χ y ^ 2 * Real.cos ((σ - τ) / R * y + (a - b))) - 2 * χ y * deriv χ y * (-R * Real.sin ((σ - τ) / R * y + (a - b)))) y := fun y => by
      have h1 : HasDerivAt (fun y : ℝ => (σ - τ) / R * y + (a - b)) ((σ - τ) / R) y := by simpa using ((hasDerivAt_id y).const_mul ((σ - τ) / R)).add_const (a - b)
      refine ((((hχ.hd y).pow 2).mul h1.sin).const_mul (R : ℝ)).congr_deriv ?_
      simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, Pi.pow_apply]
      have h2 : R * ((σ - τ) / R) = σ - τ := by field_simp
      linear_combination (χ y ^ 2 * Real.cos ((σ - τ) / R * y + (a - b))) * h2
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Y + 1) (fun y _ => d1 y) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      hχ.zero _ le_rfl, hχ.one 0 hY] at e
    simp only [mul_zero, zero_add, one_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_sub] at e
    linarith
  · simp

end ZeroWaves.OvB
