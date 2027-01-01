/-
The right end, part 6: the double primitive `D f (s, t) = ∫_0^t ∫_a^s f`, and the approximate solutions of `H Q = G` with `Q = 0` at `t = 0` and for `s ≤ a`.
-/
import PrescribedMean.RightBasic
import FreeEnd.RightWaveSol

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

theorem contDiff_param {F : (ℝ × ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (a b : ℝ) : ContDiff ℝ ∞ fun y => ∫ x in a..b, F (y, x) :=
  contDiff_infty.2 fun n => FreeEnd.RightWave.contDiff_integral n (hF.of_le (by exact_mod_cast le_top))

/-- `∫_a^s f(s', t) ds'`. -/
noncomputable def P1 (a : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ x in a..p.1, f (x, p.2)

/-- `∫_0^t ∫_a^s f`. -/
noncomputable def DD (a : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ y in (0 : ℝ)..p.2, P1 a f (p.1, y)

theorem contDiff_P1 (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (P1 a f) := by
  have h : P1 a f = fun p : ℝ × ℝ => (p.1 - a) * ∫ x in (0 : ℝ)..1, f (a + (p.1 - a) * x, p.2) := by
    funext p
    rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul (fun x => f (x, p.2)), P1]; simp
  rw [h]
  exact (contDiff_fst.sub contDiff_const).mul (contDiff_param (F := fun q : (ℝ × ℝ) × ℝ => f (a + (q.1.1 - a) * q.2, q.1.2)) (hf.comp (by fun_prop)) 0 1)

theorem contDiff_DD (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (DD a f) := by
  have h : DD a f = fun p : ℝ × ℝ => p.2 * ∫ x in (0 : ℝ)..1, P1 a f (p.1, p.2 * x) := by
    funext p
    rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left (fun x => P1 a f (p.1, x)), DD]; simp
  rw [h]
  exact contDiff_snd.mul (contDiff_param (F := fun q : (ℝ × ℝ) × ℝ => P1 a f (q.1.1, q.1.2 * q.2)) ((contDiff_P1 a hf).comp (by fun_prop)) 0 1)

theorem DD_t (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) : HasDerivAt (fun t => DD a f (s, t)) (P1 a f (s, t)) t := by
  have hc : Continuous fun y => P1 a f (s, y) := (contDiff_P1 a hf).continuous.comp (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem P1_s (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s t : ℝ) : HasDerivAt (fun s => P1 a f (s, t)) (f (s, t)) s := by
  have hc : Continuous fun y => f (y, t) := hf.continuous.comp (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem P1_zero {a : ℝ} {f : ℝ × ℝ → ℝ} (h : ∀ s ≤ a, ∀ t, f (s, t) = 0) {s : ℝ} (hs : s ≤ a) (t : ℝ) : P1 a f (s, t) = 0 := by
  rw [P1, intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_, intervalIntegral.integral_zero]
  rw [uIcc_of_ge hs] at hx
  exact h x hx.2 t

theorem DD_zero {a : ℝ} {f : ℝ × ℝ → ℝ} (h : ∀ s ≤ a, ∀ t, f (s, t) = 0) {s : ℝ} (hs : s ≤ a) (t : ℝ) : DD a f (s, t) = 0 := by
  simp only [DD, P1_zero h hs, intervalIntegral.integral_zero]

/-- The approximate solutions. -/
noncomputable def QQ (lam : ℤ) (a : ℝ) (G : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun _ => 0
  | N + 1 => DD a fun p => (G p - rightV lam p * QQ lam a G N p) / 2

variable {lam : ℤ} {a : ℝ} {G : ℝ × ℝ → ℝ}

theorem contDiff_QQ (hG : ContDiff ℝ ∞ G) (N : ℕ) : ContDiff ℝ ∞ (QQ lam a G N) := by
  induction N with
  | zero => exact contDiff_const
  | succ N ih => exact contDiff_DD a ((hG.sub ((contDiff_rightV lam).mul ih)).div_const 2)

theorem QQ_zero (h : ∀ s ≤ a, ∀ t, G (s, t) = 0) (N : ℕ) : ∀ s ≤ a, ∀ t, QQ lam a G N (s, t) = 0 := by
  induction N with
  | zero => exact fun _ _ _ => rfl
  | succ N ih => exact fun s hs t => DD_zero (fun s hs t => by simp [h s hs t, ih s hs t]) hs t

theorem QQ_wall (N : ℕ) (s : ℝ) : QQ lam a G N (s, 0) = 0 := by
  cases N with
  | zero => rfl
  | succ N => simp [QQ, DD]

/-- The integrals in `s` against `e^{-s}`. -/
theorem abs_P1_le {f : ℝ × ℝ → ℝ} (hf : Continuous f) {φ φ' : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ' : Continuous φ') (h0 : φ a = 0) {t : ℝ}
    (h : ∀ s, a ≤ s → |f (s, t)| ≤ φ' s) {s : ℝ} (hs : a ≤ s) : |P1 a f (s, t)| ≤ φ s := by
  have e : ∫ x in a..s, φ' x = φ s := by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hφ x) (hφ'.intervalIntegrable _ _), h0, sub_zero]
  rw [← e, P1]
  exact (intervalIntegral.abs_integral_le_integral_abs hs).trans (intervalIntegral.integral_mono_on hs ((hf.comp (by fun_prop : Continuous fun x : ℝ => (x, t))).abs.intervalIntegrable _ _)
    (hφ'.intervalIntegrable _ _) fun x hx => h x hx.1)

theorem abs_DD_le {f : ℝ × ℝ → ℝ} {s M : ℝ} (h : ∀ t ∈ Icc 0 Real.pi, |P1 a f (s, t)| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) : |DD a f (s, t)| ≤ Real.pi * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h t ht)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := M) (f := fun y => P1 a f (s, y)) fun y hy => by
    rw [uIoc_of_le ht.1] at hy; exact h y ⟨hy.1.le, hy.2.trans ht.2⟩
  rw [sub_zero, abs_of_nonneg ht.1, mul_comm] at this
  exact this.trans (by gcongr; exact ht.2)

theorem abs_rightV_le (lam : ℤ) {s : ℝ} (hs : a ≤ s) (t : ℝ) : |rightV lam (s, t)| ≤ (|(lam : ℝ)| + Real.exp (-a)) * Real.exp (-s) := by
  have h1 : Real.exp (-s) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  have h2 : |(lam : ℝ) + Real.exp (-s) / 2 * Real.cos t| ≤ |(lam : ℝ)| + Real.exp (-a) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp (-s) / 2)]
    have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (by positivity : 0 ≤ Real.exp (-s) / 2)
    linarith [Real.exp_pos (-s)]
  rw [rightV]
  simp only
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.exp (-s) / 2)]
  have h3 := Real.abs_sin_le_one t
  calc _ ≤ |(-(1 / 2) : ℝ)| * (Real.exp (-s) / 2) * 1 * (|(lam : ℝ)| + Real.exp (-a)) := by gcongr
    _ = (|(lam : ℝ)| + Real.exp (-a)) * (Real.exp (-s) / 4) := by norm_num; ring
    _ ≤ _ := by gcongr; linarith [Real.exp_pos (-s)]

/-- The differences of the approximate solutions are small, uniformly in `s ≥ a`. -/
theorem QQ_diff (hG : ContDiff ℝ ∞ G) {M : ℝ} (hM : 0 ≤ M) (h1 : ∀ s, a ≤ s → ∀ t ∈ Icc 0 Real.pi, |DD a (fun p => G p / 2) (s, t)| ≤ M) (N : ℕ) :
    ∀ s, a ≤ s → ∀ t ∈ Icc 0 Real.pi, |QQ lam a G (N + 1) (s, t) - QQ lam a G N (s, t)| ≤
      M * (((|(lam : ℝ)| + Real.exp (-a)) * Real.pi * (Real.exp (-a) - Real.exp (-s))) ^ N / N.factorial) := by
  set c := |(lam : ℝ)| + Real.exp (-a) with hc
  have hc0 : 0 < c := by positivity
  induction N with
  | zero => intro s hs t ht; simpa [QQ] using h1 s hs t ht
  | succ N ih =>
    intro s hs t ht
    have hA : ContDiff ℝ ∞ fun p => (G p - rightV lam p * QQ lam a G (N + 1) p) / 2 := (hG.sub ((contDiff_rightV lam).mul (contDiff_QQ hG _))).div_const 2
    have hB : ContDiff ℝ ∞ fun p => (G p - rightV lam p * QQ lam a G N p) / 2 := (hG.sub ((contDiff_rightV lam).mul (contDiff_QQ hG _))).div_const 2
    have hAB : ContDiff ℝ ∞ fun p => -(rightV lam p * (QQ lam a G (N + 1) p - QQ lam a G N p)) / 2 :=
      ((contDiff_rightV lam).mul ((contDiff_QQ hG _).sub (contDiff_QQ hG _))).neg.div_const 2
    have e1 : ∀ s t, P1 a (fun p => (G p - rightV lam p * QQ lam a G (N + 1) p) / 2) (s, t) - P1 a (fun p => (G p - rightV lam p * QQ lam a G N p) / 2) (s, t) =
        P1 a (fun p => -(rightV lam p * (QQ lam a G (N + 1) p - QQ lam a G N p)) / 2) (s, t) := fun s t => by
      have i1 := (hA.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, t))).intervalIntegrable (μ := volume) a s
      have i2 := (hB.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, t))).intervalIntegrable (μ := volume) a s
      simp only [P1]
      exact (intervalIntegral.integral_sub i1 i2).symm.trans (intervalIntegral.integral_congr fun x _ => by simp only [Function.comp]; ring)
    have e2 : QQ lam a G (N + 1 + 1) (s, t) - QQ lam a G (N + 1) (s, t) = DD a (fun p => -(rightV lam p * (QQ lam a G (N + 1) p - QQ lam a G N p)) / 2) (s, t) := by
      have i1 := ((contDiff_P1 a hA).continuous.comp (by fun_prop : Continuous fun x : ℝ => (s, x))).intervalIntegrable (μ := volume) 0 t
      have i2 := ((contDiff_P1 a hB).continuous.comp (by fun_prop : Continuous fun x : ℝ => (s, x))).intervalIntegrable (μ := volume) 0 t
      show DD a _ (s, t) - DD a _ (s, t) = _
      simp only [DD]
      exact (intervalIntegral.integral_sub i1 i2).symm.trans (intervalIntegral.integral_congr fun x _ => e1 s x)
    rw [e2]
    let φ : ℝ → ℝ := fun s => M / Real.pi * ((c * Real.pi * (Real.exp (-a) - Real.exp (-s))) ^ (N + 1) / (N + 1).factorial)
    let φ' : ℝ → ℝ := fun s => M / Real.pi * ((c * Real.pi * (Real.exp (-a) - Real.exp (-s))) ^ N / N.factorial * (c * Real.pi * Real.exp (-s)))
    have d1 : ∀ s, HasDerivAt φ (φ' s) s := fun s => by
      have := ((((((hasDerivAt_neg s).exp.const_sub (Real.exp (-a))).const_mul (c * Real.pi)).pow (N + 1)).div_const ((N + 1).factorial : ℝ)).const_mul (M / Real.pi))
      refine this.congr_deriv ?_
      have hn : (N.factorial : ℝ) ≠ 0 := by positivity
      have hn1 : (N : ℝ) + 1 ≠ 0 := by positivity
      simp only [φ', Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp
    have hb : ∀ t ∈ Icc 0 Real.pi, |P1 a (fun p => -(rightV lam p * (QQ lam a G (N + 1) p - QQ lam a G N p)) / 2) (s, t)| ≤ φ s := fun t ht => by
      refine abs_P1_le hAB.continuous d1 (by simp only [φ']; fun_prop) (by simp [φ]) (fun s hs => ?_) hs
      have h3 : 0 ≤ Real.exp (-a) - Real.exp (-s) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
      have h4 := mul_le_mul (abs_rightV_le lam hs t) (ih s hs t ht) (abs_nonneg _) (by positivity)
      rw [← hc] at h4
      rw [abs_div, abs_neg, abs_mul, abs_two]
      calc _ ≤ |rightV lam (s, t)| * |QQ lam a G (N + 1) (s, t) - QQ lam a G N (s, t)| := half_le_self (by positivity)
        _ ≤ _ := h4
        _ = φ' s := by simp only [φ']; field_simp
    refine (abs_DD_le hb ht).trans (le_of_eq ?_)
    simp only [φ]; field_simp

end PrescribedMean.Right
