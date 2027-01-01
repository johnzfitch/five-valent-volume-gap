/-
Theorem 8.1, right end, part 5: the solutions with a given mean `J(s)`. `P l` is `(-σu/2)^(l-k) J` up to `∫ u^d |J|`; below the support of `J` it is `Λ` times a fixed profile up to a factor `u`; and two
solutions with the same `Λ` differ by `∫ u^(d+1) |J|` only.
-/
import WaveTransform.RemainEvo

namespace WaveTransform.RComp

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right RTow REvo

variable {σ : ℝ} {k : ℕ}

/-- A source and its mean. -/
structure Src (σ : ℝ) (k : ℕ) (J : ℝ → ℝ) (S : ℝ) (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  zero : ∀ y ≤ xx S, g y = 0
  Jc : Continuous J
  J0 : ∀ s, S ≤ s → J s = 0
  mean : ∀ s, mn σ k g 0 (xx s) = Real.pi * J s

theorem exists_S (hσ : |σ| = 1) (k : ℕ) {J : ℝ → ℝ} (hJ : Continuous J) {S : ℝ} (h0 : ∀ s, S ≤ s → J s = 0) : ∃ g, Src σ k J S g := by
  obtain ⟨g, h1, h2, h3⟩ := RVolt.exists_src hσ k (hJ.const_mul Real.pi) (S := S) fun s hs => by rw [h0 s hs, mul_zero]
  exact ⟨g, h1, h2, hJ, h0, h3⟩

/-- The coefficient of the equation. -/
noncomputable def co (σ : ℝ) (l : ℕ) (s v : ℝ) : ℝ := uu s / 4 * (uu s * v - 2 * σ * l)

theorem Q_s (hσ : |σ| = 1) {g : ℝ → ℝ} (hg : Continuous g) (l : ℕ) (s v : ℝ) : HasDerivAt (fun s => Q σ l g (uu s) (xx s) v) (-(co σ l s v * P σ l g (uu s) (xx s) v)) s := by
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hd : ∀ s y, HasDerivAt (fun s => TT σ 0 1 l (uu s) v (xx s - y) * g y) (uu s * (uu s * v - 2 * σ * l) * (TT σ 1 0 l (uu s) v (xx s - y) * g y)) s := fun s y => by
    have hF := (TT_pair (σ := σ) 0 1 l (uu s) v (xx s - y))
    have := (hF.comp_hasDerivAt s ((uu_deriv s).prodMk ((xx_deriv s).sub_const y))).mul_const (g y)
    refine this.congr_deriv ?_
    have h := TT_eq (σ := σ) hσ2 1 l (uu s) v (xx s - y)
    simp only [ContinuousLinearMap.coprod_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, zero_add]
    rw [sub_self] at h
    linear_combination (uu s * g y) * h
  have hu := continuous_uu; have hx := continuous_xx
  have hc : ∀ ν j, Continuous fun p : ℝ × ℝ => TT σ ν j l (uu p.1) v (xx p.1 - p.2) * g p.2 := fun ν j =>
    ((continuous_TT l ν j).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (uu p.1, v, xx p.1 - p.2))).mul (hg.comp continuous_snd)
  have h := leib (K := fun s y => TT σ 0 1 l (uu s) v (xx s - y) * g y) (K' := fun s y => uu s * (uu s * v - 2 * σ * l) * (TT σ 1 0 l (uu s) v (xx s - y) * g y)) (hc 0 1)
    ((by fun_prop : Continuous fun p : ℝ × ℝ => uu p.1 * (uu p.1 * v - 2 * σ * l)).mul (hc 1 0)) hd (xx_deriv s) 0
  have e : (fun s => Q σ l g (uu s) (xx s) v) = fun s => 1 / 4 * ∫ y in (0 : ℝ)..xx s, TT σ 0 1 l (uu s) v (xx s - y) * g y := funext fun s => Q_eq hg l _ _ _
  rw [e]
  refine (h.const_mul (1 / 4)).congr_deriv ?_
  have h5 := TT_diag' (σ := σ) hσ2 l (uu s) v
  rw [intervalIntegral.integral_const_mul, P, sub_self, co]
  linear_combination (-(uu s / 4) * g (xx s)) * h5

theorem P_joint {g : ℝ → ℝ} (hg : Continuous g) (l : ℕ) : Continuous fun p : ℝ × ℝ => P σ l g (uu p.1) (xx p.1) p.2 := by
  have hu := continuous_uu; have hx := continuous_xx
  exact (by fun_prop : Continuous fun p : ℝ × ℝ => (-σ * uu p.1 / 2) ^ l * g (xx p.1)).sub (continuous_moving (K := fun p y => TT σ 1 0 l (uu p.1) p.2 (xx p.1 - y) * g y)
    (((continuous_TT l 1 0).comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (uu p.1.1, p.1.2, xx p.1.1 - p.2))).mul (hg.comp continuous_snd)) 0)

theorem Q_joint {g : ℝ → ℝ} (hg : Continuous g) (l : ℕ) : Continuous fun p : ℝ × ℝ => Q σ l g (uu p.1) (xx p.1) p.2 := by
  have hu := continuous_uu
  exact (P_joint hg _).add ((by fun_prop : Continuous fun p : ℝ × ℝ => σ * uu p.1 / 2).mul (P_joint hg _))

theorem P_far {g : ℝ → ℝ} {S : ℝ} (h0 : ∀ y ≤ xx S, g y = 0) (l : ℕ) {s : ℝ} (hs : S ≤ s) (v : ℝ) : P σ l g (uu s) (xx s) v = 0 := by
  have hx := xx_anti hs
  rw [P, h0 _ hx, intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => ?_]
  · simp
  · rw [uIcc_of_le (xx_pos s).le] at hy
    simp only; rw [h0 y (hy.2.trans hx), mul_zero]

theorem Q_far {g : ℝ → ℝ} {S : ℝ} (h0 : ∀ y ≤ xx S, g y = 0) (l : ℕ) {s : ℝ} (hs : S ≤ s) (v : ℝ) : Q σ l g (uu s) (xx s) v = 0 := by
  rw [Q, P_far h0 _ hs, P_far h0 _ hs]; ring

/-- The leading part of `co σ l (-σu/2)^(l-k)`: a function of `u` times a function of `v`. -/
noncomputable def qc (σ : ℝ) (k : ℕ) (s : ℝ) : ℝ := if k = 0 then uu s ^ 2 / 4 else -(σ * k * uu s / 2)

noncomputable def el (k l : ℕ) (v : ℝ) : ℝ := if k = 0 then (if l = 0 then v else if l = 1 then 1 else 0) else (if l = k then 1 else 0)

/-- The exponent. -/
def dd (k : ℕ) : ℕ := if k = 0 then 2 else 1

theorem dd_le (k : ℕ) : dd k ≤ 2 := by rw [dd]; split_ifs <;> omega

theorem el_le (k l : ℕ) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) : |el k l v| ≤ 1 := by
  rw [el]; split_ifs <;> first | exact abs_le.2 hv | simp

theorem qc_cont (σ : ℝ) (k : ℕ) : Continuous (qc σ k) := by
  have hu := continuous_uu
  by_cases h : k = 0
  · simp only [funext fun s => show qc σ k s = uu s ^ 2 / 4 from by rw [qc]; exact ite_eq_left h]; fun_prop
  · simp only [funext fun s => show qc σ k s = -(σ * k * uu s / 2) from by rw [qc]; exact ite_eq_right h]; fun_prop

theorem qc_le (hσ : |σ| = 1) (k : ℕ) (s : ℝ) : |qc σ k s| ≤ (k + 1) * uu s ^ dd k := by
  have hu := uu_pos s
  rw [qc, dd]; split_ifs with h
  · rw [h, abs_of_nonneg (by positivity)]; push_cast; nlinarith [sq_nonneg (uu s)]
  · rw [abs_neg, abs_div, abs_mul, abs_mul, hσ, one_mul, abs_two, abs_of_pos hu, abs_of_nonneg (Nat.cast_nonneg k), pow_one]
    have : 0 ≤ (k : ℝ) * uu s := by positivity
    linarith

theorem co_le (hσ : |σ| = 1) (l : ℕ) {s v B : ℝ} (hB : uu s ≤ B) (hv : v ∈ Icc (-1 : ℝ) 1) : |co σ l s v| ≤ (B + 2 * l + 1) * uu s := by
  have hu := uu_pos s
  have h1 : |uu s * v| ≤ uu s := by rw [abs_mul, abs_of_pos hu]; exact mul_le_of_le_one_right hu.le (abs_le.2 hv)
  have h2 : |2 * σ * l| = 2 * l := by rw [abs_mul, abs_mul, hσ, abs_two, mul_one, abs_of_nonneg (Nat.cast_nonneg l)]
  rw [co, abs_mul, abs_of_pos (by positivity : 0 < uu s / 4)]
  have h3 := abs_sub (uu s * v) (2 * σ * l)
  have h4 : |uu s * v - 2 * σ * l| ≤ B + 2 * l := by linarith
  have h5 : (0 : ℝ) ≤ B + 2 * l := (abs_nonneg _).trans h4
  calc _ ≤ uu s / 4 * (B + 2 * l) := by gcongr
    _ ≤ _ := by nlinarith

/-- The leading part, with the error. -/
theorem lead (k : ℕ) {B : ℝ} (hB : 0 ≤ B) (l : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (σ s v : ℝ), |σ| = 1 → uu s ≤ B → v ∈ Icc (-1 : ℝ) 1 → k ≤ l →
    |co σ l s v * (-σ * uu s / 2) ^ (l - k) - qc σ k s * el k l v| ≤ C * uu s ^ (dd k + 1) := by
  refine ⟨(B + 2 * l + 1) * (1 + B) ^ (l + 2), by positivity, fun σ s v hσ hs hv hkl => ?_⟩
  have hu := uu_pos s
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hv1 := abs_le.2 hv
  have hc1 : (1 : ℝ) ≤ (B + 2 * l + 1) * (1 + B) ^ (l + 2) := one_le_mul_of_one_le_of_one_le (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
                                                                                                 linarith) (one_le_pow₀ (by linarith))
  have gen : ∀ n, n ≤ l → dd k ≤ n → |co σ l s v * (-σ * uu s / 2) ^ n| ≤ (B + 2 * l + 1) * (1 + B) ^ (l + 2) * uu s ^ (dd k + 1) := fun n hn hd => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
    have hb : |-σ * uu s / 2| ≤ uu s := by rw [abs_div, abs_mul, abs_neg, hσ, one_mul, abs_two, abs_of_pos hu]; linarith
    rw [abs_mul, abs_pow]
    calc _ ≤ (B + 2 * l + 1) * uu s * (uu s ^ (dd k) * (1 + B) ^ (l + 2)) := by
          refine mul_le_mul (co_le hσ l hs hv) ?_ (by positivity) (by positivity)
          rw [pow_add]
          refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb _) ?_ (by positivity) (by positivity)
          exact (pow_le_pow_left₀ (abs_nonneg _) (hb.trans (by linarith : uu s ≤ 1 + B)) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
      _ = _ := by rw [pow_succ]; ring
  by_cases hk : k = 0
  · subst hk
    have hdd : dd 0 = 2 := rfl
    rw [Nat.sub_zero, show qc σ 0 s = uu s ^ 2 / 4 from rfl]
    match l with
    | 0 =>
      rw [show el 0 0 v = v from rfl, pow_zero, co]
      push_cast
      rw [show uu s / 4 * (uu s * v - 2 * σ * 0) * 1 - uu s ^ 2 / 4 * v = 0 by ring, abs_zero]; positivity
    | 1 =>
      rw [show el 0 1 v = 1 from rfl, co, pow_one]
      push_cast
      have e : uu s / 4 * (uu s * v - 2 * σ * 1) * (-σ * uu s / 2) - uu s ^ 2 / 4 * 1 = -(σ * v / 8) * uu s ^ 3 := by linear_combination (uu s ^ 2 / 4) * hσ2
      rw [e, abs_mul, abs_of_pos (pow_pos hu 3), abs_neg, abs_div, abs_mul, hσ, one_mul, hdd]
      push_cast at hc1
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    | l + 2 =>
      rw [show el 0 (l + 2) v = 0 from by simp [el], mul_zero, sub_zero]
      exact gen (l + 2) le_rfl (by rw [hdd]; omega)
  · have hdd : dd k = 1 := ite_eq_right hk
    have hq : qc σ k s = -(σ * k * uu s / 2) := ite_eq_right hk
    by_cases hl : l = k
    · subst hl
      have he : el l l v = 1 := by simp [el, hk]
      rw [he, hq, Nat.sub_self, pow_zero, co, hdd, show uu s / 4 * (uu s * v - 2 * σ * l) * 1 - -(σ * l * uu s / 2) * 1 = v / 4 * uu s ^ 2 by ring, abs_mul, abs_of_pos (pow_pos hu 2), abs_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    · have he : el k l v = 0 := by simp [el, hk, hl]
      rw [he, mul_zero, sub_zero]
      exact gen (l - k) (by omega) (by rw [hdd]; omega)

/-- `Q` as an integral from above. -/
theorem Q_int (hσ : |σ| = 1) {g J : ℝ → ℝ} {S : ℝ} (h : Src σ k J S g) (l : ℕ) (r v : ℝ) {S' : ℝ} (hS : S ≤ S') : Q σ l g (uu r) (xx r) v = ∫ s in r..S', co σ l s v * P σ l g (uu s) (xx s) v := by
  have hu := continuous_uu
  have hP := (P_joint (σ := σ) h.cont l).comp (by fun_prop : Continuous fun s : ℝ => (s, v))
  simp only [Function.comp_def] at hP
  have hc : Continuous fun s => co σ l s v * P σ l g (uu s) (xx s) v := by simp only [co]; fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s ∈ uIcc r S') => Q_s hσ h.cont l s v) (hc.neg.intervalIntegrable r S')
  rw [intervalIntegral.integral_neg, Q_far h.zero l hS] at this
  linarith

theorem mean_P {g J : ℝ → ℝ} {S : ℝ} (h : Src σ k J S g) (s : ℝ) : ∫ t in Ioo 0 Real.pi, P σ k g (uu s) (xx s) (-Real.cos t) = Real.pi * J s := by
  rw [← h.mean s, ← mean_ZZ h.cont s]; rfl

end WaveTransform.RComp
