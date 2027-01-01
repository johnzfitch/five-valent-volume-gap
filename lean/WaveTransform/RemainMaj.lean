/-
Theorem 8.1, right end, part 10: the comparison for the shifted profiles, with square integrable majorants.
-/
import WaveTransform.RemainHat

namespace WaveTransform.RMaj

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right RTow REvo RLow RComp RKer RLim RProf
open scoped ContDiff

noncomputable def w (s : ℝ) : ℝ := √(uu s)

theorem w_cont : Continuous w := by have := continuous_uu; exact this.sqrt

theorem w_pos (s : ℝ) : 0 < w s := Real.sqrt_pos.2 (uu_pos s)

theorem w_sq (s : ℝ) : w s ^ 2 = uu s := Real.sq_sqrt (uu_pos s).le

theorem w_anti {s s' : ℝ} (h : s ≤ s') : w s' ≤ w s := Real.sqrt_le_sqrt (uanti h)

theorem w_le (s : ℝ) : w s ≤ Real.exp (-(s / 2)) := by
  refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
  have : Real.exp (-(s / 2)) ^ 2 = Real.exp (-s) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [this, uu]; linarith [Real.exp_pos (-s)]

/-- The shifted profile. -/
noncomputable def JJ (η : ℝ → ℝ) (Y s : ℝ) : ℝ := η (s - Y) / √Real.pi

variable {h : X} {η : ℝ → ℝ} {c e : ℝ}

theorem JJ_cont (P : Prof h η c e) (Y : ℝ) : Continuous (JJ η Y) := by have := P.smooth.continuous; unfold JJ; fun_prop

theorem JJ_low (P : Prof h η c e) (Y : ℝ) : ∀ s ≤ Y, JJ η Y s = 0 := fun s hs => by rw [JJ, P.zero _ fun h => absurd h.1 (not_lt.2 (by linarith [P.pos])), zero_div]

theorem JJ_high (P : Prof h η c e) (Y : ℝ) : ∀ s, Y + e ≤ s → JJ η Y s = 0 := fun s hs => by rw [JJ, P.zero _ fun h => absurd h.2 (not_lt.2 (by linarith)), zero_div]

theorem half (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ {h : X} {η : ℝ → ℝ} {c e : ℝ}, Prof h η c e → ∀ Y s : ℝ, abs (∫ r in s..(Y + e), uu r ^ (n + 1) * |JJ η Y r|) ≤ C * w s * Real.exp (-((n + 1 / 2) * Y)) * ‖h‖ := by
  have ha : (0 : ℝ) < n + 1 / 2 := by positivity
  refine ⟨‖ev ha‖, norm_nonneg _, fun {h η c e} P Y s => ?_⟩
  have cJ := JJ_cont P Y
  have cη := P.smooth.continuous
  have hu := continuous_uu
  by_cases hs : s ≤ Y + e
  · obtain ⟨i1, i2⟩ := REnd.prof_int ha P Y
    have hw := w_pos s
    refine (bd_int (F := fun r => w s * (Real.exp (-((n + 1 / 2) * r)) * |η (r - Y)|)) (by fun_prop) (by fun_prop) hs fun r hr => ?_).trans ?_
    · have hur := uu_pos r
      have hwr := w_pos r
      rw [abs_mul, abs_abs, abs_of_pos (by positivity : 0 < uu r ^ (n + 1)), JJ, abs_div, abs_of_pos (by positivity : 0 < √Real.pi)]
      have h1 : |η (r - Y)| / √Real.pi ≤ |η (r - Y)| := div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three]))
      have h2 : uu r ^ (n + 1) = w r * w r ^ (2 * n + 1) := by rw [← w_sq]; ring
      have h3 : w r ^ (2 * n + 1) ≤ Real.exp (-((n + 1 / 2) * r)) := by
        refine (pow_le_pow_left₀ hwr.le (w_le r) _).trans (le_of_eq ?_)
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h2, ← mul_assoc]
      exact mul_le_mul (mul_le_mul (w_anti hr.1) h3 (by positivity) hw.le) h1 (by positivity) (by positivity)
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hs]
      have := (setIntegral_le_integral (s := Ioc s (Y + e)) i1 (ae_of_all _ fun y => by simp only [Pi.zero_apply]; positivity)).trans i2
      calc _ ≤ w s * (Real.exp (-((n + 1 / 2) * Y)) * (‖ev ha‖ * ‖h‖)) := mul_le_mul_of_nonneg_left this hw.le
        _ = _ := by ring
  · have hs := (not_le.1 hs).le
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => by simp only; rw [JJ_high P Y y (by rw [uIcc_of_ge hs] at hy; exact hy.1), abs_zero, mul_zero]), intervalIntegral.integral_zero, abs_zero]
    have := w_pos s; positivity

/-- The majorant. -/
noncomputable def mm (s : ℝ) : ℝ := if s ≤ 1 then (xx s)⁻¹ else w s

theorem mm_pos (s : ℝ) : 0 < mm s := by rw [mm]; split_ifs; exacts [inv_pos.2 (xx_pos s), w_pos s]

theorem mm_memLp : MemLp mm 2 volume := by
  have h1 := memLp_major 1
  have h2 : MemLp ((Ioi (1 : ℝ)).indicator w) 2 volume := by
    refine (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 ((memLp_two_iff_integrable_sq w_cont.aestronglyMeasurable).2 ?_)
    simp only [w_sq]
    have h3 : IntegrableOn (fun s : ℝ => Real.exp (-1 * s) / 2) (Ioi 1) := (exp_neg_integrableOn_Ioi 1 one_pos).div_const 2
    exact h3.congr (ae_of_all _ fun s => by simp only [uu, neg_one_mul])
  refine (h1.add h2).congr_norm ?_ (ae_of_all _ fun s => ?_)
  · refine (measurable_of_isOpen fun _ hU => ?_).aestronglyMeasurable
    have e : mm = (Iic (1 : ℝ)).piecewise (fun s => (xx s)⁻¹) w := by funext s; simp [mm, piecewise]
    rw [e]
    exact (Measurable.piecewise measurableSet_Iic (continuous_xx.inv₀ fun s => (xx_pos s).ne').measurable w_cont.measurable) hU.measurableSet
  · by_cases hs : s ≤ 1
    · have : ¬1 < s := not_lt.2 hs
      simp [mm, hs, indicator, this]
    · simp [mm, hs, indicator, not_le.1 hs]

theorem mm_cyl : MemLp (fun p : ℝ × ℝ => mm p.1) 2 μc := memLp_fst mm_memLp

theorem Lam_low {σ : ℝ} {k : ℕ} (P : Prof h η c e) {Y s : ℝ} (hs : s ≤ Y) : Lam σ k (JJ η Y) (Y + e) s = Lam σ k (JJ η Y) (Y + e) Y := by
  have hc : Continuous fun s => qc σ k s * JJ η Y s := (qc_cont σ k).mul (JJ_cont P Y)
  rw [Lam, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable s Y) (hc.intervalIntegrable _ _), intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => by
    simp only; rw [JJ_low P Y y (by rw [uIcc_of_le hs] at hy; exact hy.2), mul_zero]), intervalIntegral.integral_zero, zero_add, Lam]

theorem dd_succ (k : ℕ) : ∃ n, dd k = n + 1 := ⟨dd k - 1, by rw [dd]; split_ifs <;> rfl⟩

theorem Lam_le {σ : ℝ} (hσ : |σ| = 1) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ {h : X} {η : ℝ → ℝ} {c e : ℝ}, Prof h η c e → ∀ Y s : ℝ, |Lam σ k (JJ η Y) (Y + e) s| ≤ C * w s * Real.exp (-(((dd k : ℝ) - 1 / 2) * Y)) * ‖h‖ := by
  obtain ⟨n, hn⟩ := dd_succ k
  obtain ⟨C, hC, hc⟩ := half n
  refine ⟨(k + 1) * C, by positivity, fun {h η c e} P Y s => ?_⟩
  have hu := continuous_uu
  have cJ := JJ_cont P Y
  have cq := qc_cont σ k
  have h1 : |Lam σ k (JJ η Y) (Y + e) s| ≤ (k + 1) * abs (∫ r in s..(Y + e), uu r ^ dd k * |JJ η Y r|) := by
    rw [Lam, ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1), ← abs_mul, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_abs_of_norm_le (ae_of_all _ fun r => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (qc_le hσ k r) (abs_nonneg _)
  have h2 := hc P Y s
  rw [← hn] at h2
  rw [show ((dd k : ℝ) - 1 / 2) = n + 1 / 2 by rw [hn]; push_cast; ring]
  calc _ ≤ (k + 1) * (C * w s * Real.exp (-((n + 1 / 2) * Y)) * ‖h‖) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by ring

/-- The comparison function and the two estimates. -/
theorem cmp {σ : ℝ} (hσ : |σ| = 1) (k : ℕ) : ∃ (G : ℝ × ℝ → ℝ) (z : ℕ → ℝ × ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ n, ∃ g, Continuous g ∧ MemLp (ZZ σ k g 0) 2 μc ∧ z n = ZZ σ k g 0) ∧ (∀ (n : ℕ) (p : ℝ × ℝ), p.1 ≤ 1 + n → |z n p - G p| ≤ C * uu (1 + n) * om 1 p.1) ∧
    (∀ p : ℝ × ℝ, 1 ≤ p.1 → |G p - Prf k (-Real.cos p.2)| ≤ C * uu p.1) ∧
    ∀ {h : X} {η : ℝ → ℝ} {c e : ℝ}, Prof h η c e → ∀ Y ≥ 1, ∃ g, Continuous g ∧ MemLp (ZZ σ k g 0) 2 μc ∧
      (∀ p : ℝ × ℝ, |JJ η Y p.1 + Lam σ k (JJ η Y) (Y + e) p.1 * G p - ZZ σ k g 0 p| ≤ C * Real.exp (-(((dd k : ℝ) + 1 / 2) * Y)) * ‖h‖ * mm p.1) ∧
      ∀ p : ℝ × ℝ, |JJ η Y p.1 - ZZ σ k g 0 p| ≤ C * Real.exp (-(Y / 2)) * ‖h‖ * (mm p.1 + |z 0 p|) := by
  obtain ⟨G, z, C, hC, h1, h2, h3, h4⟩ := hat hσ k (zero_lt_one (α := ℝ))
  obtain ⟨n, hn⟩ := dd_succ k
  obtain ⟨A, hA, ha⟩ := half n
  obtain ⟨A', hA', ha'⟩ := half (n + 1)
  obtain ⟨F, hF, hf⟩ := Lam_le hσ k
  have hu1 : uu 1 ≤ 1 := by rw [uu]; linarith [Real.exp_le_one_iff.2 (by norm_num : (-1 : ℝ) ≤ 0)]
  have hd1 : (1 : ℝ) ≤ dd k := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set C₁ := C * (A + A')
  have hC₁ : 0 ≤ C₁ := by positivity
  set C₂ := C₁ + F * (1 + C)
  refine ⟨G, z, C + C₂, by positivity, h1, fun n p hp => (h2 n p hp).trans ?_, fun p hp => (h3 p hp).trans ?_, fun {h η c e} P Y hY => ?_⟩
  · have := uu_pos (1 + (n : ℝ)); have := om_pos 1 p.1
    gcongr; have : 0 ≤ C₂ := by positivity
    linarith
  · have := uu_pos p.1
    gcongr; have : 0 ≤ C₂ := by positivity
    linarith
  have hYe : Y ≤ Y + e := by linarith [P.pos, P.lt]
  obtain ⟨g, g1, g2, g3, g4, -⟩ := h4 (JJ_cont P Y) hY hYe (JJ_low P Y) (JJ_high P Y)
  set Ex := Real.exp (-(((dd k : ℝ) + 1 / 2) * Y))
  have hn0 := norm_nonneg h
  have wY := w_le Y
  have wY0 := w_pos Y
  have key : ∀ p : ℝ × ℝ, |JJ η Y p.1 + Lam σ k (JJ η Y) (Y + e) p.1 * G p - ZZ σ k g 0 p| ≤ C₁ * Ex * ‖h‖ * mm p.1 := fun p => by
    by_cases hp : p.1 ≤ 1
    · rw [JJ_low P Y _ (hp.trans hY), zero_add, Lam_low P (hp.trans hY), mm, ite_eq_left hp]
      refine (g4 p hp).trans ?_
      have hxp := inv_pos.2 (xx_pos p.1)
      have e1 := ha P Y Y
      rw [← hn] at e1
      have e2 : uu Y * ∫ r in Y..(Y + e), uu r ^ dd k * |JJ η Y r| ≤ A * Ex * ‖h‖ := by
        have hub := uu_pos Y
        have e3 : uu Y ≤ Real.exp (-Y) := by rw [uu]; linarith [Real.exp_pos (-Y)]
        calc _ ≤ uu Y * (A * w Y * Real.exp (-((n + 1 / 2) * Y)) * ‖h‖) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans e1) hub.le
          _ ≤ Real.exp (-Y) * (A * Real.exp (-(Y / 2)) * Real.exp (-((n + 1 / 2) * Y)) * ‖h‖) := by gcongr
          _ = A * (Real.exp (-Y) * Real.exp (-(Y / 2)) * Real.exp (-((n + 1 / 2) * Y))) * ‖h‖ := by ring
          _ ≤ _ := by
              rw [← Real.exp_add, ← Real.exp_add]
              have : -Y + -(Y / 2) + -((n + 1 / 2) * Y) ≤ -(((dd k : ℝ) + 1 / 2) * Y) := by rw [hn]; push_cast; linarith
              have := Real.exp_le_exp.2 this
              gcongr
      calc _ ≤ C * (A * Ex * ‖h‖) * (xx p.1)⁻¹ := by gcongr
        _ ≤ C * ((A + A') * Ex * ‖h‖) * (xx p.1)⁻¹ := by gcongr; linarith
        _ = _ := by simp only [C₁]; ring
    · rw [mm, ite_eq_right hp]
      refine (g3 p (not_le.1 hp).le).1.trans ?_
      have e1 := ha' P Y p.1
      rw [hn]
      have hw := w_pos p.1
      calc _ ≤ C * (A' * w p.1 * Real.exp (-(((n + 1 : ℕ) + 1 / 2) * Y)) * ‖h‖) := mul_le_mul_of_nonneg_left e1 hC
        _ = C * (A' * w p.1 * Ex * ‖h‖) := by simp only [Ex]; rw [hn]
        _ ≤ C * ((A + A') * w p.1 * Ex * ‖h‖) := by gcongr; linarith
        _ = _ := by simp only [C₁]; ring
  refine ⟨g, g1, g2, fun p => (key p).trans ?_, fun p => ?_⟩
  · have := mm_pos p.1
    have h5 : C₁ ≤ C + C₂ := by have : 0 ≤ F * (1 + C) := by positivity
                                linarith
    gcongr
  · have hm := mm_pos p.1
    set E₂ := Real.exp (-(Y / 2))
    have hE1 : Ex ≤ E₂ := Real.exp_le_exp.2 (by nlinarith)
    have hE2 : Real.exp (-(((dd k : ℝ) - 1 / 2) * Y)) ≤ E₂ := Real.exp_le_exp.2 (by nlinarith)
    have hL : |Lam σ k (JJ η Y) (Y + e) p.1 * G p| ≤ F * (1 + C) * E₂ * ‖h‖ * (mm p.1 + |z 0 p|) := by
      rw [abs_mul]
      by_cases hp : p.1 ≤ 1
      · rw [Lam_low P (hp.trans hY)]
        have a1 := hf P Y Y
        have a2 : |G p| ≤ (1 + C) * (mm p.1 + |z 0 p|) := by
          have := h2 0 p (by simpa using hp)
          rw [om_low hp, Nat.cast_zero, add_zero] at this
          have hxp := inv_pos.2 (xx_pos p.1)
          have a3 : |G p| ≤ |z 0 p| + C * mm p.1 := by
            have b1 := abs_sub_abs_le_abs_sub (G p) (z 0 p)
            rw [abs_sub_comm] at b1
            have b2 : C * uu 1 * (xx p.1)⁻¹ ≤ C * mm p.1 := by rw [mm, ite_eq_left hp]; gcongr; exact mul_le_of_le_one_right hC hu1
            linarith
          have := abs_nonneg (z 0 p)
          nlinarith [mul_nonneg hC this]
        have a4 : w Y ≤ 1 := wY.trans (Real.exp_le_one_iff.2 (by linarith))
        calc _ ≤ (F * 1 * E₂ * ‖h‖) * ((1 + C) * (mm p.1 + |z 0 p|)) := mul_le_mul (a1.trans (by gcongr)) a2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · have hp1 := (not_le.1 hp).le
        have a1 := hf P Y p.1
        have a2 : |G p| ≤ 1 + C := by
          have b1 := h3 p hp1
          have b2 : |Prf k (-Real.cos p.2)| ≤ 1 := by
            rw [Prf_cos, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (by split_ifs <;> norm_num)
          have b3 := abs_sub_abs_le_abs_sub (G p) (Prf k (-Real.cos p.2))
          have b4 : C * uu p.1 ≤ C := mul_le_of_le_one_right hC ((uanti hp1).trans hu1)
          linarith
        have a5 : w p.1 = mm p.1 := by rw [mm, ite_eq_right hp]
        rw [a5] at a1
        calc _ ≤ (F * mm p.1 * E₂ * ‖h‖) * (1 + C) := mul_le_mul (a1.trans (by gcongr)) a2 (abs_nonneg _) (by positivity)
          _ = F * (1 + C) * E₂ * ‖h‖ * mm p.1 := by ring
          _ ≤ _ := by gcongr; linarith [abs_nonneg (z 0 p)]
    have hK : |JJ η Y p.1 + Lam σ k (JJ η Y) (Y + e) p.1 * G p - ZZ σ k g 0 p| ≤ C₁ * E₂ * ‖h‖ * (mm p.1 + |z 0 p|) := (key p).trans (by gcongr; linarith [abs_nonneg (z 0 p)])
    have e1 : JJ η Y p.1 - ZZ σ k g 0 p = (JJ η Y p.1 + Lam σ k (JJ η Y) (Y + e) p.1 * G p - ZZ σ k g 0 p) - Lam σ k (JJ η Y) (Y + e) p.1 * G p := by ring
    rw [e1]
    refine (abs_sub _ _).trans ((add_le_add hK hL).trans ?_)
    have : 0 ≤ C * E₂ * ‖h‖ * (mm p.1 + |z 0 p|) := by positivity
    calc _ = C₂ * E₂ * ‖h‖ * (mm p.1 + |z 0 p|) := by simp only [C₂]; ring
      _ ≤ _ := by rw [show (C + C₂) * E₂ * ‖h‖ * (mm p.1 + |z 0 p|) = C * E₂ * ‖h‖ * (mm p.1 + |z 0 p|) + C₂ * E₂ * ‖h‖ * (mm p.1 + |z 0 p|) by ring]; linarith

end WaveTransform.RMaj
