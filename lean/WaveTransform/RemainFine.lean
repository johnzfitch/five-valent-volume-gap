/-
Theorem 8.1, right end, part 6: the three estimates for the solutions with a given mean: the crude one, the profile below the support, and the difference of two solutions.
-/
import WaveTransform.RemainComp

namespace WaveTransform.RComp

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right RTow REvo

variable {σ : ℝ} {k : ℕ}

/-- `(-σu/2)^i`. -/
noncomputable def bb (σ : ℝ) (i : ℕ) (s : ℝ) : ℝ := (-σ * uu s / 2) ^ i

theorem bb_cont (σ : ℝ) (i : ℕ) : Continuous (bb σ i) := by have hu := continuous_uu; simp only [funext fun s => show bb σ i s = (-σ * uu s / 2) ^ i from rfl]; fun_prop

theorem uanti {s s' : ℝ} (h : s ≤ s') : uu s' ≤ uu s := by simp only [uu]; gcongr

theorem co_cont (σ : ℝ) (l : ℕ) (v : ℝ) : Continuous fun s => co σ l s v := by have hu := continuous_uu; simp only [co]; fun_prop

theorem P_at (σ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (l : ℕ) (v : ℝ) : Continuous fun s => P σ l g (uu s) (xx s) v := Continuous.comp (g := fun p : ℝ × ℝ => P σ l g (uu p.1) (xx p.1) p.2) (f := fun s : ℝ => (s, v)) (P_joint hg l) (by fun_prop)

theorem Q_at (σ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (l : ℕ) (v : ℝ) : Continuous fun s => Q σ l g (uu s) (xx s) v := Continuous.comp (g := fun p : ℝ × ℝ => Q σ l g (uu p.1) (xx p.1) p.2) (f := fun s : ℝ => (s, v)) (Q_joint hg l) (by fun_prop)

/-- The integral of an absolute value over a subinterval. -/
theorem mono_int {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ s, 0 ≤ f s) {a b c : ℝ} (hab : a ≤ b) : ∫ s in b..c, f s ≤ ∫ s in a..c, f s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)]
  linarith [intervalIntegral.integral_nonneg (μ := volume) (f := f) hab fun y _ => h0 y]

theorem bd_int {f F : ℝ → ℝ} (hf : Continuous f) (hF : Continuous F) {a b : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, |f s| ≤ F s) : |∫ s in a..b, f s| ≤ ∫ s in a..b, F s :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans (intervalIntegral.integral_mono_on hab (hf.abs.intervalIntegrable _ _) (hF.intervalIntegrable _ _) h)

/-- The crude estimate. -/
theorem crude (k n : ℕ) (s₁ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (σ : ℝ) {J g : ℝ → ℝ} {S s R : ℝ}, |σ| = 1 → Src σ k J S g → s₁ ≤ s → s ≤ S → ∫ r in s..S, uu r ^ dd k * |J r| ≤ R →
    ∀ r ∈ Icc s S, ∀ v ∈ Icc (-1 : ℝ) 1, |P σ (k + n) g (uu r) (xx r) v - bb σ n r * J r| ≤ C * R ∧ |Q σ (k + n) g (uu r) (xx r) v| ≤ C * R := by
  have hu := continuous_uu
  set B := uu s₁
  have hB : 0 ≤ B := (uu_pos s₁).le
  obtain ⟨C, hC, hc⟩ := evo k n hB
  choose D hD hd using fun l => lead k hB l
  set E := ∑ l ∈ Finset.range (k + n + 1), D l
  have hE : 0 ≤ E := Finset.sum_nonneg fun l _ => hD l
  refine ⟨C * (E * B + (k + 1)), by positivity, fun σ J g S s R hσ h h1 hs hR => ?_⟩
  have hJ := h.Jc
  have hR0 : 0 ≤ R := le_trans (intervalIntegral.integral_nonneg hs fun r _ => by have := uu_pos r; positivity) hR
  have key := hc (fun l r v => P σ l g (uu r) (xx r) v - bb σ (l - k) r * J r) (fun l r v => Q σ l g (uu r) (xx r) v) σ s S ((E * B + (k + 1)) * R) hσ (by positivity) hs (uanti h1)
    (fun l => (P_joint h.cont l).sub (((bb_cont σ (l - k)).comp continuous_fst).mul (hJ.comp continuous_fst))) (fun l => Q_joint h.cont l)
    (fun l hl r v => by simp only [Q, show l + 1 - k = l - k + 1 by omega, bb, pow_succ]; ring)
    (fun r hr v hv D hD => osc (f := fun v => P σ k g (uu r) (xx r) v - bb σ (k - k) r * J r) (fun v => (P_v h.cont k _ _ v).sub_const _) (by
      have hi : IntegrableOn (fun t => P σ k g (uu r) (xx r) (-Real.cos t)) (Ioo 0 Real.pi) := by
        have := (P_joint (σ := σ) h.cont k).comp (by fun_prop : Continuous fun t : ℝ => (r, -Real.cos t))
        exact (this.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioo_subset_Icc_self
      rw [integral_sub hi (integrable_const _), mean_P h]; simp [Real.pi_pos.le, bb]) hv hD)
    (fun l hl hl' r hr v hv => by
      have hsr : ∀ r' ∈ Icc r S, uu r' ≤ B := fun r' hr' => uanti (h1.trans (hr.1.trans hr'.1))
      have cT : Continuous fun r => P σ l g (uu r) (xx r) v - bb σ (l - k) r * J r := (P_at σ h.cont l v).sub ((bb_cont σ (l - k)).mul hJ)
      have cb := bb_cont σ (l - k)
      have cc := co_cont σ l v
      have c3 : Continuous fun r' => co σ l r' v * (P σ l g (uu r') (xx r') v - bb σ (l - k) r' * J r') := cc.mul cT
      have e : ∀ r', co σ l r' v * P σ l g (uu r') (xx r') v = co σ l r' v * bb σ (l - k) r' * J r' + co σ l r' v * (P σ l g (uu r') (xx r') v - bb σ (l - k) r' * J r') := fun r' => by ring
      rw [Q_int hσ h l r v le_rfl]
      simp only [e]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun r' => co σ l r' v * bb σ (l - k) r' * J r').intervalIntegrable _ _) (c3.intervalIntegrable _ _)]
      refine (abs_add_le _ _).trans (add_le_add ?_ (bd_int c3 (by fun_prop) hr.2 fun r' hr' => ?_))
      · refine (bd_int (F := fun r' => (E * B + (k + 1)) * (uu r' ^ dd k * |J r'|)) (by fun_prop) (by fun_prop) hr.2 fun r' hr' => ?_).trans ?_
        · have hu0 := uu_pos r'
          have l1 := hd l σ r' v hσ (hsr r' hr') hv hl
          have l2 : D l ≤ E := Finset.single_le_sum (fun l _ => hD l) (Finset.mem_range.2 (by omega))
          have l3 := qc_le hσ k r'
          have l4 := el_le k l hv
          rw [abs_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have l5 : |qc σ k r' * el k l v| ≤ (k + 1) * uu r' ^ dd k := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) l4).trans l3
          have l6 : D l * uu r' ^ (dd k + 1) ≤ E * B * uu r' ^ dd k := by
            rw [pow_succ]
            calc _ ≤ E * (uu r' ^ dd k * B) := by gcongr; exact hsr r' hr'
              _ = _ := by ring
          have l7 := abs_sub_abs_le_abs_sub (co σ l r' v * (-σ * uu r' / 2) ^ (l - k)) (qc σ k r' * el k l v)
          change |co σ l r' v * (-σ * uu r' / 2) ^ (l - k)| ≤ _
          rw [add_mul]; linarith
        · rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left ((mono_int (by fun_prop) (fun r => by have := uu_pos r; positivity) hr.1).trans hR) (by positivity)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (co_le hσ l (hsr r' hr') hv) (abs_nonneg _))
  intro r hr v hv
  have := key r hr v hv
  simp only [Nat.add_sub_cancel_left] at this
  rwa [mul_assoc C]

/-- The coefficient of the profile. -/
noncomputable def Lam (σ : ℝ) (k : ℕ) (J : ℝ → ℝ) (S r : ℝ) : ℝ := ∫ s in r..S, qc σ k s * J s

/-- The profile. -/
theorem fine (k n : ℕ) (s₁ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (σ : ℝ) {J g : ℝ → ℝ} {S s R : ℝ}, |σ| = 1 → Src σ k J S g → s₁ ≤ s → s ≤ S → ∫ r in s..S, uu r ^ dd k * |J r| ≤ R →
    ∀ v ∈ Icc (-1 : ℝ) 1, |Q σ (k + n) g (uu s) (xx s) v - Lam σ k J S s * el k (k + n) v| ≤ C * uu s * R := by
  have hu := continuous_uu
  set B := uu s₁
  have hB : 0 ≤ B := (uu_pos s₁).le
  obtain ⟨C, hC, hc⟩ := crude k n s₁
  obtain ⟨D, hD, hd⟩ := lead k hB (k + n)
  refine ⟨D + (B + 2 * (k + n : ℕ) + 1) * C, by positivity, fun σ J g S s R hσ h h1 hs hR v hv => ?_⟩
  have hJ := h.Jc
  have hR0 : 0 ≤ R := le_trans (intervalIntegral.integral_nonneg hs fun r _ => by have := uu_pos r; positivity) hR
  have hus := uu_pos s
  have hsr : ∀ r' ∈ Icc s S, uu r' ≤ B := fun r' hr' => uanti (h1.trans hr'.1)
  have cT : Continuous fun r => P σ (k + n) g (uu r) (xx r) v - bb σ n r * J r := (P_at σ h.cont (k + n) v).sub ((bb_cont σ n).mul hJ)
  have cb := bb_cont σ n
  have cq := qc_cont σ k
  have cc := co_cont σ (k + n) v
  have e : ∀ r', co σ (k + n) r' v * P σ (k + n) g (uu r') (xx r') v = qc σ k r' * J r' * el k (k + n) v + ((co σ (k + n) r' v * bb σ n r' - qc σ k r' * el k (k + n) v) * J r' + co σ (k + n) r' v * (P σ (k + n) g (uu r') (xx r') v - bb σ n r' * J r')) := fun r' => by ring
  have c3 : Continuous fun r' => co σ (k + n) r' v * (P σ (k + n) g (uu r') (xx r') v - bb σ n r' * J r') := cc.mul cT
  have c4 : Continuous fun r' => (co σ (k + n) r' v * bb σ n r' - qc σ k r' * el k (k + n) v) * J r' + co σ (k + n) r' v * (P σ (k + n) g (uu r') (xx r') v - bb σ n r' * J r') := by fun_prop
  have c2 : Continuous fun r' => (co σ (k + n) r' v * bb σ n r' - qc σ k r' * el k (k + n) v) * J r' := by fun_prop
  rw [Q_int hσ h (k + n) s v le_rfl]
  simp only [e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun r' => qc σ k r' * J r' * el k (k + n) v).intervalIntegrable _ _) (c4.intervalIntegrable _ _), intervalIntegral.integral_mul_const, Lam, add_sub_cancel_left,
    intervalIntegral.integral_add (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _)]
  refine (abs_add_le _ _).trans ?_
  have p1 : |∫ r' in s..S, (co σ (k + n) r' v * bb σ n r' - qc σ k r' * el k (k + n) v) * J r'| ≤ D * uu s * R := by
    refine (bd_int (F := fun r' => D * uu s * (uu r' ^ dd k * |J r'|)) c2 (by fun_prop) hs fun r' hr' => ?_).trans ?_
    · have hu0 := uu_pos r'
      have l1 := hd σ r' v hσ (hsr r' hr') hv (by omega)
      rw [Nat.add_sub_cancel_left] at l1
      rw [abs_mul]
      calc _ ≤ D * uu r' ^ (dd k + 1) * |J r'| := mul_le_mul_of_nonneg_right l1 (abs_nonneg _)
        _ ≤ D * (uu r' ^ dd k * uu s) * |J r'| := by rw [pow_succ]; gcongr; exact uanti hr'.1
        _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hR (by positivity)
  have p2 : |∫ r' in s..S, co σ (k + n) r' v * (P σ (k + n) g (uu r') (xx r') v - bb σ n r' * J r')| ≤ (B + 2 * (k + n : ℕ) + 1) * C * uu s * R := by
    refine (bd_int (F := fun r' => (B + 2 * (k + n : ℕ) + 1) * (C * R) * uu r') c3 (by fun_prop) hs fun r' hr' => ?_).trans ?_
    · have hu0 := uu_pos r'
      rw [abs_mul]
      calc _ ≤ (B + 2 * (k + n : ℕ) + 1) * uu r' * (C * R) := mul_le_mul (co_le hσ (k + n) (hsr r' hr') hv) (hc σ hσ h h1 hs hR r' hr' v hv).1 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul, int_uu]
      calc _ ≤ (B + 2 * (k + n : ℕ) + 1) * (C * R) * uu s := by gcongr; linarith [uu_pos S]
        _ = _ := by ring
  calc _ ≤ D * uu s * R + (B + 2 * (k + n : ℕ) + 1) * C * uu s * R := add_le_add p1 p2
    _ = _ := by ring

end WaveTransform.RComp
