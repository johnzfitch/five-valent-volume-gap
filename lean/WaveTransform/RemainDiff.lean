/-
Theorem 8.1, right end, part 7: two solutions with the same coefficient of the profile differ by `∫ u^(d+1) |J|` only.
-/
import WaveTransform.RemainFine

namespace WaveTransform.RComp

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right RTow REvo

variable {σ : ℝ} {k : ℕ}

theorem Lam_d {J : ℝ → ℝ} (hJ : Continuous J) (S r : ℝ) : HasDerivAt (Lam σ k J S) (-(qc σ k r * J r)) r := by
  have hc : Continuous fun s => qc σ k s * J s := (qc_cont σ k).mul hJ
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem Lam_c {J : ℝ → ℝ} (hJ : Continuous J) (S : ℝ) : Continuous (Lam σ k J S) := continuous_iff_continuousAt.2 fun r => (Lam_d hJ S r).continuousAt

/-- A normalized comparison source. -/
structure Norm (σ : ℝ) (k : ℕ) (s₁ S W : ℝ) (Jm : ℝ → ℝ) (Sm : ℝ) (gm : ℝ → ℝ) : Prop where
  src : Src σ k Jm Sm gm
  le : S ≤ Sm
  zero : ∀ s ≤ S, Jm s = 0
  one : ∀ s ≤ S, Lam σ k Jm Sm s = 1
  bd : ∫ r in s₁..Sm, uu r ^ dd k * |Jm r| ≤ W

set_option maxHeartbeats 1000000 in
theorem diff (k n : ℕ) (s₁ W : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (σ : ℝ) {J g : ℝ → ℝ} {S s : ℝ} {Jm gm : ℝ → ℝ} {Sm : ℝ}, |σ| = 1 → Src σ k J S g → Norm σ k s₁ S W Jm Sm gm → s₁ ≤ s → s ≤ S → ∀ v ∈ Icc (-1 : ℝ) 1,
    |P σ (k + n) g (uu s) (xx s) v - Lam σ k J S s * P σ (k + n) gm (uu s) (xx s) v - bb σ n s * J s| ≤ C * ∫ r in s..S, uu r ^ (dd k + 1) * |J r| := by
  have hu := continuous_uu
  set B := uu s₁
  have hB : 0 ≤ B := (uu_pos s₁).le
  obtain ⟨C, hC, hc⟩ := evo k n hB
  choose D hD hd using fun l => lead k hB l
  choose F hF hf using fun n => fine k n s₁
  set E := ∑ l ∈ Finset.range (k + n + 1), (D l + (k + 1) * F (l - k) * |W|)
  have hE0 : ∀ l, 0 ≤ D l + (k + 1) * F (l - k) * |W| := fun l => by have := hD l; have := hF (l - k); positivity
  have hE : 0 ≤ E := Finset.sum_nonneg fun l _ => hE0 l
  refine ⟨C * E, by positivity, fun σ J g S s Jm gm Sm hσ h hm h1 hs v hv => ?_⟩
  have hJ := h.Jc
  have hqc := qc_cont σ k
  have hL := Lam_c (σ := σ) (k := k) hJ S
  have hS0 : Lam σ k J S S = 0 := by rw [Lam, intervalIntegral.integral_same]
  have hR0 : 0 ≤ ∫ r in s..S, uu r ^ (dd k + 1) * |J r| := intervalIntegral.integral_nonneg hs fun r _ => by have := uu_pos r; positivity
  have key := hc (fun l r v => P σ l g (uu r) (xx r) v - Lam σ k J S r * P σ l gm (uu r) (xx r) v - bb σ (l - k) r * J r) (fun l r v => Q σ l g (uu r) (xx r) v - Lam σ k J S r * Q σ l gm (uu r) (xx r) v)
    σ s S (E * ∫ r in s..S, uu r ^ (dd k + 1) * |J r|) hσ (by positivity) hs (uanti h1)
    (fun l => ((P_joint h.cont l).sub ((hL.comp continuous_fst).mul (P_joint hm.src.cont l))).sub (((bb_cont σ (l - k)).comp continuous_fst).mul (hJ.comp continuous_fst)))
    (fun l => (Q_joint h.cont l).sub ((hL.comp continuous_fst).mul (Q_joint hm.src.cont l)))
    (fun l hl r v => by simp only [Q, show l + 1 - k = l - k + 1 by omega, bb, pow_succ]; ring)
    (fun r hr v hv D hD => osc (f := fun v => P σ k g (uu r) (xx r) v - Lam σ k J S r * P σ k gm (uu r) (xx r) v - bb σ (k - k) r * J r)
      (fun v => ((P_v h.cont k _ _ v).sub ((P_v hm.src.cont k _ _ v).const_mul _)).sub_const _) (by
      have hi : ∀ {g : ℝ → ℝ}, Continuous g → IntegrableOn (fun t => P σ k g (uu r) (xx r) (-Real.cos t)) (Ioo 0 Real.pi) := fun {g} hg => by
        have := (P_joint (σ := σ) hg k).comp (by fun_prop : Continuous fun t : ℝ => (r, -Real.cos t))
        exact (this.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioo_subset_Icc_self
      have i1 := hi h.cont
      have i2 : IntegrableOn (fun t => Lam σ k J S r * P σ k gm (uu r) (xx r) (-Real.cos t)) (Ioo 0 Real.pi) := (hi hm.src.cont).const_mul _
      have i3 : IntegrableOn (fun t => P σ k g (uu r) (xx r) (-Real.cos t) - Lam σ k J S r * P σ k gm (uu r) (xx r) (-Real.cos t)) (Ioo 0 Real.pi) := i1.sub i2
      rw [integral_sub i3 (integrable_const _), integral_sub i1 i2, integral_const_mul, mean_P h, mean_P hm.src, hm.zero r hr.2]; simp [Real.pi_pos.le, bb]) hv hD)
    (fun l hl hl' r hr v hv => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
      simp only [Nat.add_sub_cancel_left]
      have hsr : ∀ r' ∈ Icc r S, uu r' ≤ B := fun r' hr' => uanti (h1.trans (hr.1.trans hr'.1))
      have cb := bb_cont σ i
      have cc := co_cont σ (k + i) v
      have cP := P_at σ h.cont (k + i) v
      have cPm := P_at σ hm.src.cont (k + i) v
      have cQm := Q_at σ hm.src.cont (k + i) v
      have cT : Continuous fun r => P σ (k + i) g (uu r) (xx r) v - Lam σ k J S r * P σ (k + i) gm (uu r) (xx r) v - bb σ i r * J r := by fun_prop
      have c3 : Continuous fun r => co σ (k + i) r v * (P σ (k + i) g (uu r) (xx r) v - Lam σ k J S r * P σ (k + i) gm (uu r) (xx r) v - bb σ i r * J r) := cc.mul cT
      have c4 : Continuous fun r => (co σ (k + i) r v * bb σ i r - qc σ k r * Q σ (k + i) gm (uu r) (xx r) v) * J r := by fun_prop
      have c5 : Continuous fun r => (co σ (k + i) r v * bb σ i r - qc σ k r * Q σ (k + i) gm (uu r) (xx r) v) * J r + co σ (k + i) r v * (P σ (k + i) g (uu r) (xx r) v - Lam σ k J S r * P σ (k + i) gm (uu r) (xx r) v - bb σ i r * J r) := c4.add c3
      have hder : ∀ r, HasDerivAt (fun r => Q σ (k + i) g (uu r) (xx r) v - Lam σ k J S r * Q σ (k + i) gm (uu r) (xx r) v)
          (-((co σ (k + i) r v * bb σ i r - qc σ k r * Q σ (k + i) gm (uu r) (xx r) v) * J r + co σ (k + i) r v * (P σ (k + i) g (uu r) (xx r) v - Lam σ k J S r * P σ (k + i) gm (uu r) (xx r) v - bb σ i r * J r))) r := fun r =>
        ((Q_s hσ h.cont (k + i) r v).sub ((Lam_d hJ S r).mul (Q_s hσ hm.src.cont (k + i) r v))).congr_deriv (by ring)
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s ∈ uIcc r S) => hder s) (c5.neg.intervalIntegrable r S)
      rw [intervalIntegral.integral_neg, hS0, Q_far h.zero _ le_rfl, zero_mul, sub_zero, zero_sub, neg_inj] at hI
      rw [← hI, intervalIntegral.integral_add (c4.intervalIntegrable _ _) (c3.intervalIntegrable _ _)]
      refine (abs_add_le _ _).trans (add_le_add ?_ (bd_int c3 (by fun_prop) hr.2 fun r' hr' => ?_))
      · refine (bd_int (F := fun r' => E * (uu r' ^ (dd k + 1) * |J r'|)) c4 (by fun_prop) hr.2 fun r' hr' => ?_).trans ?_
        · have hu0 := uu_pos r'
          have l1 := hd (k + i) σ r' v hσ (hsr r' hr') hv hl
          rw [Nat.add_sub_cancel_left] at l1
          have l2 : D (k + i) + (k + 1) * F (k + i - k) * |W| ≤ E := Finset.single_le_sum (f := fun l => D l + (k + 1) * F (l - k) * |W|) (fun l _ => hE0 l) (Finset.mem_range.2 (by omega))
          rw [Nat.add_sub_cancel_left] at l2
          have hr1 : s₁ ≤ r' := h1.trans (hr.1.trans hr'.1)
          have cm := hm.src.Jc
          have l3 := hf i σ hσ hm.src hr1 (hr'.2.trans hm.le) (((mono_int (by fun_prop) (fun r => by have := uu_pos r; positivity) hr1).trans hm.bd).trans (le_abs_self W)) v hv
          rw [hm.one r' hr'.2, one_mul] at l3
          have l4 := qc_le hσ k r'
          rw [abs_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [show co σ (k + i) r' v * bb σ i r' - qc σ k r' * Q σ (k + i) gm (uu r') (xx r') v = (co σ (k + i) r' v * (-σ * uu r' / 2) ^ i - qc σ k r' * el k (k + i) v) - qc σ k r' * (Q σ (k + i) gm (uu r') (xx r') v - el k (k + i) v) by rw [bb]; ring]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul (qc σ k r')]
          have hFi := hF i
          calc _ ≤ D (k + i) * uu r' ^ (dd k + 1) + (k + 1) * uu r' ^ dd k * (F i * uu r' * |W|) := add_le_add l1 (mul_le_mul l4 l3 (abs_nonneg _) (by positivity))
            _ = (D (k + i) + (k + 1) * F i * |W|) * uu r' ^ (dd k + 1) := by rw [pow_succ]; ring
            _ ≤ _ := by gcongr
        · rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (mono_int (by fun_prop) (fun r => by have := uu_pos r; positivity) hr.1) hE
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (co_le hσ (k + i) (hsr r' hr') hv) (abs_nonneg _))
  have := (key s ⟨le_rfl, hs⟩ v hv).1
  simp only [Nat.add_sub_cancel_left] at this
  rwa [mul_assoc C]

end WaveTransform.RComp
