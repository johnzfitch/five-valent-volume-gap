/-
Theorem 8.1, right end, part 9: the zero-energy solution of the closed frequency as a limit of zero modes, and the comparison of a lift with a zero mode.
-/
import WaveTransform.RemainSmall

namespace WaveTransform.RComp

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right RTow REvo RLow
open scoped ContDiff

variable {σ : ℝ} {k : ℕ}

theorem prM_lin {g g' : ℝ → ℝ} (hg : Continuous g) (hg' : Continuous g') (a : ℝ) (m : ℕ) : (pr 0)^[m] (fun y => g y - a * g' y) = fun y => (pr 0)^[m] g y - a * (pr 0)^[m] g' y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pr, pr, pr, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((continuous_prM hg m).intervalIntegrable _ _) (((continuous_prM hg' m).const_mul _).intervalIntegrable _ _)]

theorem cut_lin {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {g g' : ℝ → ℝ} (hg : Continuous g) (hg' : Continuous g') (a : ℝ) : cutS k χ (fun y => g y - a * g' y) = fun y => cutS k χ g y - a * cutS k χ g' y := by
  have c : ∀ {g : ℝ → ℝ}, Continuous g → ContDiff ℝ (MM k) fun y => χ y * (pr 0)^[MM k] g y := fun {g} hg => (hχ.of_le (by exact_mod_cast le_top)).mul (contDiff_prM hg _)
  have e : (fun y => χ y * (pr 0)^[MM k] (fun y => g y - a * g' y) y) = (fun y => χ y * (pr 0)^[MM k] g y) - fun y => a * (χ y * (pr 0)^[MM k] g' y) := by
    funext y; rw [prM_lin hg hg']; simp only [Pi.sub_apply]; ring
  funext y
  rw [cutS, e, iteratedDeriv_sub (c hg).contDiffAt (contDiff_const.mul (c hg')).contDiffAt, iteratedDeriv_const_mul_field, cutS, cutS]

theorem z_lin {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {g g' : ℝ → ℝ} (hg : Continuous g) (hg' : Continuous g') (h1 : Continuous (cutS k χ g)) (h2 : Continuous (cutS k χ g')) (a : ℝ) (p : ℝ × ℝ) :
    ZZ σ k (cutS k χ fun y => g y - a * g' y) 0 p = ZZ σ k (cutS k χ g) 0 p - a * ZZ σ k (cutS k χ g') 0 p := by
  rw [cut_lin hχ hg hg']; exact P_lin σ k h1 h2 a _ _ _

/-- The integral with one more factor `u`. -/
theorem more {J : ℝ → ℝ} (hJ : Continuous J) {b S : ℝ} (hbS : b ≤ S) (hb : ∀ s ≤ b, J s = 0) (hS : ∀ s, S ≤ s → J s = 0) (n : ℕ) (s : ℝ) : ∫ r in s..S, uu r ^ (n + 1) * |J r| ≤ uu b * ∫ r in b..S, uu r ^ n * |J r| := by
  have hu := continuous_uu
  refine (supp_int (f := fun r => uu r ^ (n + 1) * |J r|) (by fun_prop) (fun r => by have := uu_pos r; positivity) (fun s hs => by rw [hb s hs, abs_zero, mul_zero]) (fun s hs => by rw [hS s hs, abs_zero, mul_zero]) hbS s S).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hbS ((by fun_prop : Continuous fun r => uu r ^ (n + 1) * |J r|).intervalIntegrable _ _) ((by fun_prop : Continuous fun r => uu b * (uu r ^ n * |J r|)).intervalIntegrable _ _) fun r hr => ?_
  have := uu_pos r
  calc _ ≤ uu r ^ n * uu b * |J r| := by rw [pow_succ]; gcongr; exact uanti hr.1
    _ = _ := by ring

/-- The profile with mean zero. -/
noncomputable def Prf (k : ℕ) (v : ℝ) : ℝ := if k = 0 then v ^ 2 / 2 - 1 / 4 else v

theorem Prf_d (k : ℕ) (v : ℝ) : HasDerivAt (Prf k) (el k k v) v := by
  by_cases h : k = 0
  · subst h
    have e : Prf 0 = fun v => v ^ 2 / 2 - 1 / 4 := by funext v; simp [Prf]
    rw [e, show el 0 0 v = v from rfl]
    exact (((hasDerivAt_pow 2 v).div_const 2).sub_const _).congr_deriv (by simp)
  · have e : Prf k = fun v => v := by funext v; simp [Prf, h]
    rw [e, show el k k v = 1 by simp [el, h]]; exact hasDerivAt_id v

theorem Prf_cos (k : ℕ) (t : ℝ) : Prf k (-Real.cos t) = (if k = 0 then 1 / 4 else -1) * Real.cos (dd k * t) := by
  by_cases h : k = 0
  · simp only [Prf, dd, h, ite_true]; push_cast; rw [Real.cos_two_mul]; ring
  · simp [Prf, dd, h]

theorem Prf_mean (k : ℕ) : ∫ t in Ioo 0 Real.pi, Prf k (-Real.cos t) = 0 := by
  simp only [Prf_cos]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hd : (dd k : ℝ) ≠ 0 := by rw [dd]; split_ifs <;> norm_num
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hd, integral_cos, mul_zero, Real.sin_zero, Real.sin_nat_mul_pi]; simp

/-- The weight. -/
noncomputable def om (s₂ s : ℝ) : ℝ := if s ≤ s₂ then (xx s)⁻¹ else 1

theorem om_pos (s₂ s : ℝ) : 0 < om s₂ s := by rw [om]; split_ifs; exacts [inv_pos.2 (xx_pos s), one_pos]

theorem om_low {s₂ s : ℝ} (h : s ≤ s₂) : om s₂ s = (xx s)⁻¹ := ite_eq_left h

theorem om_high {s₂ s : ℝ} (h : s₂ < s) : om s₂ s = 1 := ite_eq_right (not_le.2 h)

set_option maxHeartbeats 1000000 in
/-- The comparison: `G` is a limit of zero modes, and the lift of `J` is `-Λ G` up to a zero mode and a small error. -/
theorem hat (hσ : |σ| = 1) (k : ℕ) {s₁ s₂ : ℝ} (hs : s₁ < s₂) : ∃ (G : ℝ × ℝ → ℝ) (z : ℕ → ℝ × ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ n, ∃ g, Continuous g ∧ MemLp (ZZ σ k g 0) 2 μc ∧ z n = ZZ σ k g 0) ∧ (∀ (n : ℕ) p, p.1 ≤ s₂ + n → |z n p - G p| ≤ C * uu (s₂ + n) * om s₂ p.1) ∧
    (∀ p, s₂ ≤ p.1 → |G p - Prf k (-Real.cos p.2)| ≤ C * uu p.1) ∧
    ∀ {J : ℝ → ℝ} {S b : ℝ}, Continuous J → s₂ ≤ b → b ≤ S → (∀ s ≤ b, J s = 0) → (∀ s, S ≤ s → J s = 0) → ∃ g, Continuous g ∧ MemLp (ZZ σ k g 0) 2 μc ∧
      (∀ p, s₂ ≤ p.1 → |J p.1 + Lam σ k J S p.1 * G p - ZZ σ k g 0 p| ≤ C * abs (∫ r in p.1..S, uu r ^ (dd k + 1) * |J r|) ∧ (S ≤ p.1 → ZZ σ k g 0 p = 0)) ∧
      (∀ p, p.1 ≤ s₂ → |Lam σ k J S b * G p - ZZ σ k g 0 p| ≤ C * (uu b * ∫ r in b..S, uu r ^ dd k * |J r|) * (xx p.1)⁻¹) ∧
      ∀ s ≥ s₂, ∫ t in Ioo 0 Real.pi, ZZ σ k g 0 (s, t) = Real.pi * J s := by
  have hu := continuous_uu
  obtain ⟨χ, hχ, C, hC, hz, hsm⟩ := small hσ k hs
  obtain ⟨D, hD, hd⟩ := diff k 0 s₁ 4
  obtain ⟨F, hF, hf⟩ := fine k 0 s₁
  choose Jm gm hN using fun n : ℕ => exists_norm hσ k (S := s₂ + n) (s₁ := s₁) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  let z : ℕ → ℝ × ℝ → ℝ := fun n => ZZ σ k (cutS k χ (gm n)) 0
  have hz' := fun n => hz (hN n).src.cont (xx_pos _) (hN n).src.zero
  have hv : ∀ t : ℝ, -Real.cos t ∈ Icc (-1 : ℝ) 1 := fun t => abs_le.1 (abs_cos_neg_le t)
  have rk : ∀ n : ℕ, ∫ r in (s₂ + n)..(s₂ + n + 1), uu r ^ dd k * |Jm n r| ≤ 4 := fun n => by
    have := (hN n).src.Jc
    exact (mono_int (f := fun r => uu r ^ dd k * |Jm n r|) (by fun_prop) (fun r => by have := uu_pos r; positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans (hN n).bd
  -- two members of the sequence
  have cau : ∀ n m : ℕ, n < m → ∀ p : ℝ × ℝ, p.1 ≤ s₂ + n → |z n p - z m p| ≤ 4 * (C + D) * uu (s₂ + n) * om s₂ p.1 := fun n m hnm p hp => by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have hm' : Norm σ k s₁ (s₂ + n + 1) 4 (Jm m) (s₂ + m + 1) (gm m) := (hN m).mono (by linarith)
    have hun := uu_pos (s₂ + n)
    rcases le_or_gt p.1 s₂ with h | h
    · have h1 := hsm (hN n).src hm' (b := s₂ + n) (by linarith) (by linarith) (hN n).zero p h
      rw [(hN n).one _ le_rfl, z_lin hχ (hN n).src.cont (hN m).src.cont (hz' n).1 (hz' m).1, one_mul] at h1
      refine h1.trans ?_
      have h3 : 0 ≤ (xx p.1)⁻¹ := (inv_pos.2 (xx_pos _)).le
      rw [om_low h]
      calc _ ≤ (C + D) * (uu (s₂ + n) * 4) * (xx p.1)⁻¹ := by
            have := rk n
            have h9 : 0 ≤ ∫ r in (s₂ + n)..(s₂ + n + 1), uu r ^ dd k * |Jm n r| := intervalIntegral.integral_nonneg (by linarith) fun r _ => by have := uu_pos r; positivity
            refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left this hun.le) (by positivity) (by positivity)) h3
        _ = _ := by ring
    · have h1 := hd σ hσ (hN n).src hm' (hs.le.trans h.le) (by linarith) _ (hv p.2)
      rw [(hN n).one _ hp, (hN n).zero _ hp, mul_zero, sub_zero, one_mul] at h1
      simp only [z]
      rw [(hz' n).2.2 p h.le, (hz' m).2.2 p h.le, om_high h, mul_one]
      refine h1.trans ?_
      have h2 := more (hN n).src.Jc (by linarith : s₂ + n ≤ s₂ + n + 1) (hN n).zero (hN n).src.J0 (dd k) p.1
      calc _ ≤ D * (uu (s₂ + n) * 4) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (rk n) hun.le)) hD
        _ ≤ (C + D) * (uu (s₂ + n) * 4) := by gcongr; linarith
        _ = _ := by ring
  have ulim : Tendsto (fun n : ℕ => uu (s₂ + n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => s₂ + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).div_const 2
    simpa [uu, Function.comp_def] using h2
  have lim : ∀ p, ∃ L, Tendsto (fun n => z n p) atTop (𝓝 L) := fun p => by
    refine cauchySeq_tendsto_of_complete ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (p.1 - s₂)
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have h1 : Tendsto (fun n : ℕ => 4 * (C + D) * uu (s₂ + n) * om s₂ p.1) atTop (𝓝 0) := by simpa using (ulim.const_mul (4 * (C + D))).mul_const (om s₂ p.1)
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h1.eventually_lt_const hε)
    refine ⟨max n₀ n₁, fun m hm => ?_⟩
    rcases hm.eq_or_lt with h | h
    · rw [← h, dist_self]; exact hε
    · rw [dist_comm, Real.dist_eq]
      refine (cau _ m h p ?_).trans_lt (hn₁ _ (le_max_right _ _))
      have : (n₀ : ℝ) ≤ (max n₀ n₁ : ℕ) := by exact_mod_cast le_max_left _ _
      linarith
  choose G hG using lim
  have cG : ∀ (n : ℕ) p, p.1 ≤ s₂ + n → |z n p - G p| ≤ 4 * (C + D) * uu (s₂ + n) * om s₂ p.1 := fun n p hp =>
    le_of_tendsto ((hG p).const_sub (z n p)).abs (by filter_upwards [eventually_gt_atTop n] with m hm using cau n m hm p hp)
  have hCD : 0 ≤ 4 * (C + D) := by positivity
  refine ⟨G, z, 4 * (C + D) + 8 * F, by positivity, fun n => ⟨_, (hz' n).1, (hz' n).2.1, rfl⟩, fun n p hp => (cG n p hp).trans ?_, fun p hp => ?_, fun {J S b} hJ hb hbS hJb hJS => ?_⟩
  · have := uu_pos (s₂ + n); have := om_pos s₂ p.1
    gcongr; linarith
  · have hup := uu_pos p.1
    refine le_of_tendsto ((hG p).sub_const _).abs ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (p.1 - s₂)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hnr : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    have hpn : p.1 ≤ s₂ + n := by linarith
    simp only [z]; rw [(hz' n).2.2 p hp]
    have cJ := (hN n).src.Jc
    have key := osc (f := fun v => P σ k (gm n) (uu p.1) (xx p.1) v - Prf k v) (D := F * uu p.1 * 4) (fun v => (P_v (hN n).src.cont k _ _ v).sub (Prf_d k v)) (by
      have i1 : IntegrableOn (fun t => P σ k (gm n) (uu p.1) (xx p.1) (-Real.cos t)) (Ioo 0 Real.pi) := by
        have := (P_joint (σ := σ) (hN n).src.cont k).comp (by fun_prop : Continuous fun t : ℝ => (p.1, -Real.cos t))
        exact (this.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioo_subset_Icc_self
      have cP : Continuous (Prf k) := continuous_iff_continuousAt.2 fun v => (Prf_d k v).continuousAt
      have i2 : IntegrableOn (fun t => Prf k (-Real.cos t)) (Ioo 0 Real.pi) := ((by fun_prop : Continuous fun t => Prf k (-Real.cos t)).integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioo_subset_Icc_self
      rw [integral_sub i1 i2, mean_P (hN n).src, (hN n).zero _ hpn, Prf_mean]; simp) (hv p.2) fun w hw => by
        have := hf σ hσ (hN n).src (hs.le.trans hp) (hpn.trans (by linarith)) ((mono_int (f := fun r => uu r ^ dd k * |Jm n r|) (by fun_prop) (fun r => by have := uu_pos r; positivity) (hs.le.trans hp)).trans (hN n).bd) w hw
        rwa [(hN n).one _ hpn, one_mul] at this
    refine key.trans ?_
    have : 0 ≤ 4 * (C + D) * uu p.1 := by positivity
    linarith
  · obtain ⟨g, hg⟩ := exists_S hσ k hJ hJS
    have hg' := hz hg.cont (xx_pos _) hg.zero
    refine ⟨_, hg'.1, hg'.2.1, fun p hp => ⟨?_, fun hpS => ?_⟩, fun p hp => ?_, fun s hs' => ?_⟩
    · rw [hg'.2.2 p hp]
      by_cases hpS : p.1 ≤ S
      · have hI : 0 ≤ ∫ r in p.1..S, uu r ^ (dd k + 1) * |J r| := intervalIntegral.integral_nonneg hpS fun r _ => by have := uu_pos r; positivity
        rw [abs_of_nonneg hI]
        obtain ⟨n₀, hn₀⟩ := exists_nat_ge (S - s₂)
        refine le_of_tendsto ((((hG p).const_mul (Lam σ k J S p.1)).const_add (J p.1)).sub_const _).abs ?_
        filter_upwards [eventually_ge_atTop n₀] with n hn
        have hnr : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
        have hn' : S ≤ s₂ + n := by linarith
        have h1 := hd σ hσ hg ((hN n).mono hn') (hs.le.trans hp) hpS _ (hv p.2)
        simp only [z]; rw [(hz' n).2.2 p hp, ← abs_neg]
        have e : -(J p.1 + Lam σ k J S p.1 * ZZ σ k (gm n) 0 p - ZZ σ k g 0 p) = P σ (k + 0) g (uu p.1) (xx p.1) (-Real.cos p.2) - Lam σ k J S p.1 * P σ (k + 0) (gm n) (uu p.1) (xx p.1) (-Real.cos p.2) - bb σ 0 p.1 * J p.1 := by
          simp only [bb, pow_zero, one_mul, add_zero]
          change -(J p.1 + Lam σ k J S p.1 * P σ k (gm n) (uu p.1) (xx p.1) (-Real.cos p.2) - P σ k g (uu p.1) (xx p.1) (-Real.cos p.2)) = _
          ring
        rw [e]
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hI)
      · have hpS := (not_le.1 hpS).le
        have e1 : ZZ σ k g 0 p = 0 := P_far hg.zero k hpS _
        have e2 : Lam σ k J S p.1 = 0 := by
          rw [Lam, intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => by simp only; rw [hJS y (by rw [uIcc_of_ge hpS] at hy; exact hy.1), mul_zero]), intervalIntegral.integral_zero]
        rw [e1, e2, hJS _ hpS]; simp; positivity
    · rw [hg'.2.2 p hp]; exact P_far hg.zero k hpS _
    · obtain ⟨n₀, hn₀⟩ := exists_nat_ge (S - s₂)
      have hub := uu_pos b
      have hI : 0 ≤ ∫ r in b..S, uu r ^ dd k * |J r| := intervalIntegral.integral_nonneg hbS fun r _ => by have := uu_pos r; positivity
      have hxp := inv_pos.2 (xx_pos p.1)
      refine le_of_tendsto (((hG p).const_mul (Lam σ k J S b)).sub_const _).abs ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have hnr : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      have hn' : S ≤ s₂ + n := by linarith
      have h1 := hsm hg ((hN n).mono hn') hb hbS hJb p hp
      rw [z_lin hχ hg.cont (hN n).src.cont hg'.1 (hz' n).1, abs_sub_comm] at h1
      refine h1.trans ?_
      gcongr; linarith
    · rw [← mean_P hg s]
      exact integral_congr_ae (ae_of_all _ fun t => hg'.2.2 (s, t) hs')

end WaveTransform.RComp
