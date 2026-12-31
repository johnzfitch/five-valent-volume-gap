/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 3: the continuous phase `Ψ` of the product of
the two solutions. It is strictly increasing in the frequency, starts at zero, and the eigenvalues are
exactly its crossings of `π/2 + π ℤ`.
-/
import SharpHalfGap.PhaseApprox

namespace SharpHalfGap

open Finset Filter Topology

section Wronskian

variable (ρ μ : ℕ → ℝ) (M : ℕ)

lemma sZ_sY_cont (n : ℕ) : Continuous (fun w => sZ ρ μ w n) ∧ Continuous fun w => sY ρ μ w n := by
  induction n with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : Continuous fun w => sY ρ μ w (n + 1) := by simp only [sY_succ]; fun_prop
    exact ⟨by simp only [sZ_succ]; fun_prop, h3⟩

lemma bk_cont (k : ℕ) : Continuous (fun w => (bk ρ μ w M k).1) ∧ Continuous fun w => (bk ρ μ w M k).2 := by
  induction k with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : Continuous fun w => (bk ρ μ w M (k + 1)).1 := by simp only [bk]; fun_prop
    refine ⟨h3, ?_⟩
    simp only [bk]; fun_prop

/-- The Wronskian from the left. -/
lemma wronskian_left (a b : ℝ) (n : ℕ) :
    sZ ρ μ a n * sY ρ μ b n - sY ρ μ a n * sZ ρ μ b n = (b - a) * ∑ i ∈ range n,
      (ρ i * (sZ ρ μ a i * sZ ρ μ b i) + μ i * (sY ρ μ a (i + 1) * sY ρ μ b (i + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ← ih]
    have h1 := sZ_succ (ρ := ρ) (μ := μ) (w := a) n
    have h2 := sZ_succ (ρ := ρ) (μ := μ) (w := b) n
    have h3 := sY_succ (ρ := ρ) (μ := μ) (w := a) n
    have h4 := sY_succ (ρ := ρ) (μ := μ) (w := b) n
    rw [h1, h2, h3, h4]; ring

/-- The Wronskian from the right. -/
lemma wronskian_right (a b : ℝ) {n : ℕ} (hn : n ≤ M) :
    yR ρ μ a M n * zR ρ μ b M n - zR ρ μ a M n * yR ρ μ b M n = (b - a) * ∑ i ∈ Ico n M,
      (ρ i * (zR ρ μ a M i * zR ρ μ b M i) + μ i * (yR ρ μ a M (i + 1) * yR ρ μ b M (i + 1))) := by
  induction hn using Nat.decreasingInduction with
  | self => simp [zR_last]
  | of_succ i hi ih =>
    rw [sum_eq_sum_Ico_succ_bot hi, mul_add, ← ih]
    obtain ⟨h1, h2⟩ := back_step ρ μ a M hi
    obtain ⟨h3, h4⟩ := back_step ρ μ b M hi
    rw [h2, h4, h1, h3]; ring

/-- The end value from both solutions. -/
lemma end_value (w : ℝ) {n : ℕ} (hn : n ≤ M) :
    sZ ρ μ w M = sZ ρ μ w n * yR ρ μ w M n - sY ρ μ w n * zR ρ μ w M n := by
  induction hn using Nat.decreasingInduction with
  | self => rw [zR_last, yR_last]; ring
  | of_succ i hi ih =>
    obtain ⟨h1, h2⟩ := back_step ρ μ w M hi
    have h3 := sZ_succ (ρ := ρ) (μ := μ) (w := w) i
    have h4 := sY_succ (ρ := ρ) (μ := μ) (w := w) i
    rw [ih, h3, h4, h2, h1]; ring

end Wronskian

/-- The product of the two solutions at the matching site. -/
noncomputable def qQ (d M : ℕ) (w : ℝ) : ℂ := vF d M w (Nat.sqrt M) * vR d M w (Nat.sqrt M)

lemma cont_cv {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous fun w => cv (f w) (g w) := by
  have e : (fun w => cv (f w) (g w)) = fun w => (f w : ℂ) + (g w : ℂ) * Complex.I := by
    funext w; apply Complex.ext <;> simp [cv]
  rw [e]
  exact (Complex.continuous_ofReal.comp hf).add ((Complex.continuous_ofReal.comp hg).mul continuous_const)

lemma qQ_cont (d M : ℕ) : Continuous (qQ d M) :=
  (cont_cv (sZ_sY_cont _ _ _).1 (sZ_sY_cont _ _ _).2).mul
    (cont_cv (bk_cont _ _ _ _).2 (bk_cont _ _ _ _).1)

lemma qQ_re (d M : ℕ) (w : ℝ) : (qQ d M w).re = sZ (phRho d M) (phMu d M) w M := by
  rw [end_value _ _ M w (Nat.sqrt_le_self M), qQ, vF, vR, Complex.mul_re]; rfl

lemma qQ_zero (d M : ℕ) : qQ d M 0 = 1 := by
  have h1 : ∀ n, sZ (phRho d M) (phMu d M) 0 n = 1 ∧ sY (phRho d M) (phMu d M) 0 n = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sZ_succ, sY_succ, ih.1, ih.2]; simp
  have h2 : ∀ k, bk (phRho d M) (phMu d M) 0 M k = (0, 1) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [bk, ih]; simp
  rw [qQ, vF, vR, (h1 _).1, (h1 _).2, yR, zR, h2]
  apply Complex.ext <;> simp [cv]

/-- The product turns to the left. -/
lemma qQ_turn {d M : ℕ} (hM : 1 ≤ M) {a : ℝ} (hQ : qQ d M a ≠ 0) :
    ∀ᶠ b in 𝓝[>] a, 0 < ((starRingEnd ℂ) (qQ d M a) * qQ d M b).im := by
  set ρ := phRho d M
  set μ := phMu d M
  set n := Nat.sqrt M with hn
  have hn1 : 1 ≤ n := Nat.le_sqrt.2 (by omega)
  have hnM : n ≤ M := Nat.sqrt_le_self M
  obtain ⟨hV, hR⟩ := mul_ne_zero_iff.1 hQ
  let SL : ℝ → ℝ := fun b => ∑ i ∈ range n,
    (ρ i * (sZ ρ μ a i * sZ ρ μ b i) + μ i * (sY ρ μ a (i + 1) * sY ρ μ b (i + 1)))
  let SR : ℝ → ℝ := fun b => ∑ i ∈ Ico n M,
    (ρ i * (zR ρ μ a M i * zR ρ μ b M i) + μ i * (yR ρ μ a M (i + 1) * yR ρ μ b M (i + 1)))
  let cL : ℝ → ℝ := fun b => sZ ρ μ a n * sZ ρ μ b n + sY ρ μ a n * sY ρ μ b n
  let cR : ℝ → ℝ := fun b => yR ρ μ a M n * yR ρ μ b M n + zR ρ μ a M n * zR ρ μ b M n
  have c1 := fun i => (sZ_sY_cont ρ μ i).1
  have c2 := fun i => (sZ_sY_cont ρ μ i).2
  have c3 : ∀ i, Continuous fun w => zR ρ μ w M i := fun i => (bk_cont ρ μ M (M - i)).1
  have c4 : ∀ i, Continuous fun w => yR ρ μ w M i := fun i => (bk_cont ρ μ M (M - i)).2
  have hcont : Continuous fun b => cL b * SR b + cR b * SL b := by
    refine Continuous.add (Continuous.mul ?_ ?_) (Continuous.mul ?_ ?_)
    · exact (continuous_const.mul (c1 n)).add (continuous_const.mul (c2 n))
    · exact continuous_finsetSum _ fun i _ => (continuous_const.mul (continuous_const.mul (c3 i))).add
        (continuous_const.mul (continuous_const.mul (c4 (i + 1))))
    · exact (continuous_const.mul (c4 n)).add (continuous_const.mul (c3 n))
    · exact continuous_finsetSum _ fun i _ => (continuous_const.mul (continuous_const.mul (c1 i))).add
        (continuous_const.mul (continuous_const.mul (c2 (i + 1))))
  have key : ∀ b, ((starRingEnd ℂ) (qQ d M a) * qQ d M b).im = (b - a) * (cL b * SR b + cR b * SL b) :=
    fun b => by
      have w1 := wronskian_left ρ μ a b n
      have w2 := wronskian_right ρ μ M a b hnM
      have e : ((starRingEnd ℂ) (qQ d M a) * qQ d M b).im =
          cL b * (yR ρ μ a M n * zR ρ μ b M n - zR ρ μ a M n * yR ρ μ b M n) +
          cR b * (sZ ρ μ a n * sY ρ μ b n - sY ρ μ a n * sZ ρ μ b n) := by
        simp only [qQ, vF, vR, cv, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, cL, cR]
        ring
      rw [e, w1, w2]; ring
  have pos : 0 < cL a * SR a + cR a * SL a := by
    have hc1 : 0 ≤ cL a := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hs1 : 0 ≤ SR a := sum_nonneg fun i hi => by
      have := (phRho_pos (d := d) (mem_Ico.1 hi).2).le
      have := (phMu_pos d M i).le
      exact add_nonneg (mul_nonneg ‹_› (mul_self_nonneg _)) (mul_nonneg ‹_› (mul_self_nonneg _))
    have hc2 : 0 < cR a := by
      have h1 : cR a = ‖vR d M a n‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, vR, cv, Complex.normSq_mk]
      rw [h1]; exact pow_pos (norm_pos_iff.2 hR) 2
    have hs2 : 0 < SL a := by
      have hnn : ∀ i ∈ range n, 0 ≤ ρ i * (sZ ρ μ a i * sZ ρ μ a i) +
          μ i * (sY ρ μ a (i + 1) * sY ρ μ a (i + 1)) := fun i hi => by
        have := (phRho_pos (d := d) (show i < M by have := mem_range.1 hi; omega)).le
        have := (phMu_pos d M i).le
        exact add_nonneg (mul_nonneg ‹_› (mul_self_nonneg _)) (mul_nonneg ‹_› (mul_self_nonneg _))
      refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_range.2 (show 0 < n by omega)))
      have h1 := phRho_pos (d := d) (show 0 < M by omega)
      have h2 := (phMu_pos d M 0).le
      simp only [sZ_zero, mul_one]
      exact add_pos_of_pos_of_nonneg h1 (mul_nonneg h2 (mul_self_nonneg _))
    have := mul_nonneg hc1 hs1
    have := mul_pos hc2 hs2
    linarith
  have h1 := (hcont.tendsto a).eventually_const_lt pos
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hab
  rw [key]
  exact mul_pos (sub_pos.2 hab) hb

/-- A continuous function that increases to the right of every point is strictly increasing. -/
lemma strictMonoOn_of_right {f : ℝ → ℝ} {W : ℝ} (hf : ContinuousOn f (Set.Icc 0 W))
    (h : ∀ a, 0 ≤ a → a < W → ∀ᶠ b in 𝓝[>] a, f a < f b) : StrictMonoOn f (Set.Icc 0 W) := by
  intro a ha b hb hab
  by_contra hle
  push Not at hle
  have hsub : Set.Icc a b ⊆ Set.Icc 0 W := Set.Icc_subset_Icc ha.1 hb.2
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab.le) (hf.mono hsub)
  have key : ∀ y ∈ Set.Ico a b, ¬ IsMaxOn f (Set.Icc a b) y := fun y hy hm => by
    have h1 := h y (ha.1.trans hy.1) (hy.2.trans_le hb.2)
    have h2 : Set.Ioo y b ∈ 𝓝[>] y := Ioo_mem_nhdsGT hy.2
    obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
    exact absurd (hm ⟨hy.1.trans hz2.1.le, hz2.2.le⟩) (not_le.2 hz1)
  rcases hx.2.eq_or_lt with rfl | hlt
  · exact key a ⟨le_rfl, hab⟩ fun y hy => (hmax hy).trans hle
  · exact key x ⟨hx.1, hlt⟩ hmax

lemma arg_bound {z : ℂ} {A e : ℝ} (hA : 0 < A) (he : 2 * e ≤ A) (h : ‖z - A‖ ≤ e) :
    0 < z.re ∧ |z.arg| ≤ 2 * e / A := by
  have h1 : |z.re - A| ≤ e := by
    have := (Complex.abs_re_le_norm (z - A)).trans h
    simpa using this
  have h2 : |z.im| ≤ e := by
    have := (Complex.abs_im_le_norm (z - A)).trans h
    simpa using this
  have h3 : A / 2 ≤ z.re := by linarith [(abs_le.1 h1).1]
  have h4 : 0 < z.re := by linarith
  refine ⟨h4, ?_⟩
  have h5 : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h4)
  have h6 : |z.arg| ≤ |z.im| / z.re := by
    have ht := Complex.tan_arg z
    rcases le_total 0 z.arg with h0 | h0
    · rw [abs_of_nonneg h0] at h5 ⊢
      have := Real.le_tan h0 h5
      rw [ht] at this
      exact this.trans (by gcongr; exact le_abs_self _)
    · rw [abs_of_nonpos h0] at h5 ⊢
      have := Real.le_tan (neg_nonneg.2 h0) h5
      rw [Real.tan_neg, ht, ← neg_div] at this
      exact this.trans (by gcongr; exact neg_le_abs _)
  refine h6.trans ?_
  rw [div_le_div_iff₀ h4 hA]
  nlinarith [abs_nonneg z.im]

/-- The limiting phase. -/
noncomputable def phiD (d M : ℕ) (w : ℝ) : ℝ := w * ellD d M + dltD d (w / d)

lemma dltD_cont {d : ℕ} (hd : d = 1 ∨ d = 2) {W : ℝ} :
    ContinuousOn (fun w => dltD d (w / d)) (Set.Icc 0 W) := by
  have hd0 : (0 : ℝ) < d := by rcases hd with rfl | rfl <;> norm_num
  unfold dltD
  refine ContinuousOn.sub (continuousOn_const.mul ?_) (continuousOn_const.mul ?_)
  · exact (sS_continuousOn (W / d)).comp (by fun_prop) fun w hw =>
      ⟨div_nonneg hw.1 hd0.le, by have := hw.2; gcongr⟩
  · exact (sS_continuousOn (2 * (W / d))).comp (by fun_prop) fun w hw =>
      ⟨by have := hw.1; positivity, by have := hw.2; gcongr⟩

/-- **The phase.** -/
theorem phase_lift {W : ℝ} (hW : 0 ≤ W) : ∃ K : ℝ, 0 ≤ K ∧ ∃ M₀ : ℕ, ∀ d M : ℕ, d = 1 ∨ d = 2 → M₀ ≤ M →
    ∃ Ψ : ℝ → ℝ, ContinuousOn Ψ (Set.Icc 0 W) ∧ StrictMonoOn Ψ (Set.Icc 0 W) ∧ Ψ 0 = 0 ∧
      (∀ w ∈ Set.Icc 0 W, |Ψ w - phiD d M w| ≤ K * epsM M) ∧
      ∀ w ∈ Set.Icc 0 W, (sZ (phRho d M) (phMu d M) w M = 0 ↔ Real.cos (Ψ w) = 0) := by
  obtain ⟨K, a₀, hK, ha₀, h⟩ := main_approx hW
  have hlim : Tendsto epsM atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine (h1.comp h2).congr fun M => ?_
    rw [Function.comp_apply, epsM, Real.sqrt_eq_rpow]
  have hev : ∀ᶠ M in atTop, 2 * (K * epsM M) ≤ a₀ := by
    have h1 := (hlim.const_mul K).const_mul 2
    rw [mul_zero, mul_zero] at h1
    exact (h1.eventually_lt_const ha₀).mono fun _ => le_of_lt
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 hev
  refine ⟨2 * K / a₀, by positivity, max M₁ 4, fun d M hd hM => ?_⟩
  have hM4 : 4 ≤ M := (le_max_right _ _).trans hM
  have hMs := hM₁ M ((le_max_left _ _).trans hM)
  have he0 : 0 < epsM M := (sqrt_sizes hM4).2.2.1
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℂ, q = fun w => qQ d M w * Complex.exp ((-phiD d M w : ℝ) * Complex.I) :=
    ⟨_, rfl⟩
  have hb : ∀ w ∈ Set.Icc 0 W, 0 < (q w).re ∧ |(q w).arg| ≤ 2 * K / a₀ * epsM M := fun w hw => by
    obtain ⟨A, hA, h1⟩ := h d M w hd hM4 hw.1 hw.2
    have hA0 : 0 < A := by linarith
    have h2 : ‖q w - A‖ ≤ K * epsM M := by
      have e : q w - A = (qQ d M w - A * Complex.exp ((phiD d M w : ℝ) * Complex.I)) *
          Complex.exp ((-phiD d M w : ℝ) * Complex.I) := by
        rw [hq, sub_mul, mul_assoc (A : ℂ), ← Complex.exp_add]
        rw [show ((phiD d M w : ℝ) : ℂ) * Complex.I + ((-phiD d M w : ℝ) : ℂ) * Complex.I = 0 by
          push_cast; ring, Complex.exp_zero, mul_one]
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact h1
    obtain ⟨h3, h4⟩ := arg_bound hA0 (hMs.trans hA) h2
    refine ⟨h3, h4.trans ?_⟩
    calc _ ≤ 2 * (K * epsM M) / a₀ := by gcongr
      _ = _ := by ring
  have hphi : ContinuousOn (phiD d M) (Set.Icc 0 W) :=
    (continuous_id.mul continuous_const).continuousOn.add (dltD_cont hd)
  have hqc : ContinuousOn q (Set.Icc 0 W) := by
    rw [hq]
    exact (qQ_cont d M).continuousOn.mul (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hphi.neg).mul continuousOn_const))
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun w => phiD d M w + (q w).arg := ⟨_, rfl⟩
  have hΨc : ContinuousOn Ψ (Set.Icc 0 W) := by
    rw [hΨ]
    exact hphi.add fun w hw => (Complex.continuousAt_arg (Or.inl (hb w hw).1)).comp_continuousWithinAt
      (hqc w hw)
  have hpol : ∀ w, qQ d M w = (‖qQ d M w‖ : ℂ) * Complex.exp ((Ψ w : ℝ) * Complex.I) := fun w => by
    have h1 := Complex.norm_mul_exp_arg_mul_I (q w)
    have h2 : ‖q w‖ = ‖qQ d M w‖ := by rw [hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h3 : qQ d M w = q w * Complex.exp ((phiD d M w : ℝ) * Complex.I) := by
      rw [hq, mul_assoc, ← Complex.exp_add]
      rw [show ((-phiD d M w : ℝ) : ℂ) * Complex.I + ((phiD d M w : ℝ) : ℂ) * Complex.I = 0 by
        push_cast; ring, Complex.exp_zero, mul_one]
    conv_lhs => rw [h3, ← h1, h2, mul_assoc, ← Complex.exp_add]
    rw [hΨ]; congr 2; push_cast; ring
  have hne : ∀ w ∈ Set.Icc 0 W, qQ d M w ≠ 0 := fun w hw h0 => by
    have := (hb w hw).1
    rw [hq] at this
    simp [h0] at this
  refine ⟨Ψ, hΨc, strictMonoOn_of_right hΨc fun a ha haW => ?_, ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have haI : a ∈ Set.Icc 0 W := ⟨ha, haW.le⟩
    have h1 := qQ_turn (d := d) (M := M) (by omega) (hne a haI)
    have h2 : Tendsto Ψ (𝓝[>] a) (𝓝 (Ψ a)) := by
      have h3 := (hΨc a haI).mono_left (nhdsWithin_mono a (Set.Ioo_subset_Icc_self (a := a) (b := W) |>.trans
        (Set.Icc_subset_Icc_left ha)))
      rwa [nhdsWithin_Ioo_eq_nhdsGT haW] at h3
    have h4 : ∀ᶠ b in 𝓝[>] a, |Ψ b - Ψ a| < Real.pi := by
      have h5 := (h2.sub_const (Ψ a)).abs
      rw [sub_self, abs_zero] at h5
      exact h5.eventually_lt_const Real.pi_pos
    filter_upwards [h1, h4] with b hb1 hb2
    have e : ((starRingEnd ℂ) (qQ d M a) * qQ d M b).im =
        ‖qQ d M a‖ * ‖qQ d M b‖ * Real.sin (Ψ b - Ψ a) := by
      have e1 : (starRingEnd ℂ) (qQ d M a) * qQ d M b = ((‖qQ d M a‖ * ‖qQ d M b‖ : ℝ) : ℂ) *
          Complex.exp ((Ψ b - Ψ a : ℝ) * Complex.I) := by
        conv_lhs => rw [hpol a, hpol b]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          show ((Ψ b - Ψ a : ℝ) : ℂ) * Complex.I = (Ψ a : ℂ) * -Complex.I + (Ψ b : ℂ) * Complex.I by
            push_cast; ring, Complex.exp_add]
        push_cast; ring
      rw [e1, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rw [e] at hb1
    by_contra hcon
    push Not at hcon
    have h6 : Real.sin (Ψ b - Ψ a) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [(abs_lt.1 hb2).1])
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ‖qQ d M a‖ * ‖qQ d M b‖) h6
    linarith
  · have h0 : phiD d M 0 = 0 := by simp [phiD, dltD, sS_zero]
    rw [hΨ, hq]; dsimp only; rw [h0, qQ_zero]; simp
  · rw [hΨ]; simpa using (hb w hw).2
  · have h1 : sZ (phRho d M) (phMu d M) w M = ‖qQ d M w‖ * Real.cos (Ψ w) := by
      rw [← qQ_re]
      conv_lhs => rw [hpol w]
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [h1, mul_eq_zero, or_iff_right (norm_ne_zero_iff.2 (hne w hw))]

end SharpHalfGap
