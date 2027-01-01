/-
The right end, part 7: for odd `λ` the wall `t = π` is free, the range is dense, and there are no zero modes.
-/
import PrescribedMean.RightPrim

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {lam : ℤ} {a : ℝ} {G : ℝ × ℝ → ℝ}

theorem zero_wall_fn {S : ℝ} (hS : ∀ p, G p ≠ 0 → |p.1| ≤ S) {s : ℝ} (hs : S < |s|) (t : ℝ) : G (s, t) = 0 := by
  by_contra h; exact absurd (hS _ h) (not_le.2 hs)

/-- The approximate solutions and their derivatives in `t` are bounded. -/
theorem QQ_bdd (hG : ContDiff ℝ ∞ G) {m b : ℝ} (hm : ∀ p, |G p| ≤ m) (hb : ∀ s, b ≤ s → ∀ t, G (s, t) = 0) :
    (∃ M, 0 ≤ M ∧ ∀ s, a ≤ s → ∀ t ∈ Icc 0 Real.pi, |DD a (fun p => G p / 2) (s, t)| ≤ M) ∧
    ∀ N, (∃ M, ∀ s, a ≤ s → ∀ t ∈ Icc 0 Real.pi, |QQ lam a G N (s, t)| ≤ M) ∧
      ∃ B, ∀ s, a ≤ s → ∀ t ∈ Icc 0 Real.pi, |P1 a (fun p => (G p - rightV lam p * QQ lam a G N p) / 2) (s, t)| ≤ B := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  set c := |(lam : ℝ)| + Real.exp (-a) with hc
  have hc0 : 0 < c := by positivity
  have hP : ∀ Q : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Q → ∀ M, 0 ≤ M → (∀ s, a ≤ s → ∀ t ∈ Icc 0 Real.pi, |Q (s, t)| ≤ M) → ∀ s, a ≤ s → ∀ t ∈ Icc 0 Real.pi,
      |P1 a (fun p => (G p - rightV lam p * Q p) / 2) (s, t)| ≤ m * Real.exp b * Real.exp (-a) + c * M * Real.exp (-a) := by
    intro Q hQ M hM hQM s hs t ht
    let φ : ℝ → ℝ := fun s => (m * Real.exp b + c * M) * (Real.exp (-a) - Real.exp (-s))
    have d1 : ∀ s, HasDerivAt φ ((m * Real.exp b + c * M) * Real.exp (-s)) s := fun s => by
      refine (((hasDerivAt_neg s).exp.const_sub (Real.exp (-a))).const_mul _).congr_deriv (by ring)
    have := abs_P1_le (a := a) (f := fun p => (G p - rightV lam p * Q p) / 2) ((hG.sub ((contDiff_rightV lam).mul hQ)).div_const 2).continuous d1 (by fun_prop) (by simp [φ])
      (t := t) (fun s hs => by
        have h1 : |G (s, t)| ≤ m * Real.exp b * Real.exp (-s) := by
          by_cases h : b ≤ s
          · rw [hb s h t, abs_zero]; positivity
          · refine (hm _).trans ?_
            rw [mul_assoc, ← Real.exp_add]
            exact le_mul_of_one_le_right hm0 (Real.one_le_exp (by linarith))
        have h2 := mul_le_mul (abs_rightV_le lam hs t) (hQM s hs t ht) (abs_nonneg _) (by positivity)
        rw [← hc] at h2
        rw [abs_div, abs_two]
        calc _ ≤ |G (s, t) - rightV lam (s, t) * Q (s, t)| := half_le_self (abs_nonneg _)
          _ ≤ |G (s, t)| + |rightV lam (s, t)| * |Q (s, t)| := by rw [← abs_mul]; exact abs_sub _ _
          _ ≤ _ := by linarith) hs
    refine this.trans ?_
    simp only [φ]
    nlinarith [mul_pos (Real.exp_pos b) (Real.exp_pos (-s)), Real.exp_pos (-s), mul_nonneg hm0 (Real.exp_pos b).le, mul_nonneg hc0.le hM,
      mul_nonneg (add_nonneg (mul_nonneg hm0 (Real.exp_pos b).le) (mul_nonneg hc0.le hM)) (Real.exp_pos (-s)).le]
  have hN : ∀ N, ∃ M, 0 ≤ M ∧ ∀ s, a ≤ s → ∀ t ∈ Icc 0 Real.pi, |QQ lam a G N (s, t)| ≤ M := by
    intro N
    induction N with
    | zero => exact ⟨0, le_rfl, fun _ _ _ _ => by simp [QQ]⟩
    | succ N ih =>
      obtain ⟨M, hM, h⟩ := ih
      exact ⟨Real.pi * (m * Real.exp b * Real.exp (-a) + c * M * Real.exp (-a)), by have := Real.pi_pos; positivity, fun s hs t ht => abs_DD_le (fun t ht => hP _ (contDiff_QQ hG N) M hM h s hs t ht) ht⟩
  refine ⟨?_, fun N => ?_⟩
  · obtain ⟨M, hM, h⟩ := hN 1
    refine ⟨M, hM, fun s hs t ht => ?_⟩
    simpa [QQ] using h s hs t ht
  · obtain ⟨M, hM, h⟩ := hN N
    exact ⟨⟨M, h⟩, _, fun s hs t ht => hP _ (contDiff_QQ hG N) M hM h s hs t ht⟩

/-- A smooth cut-off: `1` for `s ≤ 0`, `0` for `s ≥ 1`. -/
theorem exists_cut : ∃ (χ : ℝ → ℝ) (m : ℝ), ContDiff ℝ ∞ χ ∧ (∀ s ≤ 0, χ s = 1) ∧ (∀ s, 1 ≤ s → χ s = 0) ∧ (∀ s, |χ s| ≤ 1) ∧ ∀ s, |deriv χ s| ≤ m := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (1 - s) := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h0 : ∀ s, 1 ≤ s → Real.smoothTransition (1 - s) = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : ∀ s ≤ (0 : ℝ), Real.smoothTransition (1 - s) = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (h1.continuous_deriv (by simp)).continuousOn
  refine ⟨_, max m 0, h1, h2, h0, fun s => abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (1 - s)], Real.smoothTransition.le_one _⟩, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hm s hs).trans (le_max_left _ _)
  · have : (fun s : ℝ => Real.smoothTransition (1 - s)) =ᶠ[𝓝 s] fun _ => (if s < 0 then 1 else 0 : ℝ) := by
      rcases not_and_or.1 hs with h | h
      · filter_upwards [Iio_mem_nhds (not_le.1 h)] with x hx
        rw [ite_eq_left (not_le.1 h)]; exact h2 x (le_of_lt hx)
      · filter_upwards [Ioi_mem_nhds (not_le.1 h)] with x hx
        rw [ite_eq_right (by linarith [not_le.1 h])]; exact h0 x (le_of_lt hx)
    rw [this.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _

/-- The image of a function that is cut off. -/
theorem endOp_cut {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hG : ContDiff ℝ ∞ G) (N : ℕ) (s t : ℝ) : endOp (rightV lam) (fun p => χ p.1 * QQ lam a G (N + 1) p) (s, t) =
    χ s * (G (s, t) + rightV lam (s, t) * (QQ lam a G (N + 1) (s, t) - QQ lam a G N (s, t))) +
      2 * (deriv χ s * P1 a (fun p => (G p - rightV lam p * QQ lam a G N p) / 2) (s, t)) := by
  have hA : ContDiff ℝ ∞ fun p => (G p - rightV lam p * QQ lam a G N p) / 2 := (hG.sub ((contDiff_rightV lam).mul (contDiff_QQ hG _))).div_const 2
  have e1 : (fun s => deriv (fun t => χ s * QQ lam a G (N + 1) (s, t)) t) = fun s => χ s * P1 a (fun p => (G p - rightV lam p * QQ lam a G N p) / 2) (s, t) :=
    funext fun s => ((DD_t a hA s t).const_mul (χ s)).deriv
  have e2 := (((hχ.differentiable (by simp) s).hasDerivAt).mul (P1_s a hA s t)).deriv
  rw [endOp]
  simp only
  rw [e1]
  erw [e2]
  ring

/-- The slope of the cut-off has a small norm. -/
theorem slope_norm {J : ℝ × ℝ → ℝ} {T R C : ℝ} (hR0 : 0 < R) (hC : 0 ≤ C) (hJ0 : ∀ p : ℝ × ℝ, p.1 ∉ Icc T (T + R) → J p = 0)
    (hJb : ∀ p ∈ cyl univ, |J p| ≤ (Icc T (T + R)).indicator (fun _ => C / R) p.1) : √(∫ p, J p ^ 2 ∂μc) ≤ C * √Real.pi / √R := by
  have h1 : ∫ p, J p ^ 2 ∂μc ≤ (C / R) ^ 2 * (R * Real.pi) := by
    have hi : Integrable (fun p : ℝ × ℝ => (Icc T (T + R)).indicator (fun _ => (C / R) ^ 2) p.1 * (1 : ℝ)) μc := by
      rw [μc_eq]
      exact Integrable.mul_prod (f := (Icc T (T + R)).indicator fun _ => (C / R) ^ 2) (g := fun _ => (1 : ℝ))
        ((integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc) (integrable_const _)
    calc _ ≤ ∫ p : ℝ × ℝ, (Icc T (T + R)).indicator (fun _ => (C / R) ^ 2) p.1 * (1 : ℝ) ∂μc := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _) hi ((ae_restrict_iff' measurableSet_cyl).2 (Eventually.of_forall fun p hp => ?_))
          have := hJb p hp
          simp only
          by_cases hs : p.1 ∈ Icc T (T + R)
          · rw [indicator_of_mem hs] at this ⊢
            rw [mul_one, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
          · rw [hJ0 p hs, indicator_of_notMem hs]; simp
      _ = _ := by
          rw [μc_eq, integral_prod_mul (μ := volume) (ν := volume.restrict (Ioo 0 Real.pi)) ((Icc T (T + R)).indicator fun _ => (C / R) ^ 2) fun _ => (1 : ℝ),
            integral_indicator measurableSet_Icc]
          simp [hR0.le, Real.pi_pos.le]; ring
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hR0.le]
  have hs : √R ≠ 0 := (Real.sqrt_pos.2 hR0).ne'
  field_simp
  rw [Real.sq_sqrt hR0.le]

theorem memLp_exp (T : ℝ) : MemLp (fun p : ℝ × ℝ => (Ioi (-T)).indicator (fun s => Real.exp (-s)) p.1) 2 μc := by
  refine memLp_fst ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 ?_)
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  have : IntegrableOn (fun s : ℝ => Real.exp (-2 * s)) (Ioi (-T)) := integrableOn_exp_mul_Ioi (by norm_num) _
  refine this.congr (Eventually.of_forall fun s => ?_)
  simp only
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- The estimate for a finite cut-off. -/
theorem cut_est (hl : Odd lam) {Z : Cyl univ} (hZ : Z ∈ zeroModes (rightGraph lam)) (hG : ContDiff ℝ ∞ G) {T : ℝ} (hT0 : 0 < T) (hz : ∀ s, T ≤ |s| → ∀ t, G (s, t) = 0) (N : ℕ)
    {P E g : ℝ × ℝ → ℝ} {B : ℝ} (hP : P = P1 (-T) fun p => (G p - rightV lam p * QQ lam (-T) G N p) / 2)
    (hE : E = fun p => rightV lam p * (QQ lam (-T) G (N + 1) p - QQ lam (-T) G N p)) (hB : ∀ s, -T ≤ s → ∀ t ∈ Icc 0 Real.pi, |P (s, t)| ≤ B)
    (hg : MemLp g 2 μc) (hEb : ∀ p ∈ cyl univ, |E p| ≤ g p) {χ : ℝ → ℝ} {m' : ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ s ≤ 0, χ s = 1) (hχ0 : ∀ s, 1 ≤ s → χ s = 0)
    (hχb : ∀ s, |χ s| ≤ 1) (hχ' : ∀ s, |deriv χ s| ≤ m') {R : ℝ} (hR : 1 ≤ R) :
    |∫ p, Z p * G p ∂μc| ≤ ‖Z‖ * √(∫ p, g p ^ 2 ∂μc) + ‖Z‖ * (2 * (m' * B) * √Real.pi / √R) := by
  have hnE : ¬ Even lam := Int.not_even_iff_odd.2 hl
  have hm' : 0 ≤ m' := (abs_nonneg _).trans (hχ' 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (-T) le_rfl 0 ⟨le_rfl, Real.pi_pos.le⟩)
  have hz1 : ∀ s ≤ -T, ∀ t, G (s, t) = 0 := fun s hs => hz s (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hz2 : ∀ s, T ≤ s → ∀ t, G (s, t) = 0 := fun s hs => hz s (hs.trans (le_abs_self s))
  have hPc : Continuous P := hP ▸ (contDiff_P1 _ ((hG.sub ((contDiff_rightV lam).mul (contDiff_QQ hG _))).div_const 2)).continuous
  have hEc : Continuous E := hE ▸ (continuous_rightV lam).mul ((contDiff_QQ hG _).continuous.sub (contDiff_QQ hG _).continuous)
  have hR0 : 0 < R := by linarith
  let ψ : ℝ → ℝ := fun s => χ ((s - T) / R)
  have hψ : ContDiff ℝ ∞ ψ := hχ.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ' : ∀ s, deriv ψ s = deriv χ ((s - T) / R) / R := fun s => by
    have := ((hχ.differentiable (by simp) ((s - T) / R)).hasDerivAt.comp s (((hasDerivAt_id s).sub_const T).div_const R))
    exact this.deriv.trans (by ring)
  have hψ1 : ∀ s ≤ T, ψ s = 1 := fun s hs => hχ1 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hR0.le)
  have hψ0 : ∀ s, T + R ≤ s → ψ s = 0 := fun s hs => hχ0 _ (by rw [le_div_iff₀ hR0]; linarith)
  have hF : IsRightCore (Even lam) (fun p => ψ p.1 * QQ lam (-T) G (N + 1) p) := by
    refine ⟨(hψ.comp contDiff_fst).mul (contDiff_QQ hG _), ⟨T + R, fun s t _ hs => ?_⟩, fun s => by simp only [QQ_wall, mul_zero], fun h => absurd h hnE⟩
    rcases le_abs.1 hs with h | h
    · simp only; rw [hψ0 s h, zero_mul]
    · simp only; rw [QQ_zero hz1 _ s (by linarith), mul_zero]
  let J : ℝ × ℝ → ℝ := fun p => 2 * (deriv ψ p.1 * P p)
  have hψ'0 : ∀ s, T + R < s → deriv ψ s = 0 := fun s hs => by
    have : ψ =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [Ioi_mem_nhds hs] with x hx using hψ0 x (le_of_lt hx)
    rw [this.deriv_eq, deriv_const]
  have hψ'1 : ∀ s, s < T → deriv ψ s = 0 := fun s hs => by
    have : ψ =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [Iio_mem_nhds hs] with x hx using hψ1 x (le_of_lt hx)
    rw [this.deriv_eq, deriv_const]
  have hJc : Continuous J := continuous_const.mul (((hψ.continuous_deriv (by simp)).comp continuous_fst).mul hPc)
  have hJ0 : ∀ p : ℝ × ℝ, p.1 ∉ Icc T (T + R) → J p = 0 := fun p hp => by
    rcases not_and_or.1 hp with h | h
    · simp only [J]; rw [hψ'1 _ (not_le.1 h)]; ring
    · simp only [J]; rw [hψ'0 _ (not_le.1 h)]; ring
  have hJm : MemLp J 2 μc := memLp_of_box (S := T + R) hJc fun p _ hp => hJ0 p fun h => by
    rw [abs_of_nonneg (hT0.le.trans h.1)] at hp; exact absurd h.2 (not_le.2 hp)
  have hJb : ∀ p ∈ cyl univ, |J p| ≤ (Icc T (T + R)).indicator (fun _ => 2 * (m' * B) / R) p.1 := by
    rintro ⟨s, t⟩ hp
    by_cases hs : s ∈ Icc T (T + R)
    · rw [indicator_of_mem hs]
      have h1 := hB s (by linarith [hs.1]) t (Ioo_subset_Icc_self hp.2)
      have h2 := hχ' ((s - T) / R)
      simp only [J]
      rw [abs_mul, abs_mul, hψ', abs_div, abs_two, abs_of_pos hR0]
      calc _ ≤ 2 * (m' / R * B) := by gcongr
        _ = _ := by ring
    · rw [indicator_of_notMem hs, hJ0 _ hs, abs_zero]
  have hJn := slope_norm (C := 2 * (m' * B)) hR0 (by positivity) hJ0 hJb
  let E' : ℝ × ℝ → ℝ := fun p => ψ p.1 * E p
  have hE'c : Continuous E' := (hψ.continuous.comp continuous_fst).mul hEc
  have hE'b : ∀ p ∈ cyl univ, |E' p| ≤ g p := fun p hp => by
    simp only [E']; rw [abs_mul]
    calc _ ≤ 1 * |E p| := by gcongr; exact hχb _
      _ ≤ _ := by rw [one_mul]; exact hEb p hp
  have hE'm : MemLp E' 2 μc := hg.mono hE'c.aestronglyMeasurable ((ae_restrict_iff' measurableSet_cyl).2 (Eventually.of_forall fun p hp =>
    (hE'b p hp).trans (le_abs_self _)))
  have hE'n : √(∫ p, E' p ^ 2 ∂μc) ≤ √(∫ p, g p ^ 2 ∂μc) := by
    refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _) hg.integrable_sq
      ((ae_restrict_iff' measurableSet_cyl).2 (Eventually.of_forall fun p hp => ?_)))
    simp only
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE'b p hp) 2
  have hGm : MemLp G 2 μc := memLp_of_box (S := T) hG.continuous fun p _ hp => hz p.1 hp.le p.2
  have e0 := zeroMode_orth hZ hF
  have e1 : ∀ p, Z p * endOp (rightV lam) (fun p => ψ p.1 * QQ lam (-T) G (N + 1) p) p = Z p * G p + Z p * E' p + Z p * J p := by
    rintro ⟨s, t⟩
    rw [endOp_cut hψ hG N s t]
    have : ψ s * G (s, t) = G (s, t) := by
      by_cases h : s ≤ T
      · rw [hψ1 s h, one_mul]
      · rw [hz2 s (not_le.1 h).le t, mul_zero]
    simp only [E', J, hE, ← hP]
    linear_combination Z (s, t) * this
  simp only [e1] at e0
  have i1 : Integrable (fun p => Z p * G p) μc := (Lp.memLp Z).integrable_mul hGm
  have i2 : Integrable (fun p => Z p * E' p) μc := (Lp.memLp Z).integrable_mul hE'm
  have i3 : Integrable (fun p => Z p * J p) μc := (Lp.memLp Z).integrable_mul hJm
  have i12 : Integrable (fun p => Z p * G p + Z p * E' p) μc := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2] at e0
  have b1 := (abs_pair_le Z hE'm).trans (mul_le_mul_of_nonneg_left hE'n (norm_nonneg _))
  have b2 := (abs_pair_le Z hJm).trans (mul_le_mul_of_nonneg_left hJn (norm_nonneg _))
  have e3 : ∫ p, Z p * G p ∂μc = -(∫ p, Z p * E' p ∂μc) - ∫ p, Z p * J p ∂μc := by linarith
  rw [e3]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]; exact add_le_add b1 b2

/-- For odd `λ` the zero modes are orthogonal to every smooth function with compact support. -/
theorem orth_smooth (hl : Odd lam) {Z : Cyl univ} (hZ : Z ∈ zeroModes (rightGraph lam)) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) : ∫ p, Z p * G p ∂μc = 0 := by
  obtain ⟨m, hm⟩ := hGc.exists_bound_of_continuous hG.continuous
  obtain ⟨S, hS⟩ : ∃ S, ∀ p, G p ≠ 0 → |p.1| ≤ S := by
    obtain ⟨S, hS⟩ := (hGc.isCompact.image continuous_fst).isBounded.exists_norm_le
    exact ⟨S, fun p hp => hS _ ⟨p, subset_tsupport _ hp, rfl⟩⟩
  set T := |S| + 1 with hT
  have hT0 : 0 < T := by positivity
  have hST : S < T := by have := le_abs_self S; linarith
  have hz : ∀ s, T ≤ |s| → ∀ t, G (s, t) = 0 := fun s hs t => zero_wall_fn hS (hST.trans_le hs) t
  have hz1 : ∀ s ≤ -T, ∀ t, G (s, t) = 0 := fun s hs => hz s (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hz2 : ∀ s, T ≤ s → ∀ t, G (s, t) = 0 := fun s hs => hz s (hs.trans (le_abs_self s))
  obtain ⟨⟨M, hM, hM1⟩, hB⟩ := QQ_bdd (lam := lam) (a := -T) hG hm hz2
  obtain ⟨χ, m', hχ, hχ1, hχ0, hχb, hχ'⟩ := exists_cut
  have hm' : 0 ≤ m' := (abs_nonneg _).trans (hχ' 0)
  set c := |(lam : ℝ)| + Real.exp (-(-T)) with hc
  have hc0 : 0 < c := by positivity
  -- the two majorants
  have hexp := memLp_exp T
  set K1 := √(∫ p : ℝ × ℝ, ((Ioi (-T)).indicator (fun s => Real.exp (-s)) p.1) ^ 2 ∂μc)
  have key : ∀ N : ℕ, |∫ p, Z p * G p ∂μc| ≤ ‖Z‖ * (c * (M * ((c * Real.pi * Real.exp T) ^ N / N.factorial)) * K1) := by
    intro N
    set d := M * ((c * Real.pi * Real.exp T) ^ N / N.factorial) with hd
    have hd0 : 0 ≤ d := by have := Real.pi_pos; positivity
    obtain ⟨-, B, hB⟩ := hB N
    set P := P1 (-T) (fun p => (G p - rightV lam p * QQ lam (-T) G N p) / 2) with hP
    set E : ℝ × ℝ → ℝ := fun p => rightV lam p * (QQ lam (-T) G (N + 1) p - QQ lam (-T) G N p) with hE
    have hEb : ∀ p ∈ cyl univ, |E p| ≤ c * d * (Ioi (-T)).indicator (fun s => Real.exp (-s)) p.1 := by
      rintro ⟨s, t⟩ hp
      by_cases hs : -T < s
      · rw [indicator_of_mem (show s ∈ Ioi (-T) from hs)]
        have h1 := QQ_diff (lam := lam) hG hM hM1 N s hs.le t (Ioo_subset_Icc_self hp.2)
        have h2 : |QQ lam (-T) G (N + 1) (s, t) - QQ lam (-T) G N (s, t)| ≤ d := by
          refine h1.trans ?_
          rw [hd, ← hc, neg_neg]
          have h3 : 0 ≤ Real.exp T - Real.exp (-s) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
          have := Real.pi_pos
          gcongr; linarith [Real.exp_pos (-s)]
        have h4 := mul_le_mul (abs_rightV_le lam hs.le t) h2 (abs_nonneg _) (by positivity)
        rw [← hc] at h4
        rw [hE]; simp only; rw [abs_mul]; refine h4.trans (le_of_eq (by ring))
      · rw [hE]; simp only
        rw [QQ_zero hz1 _ s (not_lt.1 hs), QQ_zero hz1 _ s (not_lt.1 hs), indicator_of_notMem (show s ∉ Ioi (-T) from hs)]; simp
    have fin : ∀ R : ℝ, 1 ≤ R → |∫ p, Z p * G p ∂μc| ≤ ‖Z‖ * (c * d * K1) + ‖Z‖ * (2 * (m' * B) * √Real.pi / √R) := by
      intro R hR
      have e : √(∫ p : ℝ × ℝ, (c * d * (Ioi (-T)).indicator (fun s => Real.exp (-s)) p.1) ^ 2 ∂μc) = c * d * K1 := by
        simp only [mul_pow _ (indicator _ _ _)]
        rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [← e]
      exact cut_est hl hZ hG hT0 hz N hP hE hB (hexp.const_mul (c * d)) hEb hχ hχ1 hχ0 hχb hχ' hR
    have ht : Tendsto (fun R : ℝ => ‖Z‖ * (c * d * K1) + ‖Z‖ * (2 * (m' * B) * √Real.pi / √R)) atTop (𝓝 (‖Z‖ * (c * d * K1) + ‖Z‖ * 0)) :=
      tendsto_const_nhds.add ((Real.tendsto_sqrt_atTop.const_div_atTop _).const_mul _)
    rw [mul_zero, add_zero] at ht
    exact ge_of_tendsto ht ((eventually_ge_atTop 1).mono fin)
  have ht : Tendsto (fun N : ℕ => ‖Z‖ * (c * (M * ((c * Real.pi * Real.exp T) ^ N / N.factorial)) * K1)) atTop (𝓝 (‖Z‖ * (c * (M * 0) * K1))) :=
    (((((FloorSemiring.tendsto_pow_div_factorial_atTop _).const_mul M).const_mul c).mul_const K1).const_mul _)
  have := ge_of_tendsto ht (Eventually.of_forall key)
  rw [mul_zero, mul_zero, zero_mul, mul_zero] at this
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

/-- For half-odd common spin there are no zero modes at the right end. -/
theorem no_zeroModes_right (hl : Odd lam) : zeroModes (rightGraph lam) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun Z hZ => ?_
  have hli : LocallyIntegrable (cyl univ |>.indicator Z) volume := by
    have h1 : MemLp ((cyl univ).indicator Z) 2 volume := (memLp_indicator_iff_restrict measurableSet_cyl.nullMeasurableSet).2 (Lp.memLp Z)
    exact h1.locallyIntegrable (by norm_num)
  have h := ae_eq_zero_of_integral_contDiff_smul_eq_zero hli fun g hg hgc => by
    rw [← orth_smooth hl hZ hg hgc, ← integral_indicator measurableSet_cyl]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ cyl univ
    · simp [indicator_of_mem hp, mul_comm]
    · simp [indicator_of_notMem hp]
  refine (Lp.eq_zero_iff_ae_eq_zero (f := Z)).2 ((ae_restrict_iff' measurableSet_cyl).2 ?_)
  filter_upwards [h] with p hp hp'
  simpa [indicator_of_mem hp'] using hp

end PrescribedMean.Right
