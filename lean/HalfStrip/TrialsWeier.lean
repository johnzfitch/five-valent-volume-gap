/-
Proposition 9.1 of "The Spectrum on the Half-Strip" (`strip.tex`): a continuous function on `[0, 1] × [0, π]` is approximated by sums of
`x^j cos((n + 1/2) t)`, uniformly away from `t = π` and with a uniform bound; and such a sum is a mixed derivative of sums with half-odd sines.
-/
import HalfStrip.TrialsSlab
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

namespace HalfStrip.Trial

open MeasureTheory Set Filter Topology

/-- The closed rectangle `0 ≤ x ≤ 1`, `0 ≤ t ≤ π`. -/
def rect : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 Real.pi

instance : CompactSpace rect := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)

/-- The coordinate `x`. -/
def cx : C(rect, ℝ) := ⟨fun p => p.1.1, by fun_prop⟩

/-- The function `cos t`. -/
noncomputable def ct : C(rect, ℝ) := ⟨fun p => Real.cos p.1.2, by fun_prop⟩

/-- Polynomials in `x` and `cos t` map sums of cosine modes to such sums. -/
theorem adjoin_mode {a : C(rect, ℝ)} (ha : a ∈ Algebra.adjoin ℝ {cx, ct}) :
    ∀ m ∈ Mode ℝ cs, ∃ m' ∈ Mode ℝ cs, ∀ p : rect, m' p = a p * m p := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    intro m hm
    rcases hy with rfl | rfl
    · exact ⟨_, mode_x hm, fun p => rfl⟩
    · exact ⟨_, cs_cos hm, fun p => rfl⟩
  | algebraMap r => exact fun m hm => ⟨_, mode_const r hm, fun p => rfl⟩
  | add y z _ _ h1 h2 =>
    intro m hm
    obtain ⟨u, hu, e1⟩ := h1 m hm
    obtain ⟨v, hv, e2⟩ := h2 m hm
    exact ⟨u + v, add_mem hu hv, fun p => by rw [Pi.add_apply, e1, e2, ContinuousMap.add_apply, add_mul]⟩
  | mul y z _ _ h1 h2 =>
    intro m hm
    obtain ⟨u, hu, e1⟩ := h2 m hm
    obtain ⟨v, hv, e2⟩ := h1 u hu
    exact ⟨v, hv, fun p => by rw [e2, e1, ContinuousMap.mul_apply, mul_assoc]⟩

theorem separates : (Algebra.adjoin ℝ {cx, ct}).SeparatesPoints := by
  rintro ⟨⟨x, t⟩, h1, h2⟩ ⟨⟨y, u⟩, h3, h4⟩ hne
  by_cases h : x = y
  · subst h
    refine ⟨_, ⟨ct, Algebra.subset_adjoin (by simp), rfl⟩, fun h5 => hne ?_⟩
    have : t = u := Real.injOn_cos h2 h4 h5
    subst this; rfl
  · exact ⟨_, ⟨cx, Algebra.subset_adjoin (by simp), rfl⟩, h⟩

theorem cs_zero_pos {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : 0 < cs 0 t := by
  unfold cs
  exact Real.cos_pos_of_mem_Ioo ⟨by push_cast; linarith [ht.1, ht.2, Real.pi_pos], by push_cast; linarith [ht.1, ht.2]⟩

/-- The cut near `t = π`, where all cosine modes vanish. -/
noncomputable def cut (n : ℕ) (t : ℝ) : ℝ := (1 / ((n : ℝ) + 1)) / (cs 0 t ^ 2 + 1 / ((n : ℝ) + 1))

theorem cut_den (n : ℕ) (t : ℝ) : 0 < cs 0 t ^ 2 + 1 / ((n : ℝ) + 1) := by positivity

theorem cut_cont (n : ℕ) : Continuous (cut n) := by
  have h := (cs_smooth 0).continuous
  exact continuous_const.div (by fun_prop) fun t => (cut_den n t).ne'

theorem cut_nonneg (n : ℕ) (t : ℝ) : 0 ≤ cut n t := by unfold cut; positivity

theorem cut_le (n : ℕ) (t : ℝ) : cut n t ≤ 1 := by
  unfold cut
  rw [div_le_one (cut_den n t)]
  linarith [sq_nonneg (cs 0 t)]

theorem cut_tendsto : Tendsto (fun n => ∫ t in (0 : ℝ)..Real.pi, cut n t) atTop (𝓝 0) := by
  have h0 : ∫ t in Ioo 0 Real.pi, (0 : ℝ) = 0 := by simp
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo 0 Real.pi)) := integrable_const _
  refine (congrArg 𝓝 h0) ▸ tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) (fun _ => 1) (fun n => (cut_cont n).aestronglyMeasurable)
    hi (fun n => .of_forall fun t => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg n t)]; exact cut_le n t
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := pow_pos (cs_zero_pos ht) 2
    have h3 := h1.div ((tendsto_const_nhds (x := cs 0 t ^ 2)).add h1) (by rw [add_zero]; exact h2.ne')
    rwa [zero_div] at h3

/-- The approximation of a continuous function by cosine modes. -/
theorem exists_mode_near {g : ℝ × ℝ → ℝ} (hg : Continuous g) : ∃ B, 0 ≤ B ∧ ∀ ε > 0, ∃ m ∈ Mode ℝ cs, ∃ b : ℝ → ℝ, Continuous b ∧ (∀ t, 0 ≤ b t) ∧
    (∀ t, b t ≤ B) ∧ ∫ t in (0 : ℝ)..Real.pi, b t ≤ ε ∧ ∀ p ∈ rect, |m p - g p| ≤ b p.2 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := rect) hg.continuousOn
  have hpi := Real.pi_pos
  refine ⟨|M| + 1, by positivity, fun ε hε => ?_⟩
  set δ := min 1 (ε / (2 * Real.pi)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have h1 := (cut_tendsto.const_mul |M|).eventually (gt_mem_nhds (show |M| * 0 < ε / 2 by rw [mul_zero]; positivity))
  obtain ⟨n, hn⟩ := h1.exists
  have hc := (cs_smooth 0).continuous
  let h : C(rect, ℝ) := ⟨fun p => g p * cs 0 p.1.2 / (cs 0 p.1.2 ^ 2 + 1 / ((n : ℝ) + 1)),
    ((hg.comp continuous_subtype_val).mul (by fun_prop)).div (by fun_prop) fun p => (cut_den n _).ne'⟩
  obtain ⟨⟨a, ha⟩, ha'⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints _ separates h δ hδ0
  obtain ⟨m, hm, hma⟩ := adjoin_mode ha _ (mode_gen (K := ℝ) (φ := cs) 0 0)
  refine ⟨m, hm, fun t => |M| * cut n t + δ, ((cut_cont n).const_mul _).add continuous_const,
    fun t => add_nonneg (mul_nonneg (abs_nonneg _) (cut_nonneg n t)) hδ0.le,
    fun t => add_le_add (mul_le_of_le_one_right (abs_nonneg _) (cut_le n t)) (min_le_left _ _), ?_, fun p hp => ?_⟩
  · rw [intervalIntegral.integral_add (((cut_cont n).const_mul _).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have : Real.pi * δ ≤ Real.pi * (ε / (2 * Real.pi)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hpi.le
    have e : Real.pi * (ε / (2 * Real.pi)) = ε / 2 := by field_simp
    linarith
  · have h2 : |a ⟨p, hp⟩ - h ⟨p, hp⟩| ≤ δ := ((a - h).norm_coe_le_norm ⟨p, hp⟩).trans ha'.le
    have h3 := hma ⟨p, hp⟩
    simp only [pow_zero, one_mul] at h3
    have h4 : m p - g p = (a ⟨p, hp⟩ - h ⟨p, hp⟩) * cs 0 p.2 + -(g p * cut n p.2) := by
      have h5 : h ⟨p, hp⟩ = g p * cs 0 p.2 / (cs 0 p.2 ^ 2 + 1 / ((n : ℝ) + 1)) := rfl
      have h6 := (cut_den n p.2).ne'
      rw [h3, h5]
      unfold cut
      field_simp
      ring
    rw [h4]
    beta_reduce
    rw [add_comm (|M| * _)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h2
    · rw [abs_neg, abs_mul, abs_of_nonneg (cut_nonneg n _)]
      exact mul_le_mul_of_nonneg_right ((hM p hp).trans (le_abs_self M)) (cut_nonneg n _)

/-! ### Integration -/

/-- `∑ P_n(x) sin((n + 1/2) t)`. -/
noncomputable def rs (f : ℕ →₀ Polynomial ℝ) (p : ℝ × ℝ) : ℝ := f.sum fun n q => q.eval p.1 * sn n p.2

theorem rs_smooth (f : ℕ →₀ Polynomial ℝ) : ContDiff ℝ 2 (rs f) := by
  unfold rs Finsupp.sum
  refine ContDiff.sum fun n _ => ContDiff.mul ?_ ((sn_smooth n).comp contDiff_snd)
  have h : ContDiff ℝ 2 fun y : ℝ => (f n).eval y := by simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℝ) (f n) 2
  exact h.comp contDiff_fst

theorem rs_add (f g : ℕ →₀ Polynomial ℝ) (p : ℝ × ℝ) : rs (f + g) p = rs f p + rs g p :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

/-- Each sum of cosine modes is a mixed derivative of a sum of sines whose coefficients vanish at `x = 1`. -/
theorem exists_rs {m : ℝ × ℝ → ℝ} (hm : m ∈ Mode ℝ cs) :
    ∃ f : ℕ →₀ Polynomial ℝ, (∀ n, (f n).eval 1 = 0) ∧ ∀ p, mixed (up (rs f)) p = -(Real.exp (-p.1) * up m p) := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, n⟩, rfl⟩ := hx
    set r : ℝ := 1 / (((j : ℝ) + 1) * (n + 1 / 2)) with hr
    refine ⟨Finsupp.single n (Polynomial.C r * (Polynomial.X ^ (j + 1) - 1)), fun l => ?_, fun p => ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs <;> simp
    · have e0 : up (rs (Finsupp.single n (Polynomial.C r * (Polynomial.X ^ (j + 1) - 1)))) =
          fun p => r * (Real.exp (-p.1) ^ (j + 1) - 1) * sn n p.2 := by
        ext p
        unfold up rs
        rw [Finsupp.sum_single_index (by simp)]
        simp
      have e1 : ∀ s, deriv (fun t => r * (Real.exp (-s) ^ (j + 1) - 1) * sn n t) p.2 =
          r * (Real.exp (-s) ^ (j + 1) - 1) * ((n + 1 / 2) * cs n p.2) := fun s => ((hasDerivAt_sn n p.2).const_mul _).deriv
      rw [e0]
      unfold mixed
      simp only [e1]
      refine ((((hasDerivAt_xs (j + 1) p.1).sub_const 1).const_mul r).mul_const _).deriv.trans ?_
      have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((n : ℝ) + 1 / 2) ≠ 0 := by positivity
      simp only [up, hr]
      push_cast
      field_simp
      ring
  | zero => exact ⟨0, by simp, fun p => by simp [mixed, up, rs]⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨f, a1, a2⟩ := h1
    obtain ⟨g, b1, b2⟩ := h2
    refine ⟨f + g, fun n => by rw [Finsupp.add_apply, Polynomial.eval_add, a1, b1, add_zero], fun p => ?_⟩
    rw [show up (rs (f + g)) = fun p => up (rs f) p + up (rs g) p from funext fun p => rs_add f g _, mixed_add (up_smooth (rs_smooth f))
      (up_smooth (rs_smooth g)), a2, b2]
    simp only [up, Pi.add_apply]; ring
  | smul r x _ h1 =>
    obtain ⟨f, a1, a2⟩ := h1
    have e : ∀ p, rs (r • f) p = r * rs f p := fun p => by
      unfold rs
      rw [Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum]
      simp [mul_assoc]
    refine ⟨r • f, fun n => by rw [Finsupp.smul_apply, Polynomial.eval_smul, a1, smul_zero], fun p => ?_⟩
    rw [show up (rs (r • f)) = fun p => r * up (rs f) p from funext fun p => e _, mixed_smul (up_smooth (rs_smooth f)), a2]
    simp only [up, Pi.smul_apply, smul_eq_mul]; ring

end HalfStrip.Trial
