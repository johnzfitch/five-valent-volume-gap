/-
The right end, part 10: the functions `Z = (-σu/2)^k g(x) - ∫_e^x T(1, 0, k)(u, v, x - y) g(y) dy`, `x = u² / 2`, `u = e^{-s} / 2`, `v = -cos t`, solve the equation for
`λ = 2σk`; if such a function is square integrable, it is a zero mode.
-/
import PrescribedMean.RightKer
import PrescribedMean.RightPrim

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ### An integral with a parameter and a moving end -/

theorem leib {K K' : ℝ → ℝ → ℝ} (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2) (hK' : Continuous fun p : ℝ × ℝ => K' p.1 p.2) (hd : ∀ s y, HasDerivAt (fun s => K s y) (K' s y) s)
    {q : ℝ → ℝ} {q' s₀ : ℝ} (hq : HasDerivAt q q' s₀) (e : ℝ) :
    HasDerivAt (fun s => ∫ y in e..q s, K s y) (q' * K s₀ (q s₀) + ∫ y in e..q s₀, K' s₀ y) s₀ := by
  have hKs : ∀ s, Continuous (K s) := fun s => hK.comp (by fun_prop : Continuous fun y : ℝ => (s, y))
  -- the fixed interval
  have h1 : HasDerivAt (fun s => ∫ y in e..q s₀, K s y) (∫ y in e..q s₀, K' s₀ y) s₀ := by
    obtain ⟨C, hC⟩ := ((isCompact_closedBall s₀ 1).prod (isCompact_uIcc (a := e) (b := q s₀))).exists_bound_of_continuousOn hK'.continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) (Metric.closedBall_mem_nhds s₀ one_pos)
      (Filter.Eventually.of_forall fun z => ?_) ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · exact (hKs z).aestronglyMeasurable
    · exact (hKs s₀).intervalIntegrable _ _
    · exact (hK'.comp (by fun_prop : Continuous fun y : ℝ => (s₀, y))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x hx z hz => hC (z, x) ⟨hz, uIoc_subset_uIcc hx⟩
    · exact Filter.Eventually.of_forall fun x _ z _ => hd z x
  -- the moving end
  have h2 : HasDerivAt (fun s => ∫ y in q s₀..q s, K s₀ y) (q' * K s₀ (q s₀)) s₀ := by
    have := (intervalIntegral.integral_hasDerivAt_right ((hKs s₀).intervalIntegrable (q s₀) (q s₀)) ((hKs s₀).stronglyMeasurableAtFilter _ _) (hKs s₀).continuousAt).comp s₀ hq
    exact this.congr_deriv (mul_comm _ _)
  -- the remainder
  have h3 : HasDerivAt (fun s => ∫ y in q s₀..q s, (K s y - K s₀ y)) 0 s₀ := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
    have hO := hq.isBigO_sub
    refine Asymptotics.IsLittleO.trans_isBigO (g := fun s => q s - q s₀) ?_ hO
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hct : ContinuousAt (fun p : ℝ × ℝ => K p.1 p.2 - K s₀ p.2) (s₀, q s₀) := (hK.sub (hK.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (s₀, p.2)))).continuousAt
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 hct c hc
    filter_upwards [Metric.ball_mem_nhds s₀ hδ, hq.continuousAt (Metric.ball_mem_nhds (q s₀) hδ)] with s hs hs'
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have h5 : dist (s, y) (s₀, q s₀) < δ := by
      refine max_lt hs ?_
      refine lt_of_le_of_lt ?_ hs'
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total (q s₀) (q s) with h | h
      · rw [uIoc_of_le h] at hy; rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]; linarith [hy.2]
      · rw [uIoc_of_ge h] at hy; rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith)]; linarith [hy.1]
    have := hb h5
    simpa [Real.dist_eq] using this.le
  refine ((h1.add h2).add h3).congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_sub ((hKs s).intervalIntegrable _ _) ((hKs s₀).intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals ((hKs s).intervalIntegrable e (q s₀)) ((hKs s).intervalIntegrable (q s₀) (q s))]
  ring

/-! ### The functions -/

/-- `u = e^{-s} / 2`. -/
noncomputable def uu (s : ℝ) : ℝ := Real.exp (-s) / 2

/-- `x = u² / 2`. -/
noncomputable def xx (s : ℝ) : ℝ := uu s ^ 2 / 2

theorem uu_pos (s : ℝ) : 0 < uu s := by unfold uu; positivity

theorem xx_pos (s : ℝ) : 0 < xx s := by have := uu_pos s; unfold xx; positivity

theorem uu_deriv (s : ℝ) : HasDerivAt uu (-uu s) s := ((hasDerivAt_neg s).exp.div_const 2).congr_deriv (by unfold uu; ring)

theorem xx_deriv (s : ℝ) : HasDerivAt xx (-uu s ^ 2) s := (((uu_deriv s).pow 2).div_const 2).congr_deriv (by push_cast; ring)

theorem continuous_uu : Continuous uu := by unfold uu; fun_prop

theorem continuous_xx : Continuous xx := by have := continuous_uu; unfold xx; fun_prop

variable {σ : ℝ} {k : ℕ} {g : ℝ → ℝ} {e : ℝ}

/-- The solutions. -/
noncomputable def ZZ (σ : ℝ) (k : ℕ) (g : ℝ → ℝ) (e : ℝ) (p : ℝ × ℝ) : ℝ :=
  (-σ * uu p.1 / 2) ^ k * g (xx p.1) - ∫ y in e..xx p.1, TT σ 1 0 k (uu p.1) (-Real.cos p.2) (xx p.1 - y) * g y

/-- The derivative of `Z` in `t`. -/
noncomputable def ZT (σ : ℝ) (k : ℕ) (g : ℝ → ℝ) (e : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sin p.2 / 4 * ∫ y in e..xx p.1, TT σ 0 1 k (uu p.1) (-Real.cos p.2) (xx p.1 - y) * g y

theorem continuous_moving {K : ℝ × ℝ → ℝ → ℝ} (hK : Continuous fun p : (ℝ × ℝ) × ℝ => K p.1 p.2) (e : ℝ) : Continuous fun p : ℝ × ℝ => ∫ y in e..xx p.1, K p y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hK (continuous_xx.comp continuous_fst)

theorem continuous_kernel (hg : Continuous g) (ν : ℤ) (j k : ℕ) : Continuous fun p : (ℝ × ℝ) × ℝ => TT σ ν j k (uu p.1.1) (-Real.cos p.1.2) (xx p.1.1 - p.2) * g p.2 := by
  have h1 := continuous_uu; have h2 := continuous_xx
  exact ((continuous_TT k ν j).comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (uu p.1.1, -Real.cos p.1.2, xx p.1.1 - p.2))).mul (hg.comp continuous_snd)

theorem continuous_ZZ (hg : Continuous g) : Continuous (ZZ σ k g e) := by
  have h1 := continuous_uu; have h2 := continuous_xx
  exact (by fun_prop : Continuous fun p : ℝ × ℝ => (-σ * uu p.1 / 2) ^ k * g (xx p.1)).sub (continuous_moving (K := fun p y => TT σ 1 0 k (uu p.1) (-Real.cos p.2) (xx p.1 - y) * g y)
    (continuous_kernel hg 1 0 k) e)

theorem continuous_ZT (hg : Continuous g) : Continuous (ZT σ k g e) :=
  (by fun_prop : Continuous fun p : ℝ × ℝ => Real.sin p.2 / 4).mul (continuous_moving (K := fun p y => TT σ 0 1 k (uu p.1) (-Real.cos p.2) (xx p.1 - y) * g y) (continuous_kernel hg 0 1 k) e)

theorem ZZ_t (hg : Continuous g) (s t : ℝ) : HasDerivAt (fun t => ZZ σ k g e (s, t)) (ZT σ k g e (s, t)) t := by
  have hv : HasDerivAt (fun t => -Real.cos t) (Real.sin t) t := (Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _)
  have hd : ∀ t y, HasDerivAt (fun t => TT σ 1 0 k (uu s) (-Real.cos t) (xx s - y) * g y) (-(1 / 4) * Real.sin t * (TT σ 0 1 k (uu s) (-Real.cos t) (xx s - y) * g y)) t := fun t y => by
    have hv : HasDerivAt (fun t => -Real.cos t) (Real.sin t) t := (Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _)
    refine (((TT_v k 1 0 (uu s) (-Real.cos t) (xx s - y)).comp t hv).mul_const (g y)).congr_deriv ?_
    rw [TT_succ, sub_self]; push_cast; ring
  have hc := (continuous_kernel (σ := σ) hg 1 0 k).comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((s, p.1), p.2))
  have hc' := (continuous_kernel (σ := σ) hg 0 1 k).comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((s, p.1), p.2))
  have h := leib (K := fun t y => TT σ 1 0 k (uu s) (-Real.cos t) (xx s - y) * g y) (K' := fun t y => -(1 / 4) * Real.sin t * (TT σ 0 1 k (uu s) (-Real.cos t) (xx s - y) * g y)) hc
    ((by fun_prop : Continuous fun p : ℝ × ℝ => -(1 / 4) * Real.sin p.1).mul hc') hd (hasDerivAt_const t (xx s)) e
  refine (h.const_sub ((-σ * uu s / 2) ^ k * g (xx s))).congr_deriv ?_
  rw [intervalIntegral.integral_const_mul, ZT]; ring

/-- The derivative of `T` in `u` and `ξ`. -/
theorem TT_pair (ν : ℤ) (j k : ℕ) (u v ξ : ℝ) : HasFDerivAt (fun p : ℝ × ℝ => TT σ ν j k p.1 v p.2)
    (((-(k * σ / 2) * TT σ ν j (k - 1) u v ξ) • ContinuousLinearMap.id ℝ ℝ).coprod ((-TT σ (ν + 1) j k u v ξ) • ContinuousLinearMap.id ℝ ℝ)) (u, ξ) := by
  have hs : ∀ {f : ℝ → ℝ} {c x : ℝ}, HasDerivAt f c x → HasFDerivAt f (c • ContinuousLinearMap.id ℝ ℝ) x := fun h =>
    h.hasFDerivAt.congr_fderiv (by ext; simp)
  have hc : ∀ (ν : ℤ) (j k : ℕ), Continuous fun p : ℝ × ℝ => TT σ ν j k p.1 v p.2 := fun ν j k =>
    (continuous_TT k ν j).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, v, p.2))
  exact (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (u, ξ)) (f := fun a b => TT σ ν j k a v b)
    (f₁ := fun a b => (-(k * σ / 2) * TT σ ν j (k - 1) a v b) • ContinuousLinearMap.id ℝ ℝ)
    (f₂ := fun a b => (-TT σ (ν + 1) j k a v b) • ContinuousLinearMap.id ℝ ℝ)
    (Eventually.of_forall fun p => hs (TT_u k ν j p.1 v p.2)) (Eventually.of_forall fun p => hs (TT_xi k ν j p.1 v p.2))
    ((continuous_const.mul (hc ν j (k - 1))).smul continuous_const).continuousAt ((hc (ν + 1) j k).neg.smul continuous_const).continuousAt).hasFDerivAt

/-- The mixed derivative. -/
theorem ZT_s (hσ : σ ^ 2 = 1) (hg : Continuous g) (s t : ℝ) :
    HasDerivAt (fun s => ZT σ k g e (s, t)) (-(uu s * Real.sin t / 4) * (uu s * -Real.cos t - 2 * σ * k) * ZZ σ k g e (s, t)) s := by
  set v := -Real.cos t with hv
  have hd : ∀ s y, HasDerivAt (fun s => TT σ 0 1 k (uu s) v (xx s - y) * g y) (uu s * (uu s * v - 2 * σ * k) * (TT σ 1 0 k (uu s) v (xx s - y) * g y)) s := fun s y => by
    -- the chain rule in `u` and `ξ`
    have hF := (TT_pair (σ := σ) 0 1 k (uu s) v (xx s - y))
    have := (hF.comp_hasDerivAt s ((uu_deriv s).prodMk ((xx_deriv s).sub_const y))).mul_const (g y)
    refine this.congr_deriv ?_
    have h := TT_eq (σ := σ) hσ 1 k (uu s) v (xx s - y)
    simp only [ContinuousLinearMap.coprod_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, zero_add]
    rw [sub_self] at h
    linear_combination (uu s * g y) * h
  have hc := (continuous_kernel (σ := σ) hg 0 1 k).comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1, t), p.2))
  have hc' := (continuous_kernel (σ := σ) hg 1 0 k).comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1, t), p.2))
  have hu := continuous_uu
  have h := leib (K := fun s y => TT σ 0 1 k (uu s) v (xx s - y) * g y) (K' := fun s y => uu s * (uu s * v - 2 * σ * k) * (TT σ 1 0 k (uu s) v (xx s - y) * g y)) hc
    ((by fun_prop : Continuous fun p : ℝ × ℝ => uu p.1 * (uu p.1 * v - 2 * σ * k)).mul hc') hd (xx_deriv s) e
  refine (h.const_mul (Real.sin t / 4)).congr_deriv ?_
  have h5 := TT_diag' (σ := σ) hσ k (uu s) v
  rw [intervalIntegral.integral_const_mul, ZZ, sub_self]
  simp only
  rw [← hv]
  linear_combination (-(uu s * Real.sin t / 4) * g (xx s)) * h5

end PrescribedMean.Right
