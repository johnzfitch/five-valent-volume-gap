/-
The left end, part 2: the test functions. The mixed derivative `mx F` is continuous, `F` is its double primitive, `F_t` its primitive in `s`;
`V F` is continuous on the closed strip; the slices of a primitive in `s` are bounded by the `L²` norm.
-/
import FreeEnd.LeftEndCorner

namespace FreeEnd.LeftEnd

open MeasureTheory Set HalfStrip HalfStrip.Corner
open scoped ENNReal ContDiff

/-- The `t` derivative. -/
noncomputable def ft (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x => F (p.1, x)) p.2

/-- The mixed derivative. -/
noncomputable def mx (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => deriv (fun t => F (s, t)) p.2) p.1

theorem stripL_eq (m n lam c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : stripL m n lam c F p = 2 * mx F p + potential m n lam c p * F p := rfl

section Smooth

variable {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
include hF

theorem hasDerivAt_ft (s t : ℝ) : HasDerivAt (fun x => F (s, x)) (ft F (s, t)) t :=
  ((hF.comp (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => (s, x))).differentiable (by simp) t).hasDerivAt

theorem ft_smooth : ContDiff ℝ ∞ (ft F) := by
  have e : ft F = fun p => fderiv ℝ F p (0, 1) := funext fun p => by
    have h1 := (hF.differentiable (by simp) p).hasFDerivAt
    have h2 : HasDerivAt (fun x : ℝ => ((p.1, x) : ℝ × ℝ)) (0, 1) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (h1.comp_hasDerivAt (x := p.2) (f := fun x : ℝ => ((p.1, x) : ℝ × ℝ)) h2).deriv
  rw [e]
  exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasDerivAt_mx (s t : ℝ) : HasDerivAt (fun x => ft F (x, t)) (mx F (s, t)) s :=
  (((ft_smooth hF).comp (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => (x, t))).differentiable (by simp) s).hasDerivAt

theorem mx_smooth : ContDiff ℝ ∞ (mx F) := by
  have hf := ft_smooth hF
  have e : mx F = fun p => fderiv ℝ (ft F) p (1, 0) := funext fun p => by
    have h1 := (hf.differentiable (by simp) p).hasFDerivAt
    have h2 : HasDerivAt (fun x : ℝ => ((x, p.2) : ℝ × ℝ)) (1, 0) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    exact (h1.comp_hasDerivAt (x := p.1) (f := fun x : ℝ => ((x, p.2) : ℝ × ℝ)) h2).deriv
  rw [e]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem ft_sub (a b t : ℝ) : ∫ x in a..b, mx F (x, t) = ft F (b, t) - ft F (a, t) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_mx hF x t)
    (((mx_smooth hF).continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, t)) : Continuous fun x => mx F (x, t)).intervalIntegrable _ _)

theorem f_sub (s a b : ℝ) : ∫ x in a..b, ft F (s, x) = F (s, b) - F (s, a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_ft hF s x)
    (((ft_smooth hF).continuous.comp (by fun_prop : Continuous fun x : ℝ => (s, x)) : Continuous fun x => ft F (s, x)).intervalIntegrable _ _)

theorem ft_zero (h0 : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) : ft F (0, t) = 0 := by
  have hc : Continuous fun t => ft F (0, t) := (ft_smooth hF).continuous.comp (by fun_prop)
  have h1 : ∀ x ∈ Ioo 0 Real.pi, ft F (0, x) = 0 := fun x hx => by
    have : (fun x => F (0, x)) =ᶠ[nhds x] fun _ => 0 := Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => h0 y (Ioo_subset_Icc_self hy)
    change deriv (fun x => F (0, x)) x = 0
    rw [this.deriv_eq, deriv_const]
  have h2 : closure (Ioo 0 Real.pi) ⊆ {x | ft F (0, x) = 0} := closure_minimal h1 (isClosed_eq hc continuous_const)
  rw [closure_Ioo Real.pi_pos.ne] at h2
  exact h2 ht

theorem ft_eq (h0 : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) (s : ℝ) : ∫ x in (0 : ℝ)..s, mx F (x, t) = ft F (s, t) := by
  rw [ft_sub hF, ft_zero hF h0 ht, sub_zero]

theorem dprim_mx (h0 : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) (h0' : ∀ s, 0 ≤ s → F (s, 0) = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc 0 Real.pi) :
    dprim (mx F) (s, t) = F (s, t) := by
  have hi : IntegrableOn (mx F) (box s t) := ((mx_smooth hF).continuous.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, restrict_box_eq] at hi
  rw [dprim]
  simp only
  rw [restrict_box_eq, integral_prod_symm _ hi]
  have e : ∀ x ∈ Ioc 0 t, ∫ a in Ioc 0 s, mx F (a, x) = ft F (s, x) := fun x hx => by
    rw [← intervalIntegral.integral_of_le hs, ft_eq hF h0 ⟨hx.1.le, hx.2.trans ht.2⟩]
  rw [setIntegral_congr_fun measurableSet_Ioc e, ← intervalIntegral.integral_of_le ht.1, f_sub hF, h0' s hs, sub_zero]

end Smooth

theorem ch_sub_pos {p : ℝ × ℝ} (hp : p ∈ closedStrip) (h : p ≠ (0, 0)) : 0 < Real.cosh p.1 - Real.cos p.2 := by
  have h1 := Real.one_le_cosh p.1
  have h2 := Real.cos_le_one p.2
  by_contra h3
  have h4 : Real.cosh p.1 = 1 := by linarith
  have h5 : Real.cos p.2 = 1 := by linarith
  have h6 : p.1 = 0 := by
    by_contra h7; exact absurd h4 (Real.one_lt_cosh.2 h7).ne'
  have h7 : p.2 = 0 := by
    have := Real.injOn_cos (show p.2 ∈ Icc 0 Real.pi from hp.2) (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩) (by rw [h5, Real.cos_zero])
    exact this
  exact h (Prod.ext h6 h7)

theorem ch_add_pos {p : ℝ × ℝ} (hp : p ∈ closedStrip) (h : p ≠ (0, Real.pi)) : 0 < Real.cosh p.1 + Real.cos p.2 := by
  have := ch_sub_pos (p := (p.1, Real.pi - p.2)) ⟨hp.1, sub_nonneg.2 hp.2.2, sub_le_self _ hp.2.1⟩ fun e => h (by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    exact Prod.ext e1 (by simp only at e2 ⊢; linarith))
  simpa [Real.cos_pi_sub] using this

/-- `V F` is continuous for a test function. -/
theorem potF_cont {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsCore closed F) (m n lam c : ℝ) : ContinuousOn (fun p => potential m n lam c p * F p) closedStrip := by
  obtain ⟨hs, -, ⟨r, hr, hz⟩, -⟩ := hF
  intro p hp
  by_cases h : p = (0, 0) ∨ p = (0, Real.pi)
  · have h1 : ∀ᶠ q in nhdsWithin p closedStrip, F q = 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hr), self_mem_nhdsWithin] with q h2 h3
      rcases h with rfl | rfl
      · exact hz q h3 (.inl h2)
      · exact hz q h3 (.inr h2)
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq (h1.mono fun q hq => by simp only [hq, mul_zero]) ?_
    simp only [h1.self_of_nhdsWithin hp, mul_zero]
  · push Not at h
    have h1 := (ch_sub_pos hp h.1).ne'
    have h2 := (ch_add_pos hp h.2).ne'
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ hs.continuous.continuousAt)
    unfold potential
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.add (ContinuousAt.add (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 h1)))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 h2)))

theorem stripL_cont {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsCore closed F) (m n lam c : ℝ) : ContinuousOn (stripL m n lam c F) closedStrip :=
  ((mx_smooth hF.1).continuous.continuousOn.const_smul (2 : ℝ)).add (potF_cont hF m n lam c)

theorem closed_box_sub (S : ℝ) : (Icc 0 S ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ⊆ closedStrip := prod_mono Icc_subset_Ici_self le_rfl

theorem integrableOn_strip {k : ℝ × ℝ → ℝ} (hk : ContinuousOn k closedStrip) {Q : Set (ℝ × ℝ)} {S : ℝ} (hQ : Q ⊆ Icc 0 S ×ˢ Icc 0 Real.pi) :
    IntegrableOn k Q :=
  ((hk.mono (closed_box_sub S)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hQ

/-- The slices of a primitive in `s`. -/
theorem slice_sq {a b c d : ℝ} (hab : a ≤ b) {k : ℝ × ℝ → ℝ} (h1 : IntegrableOn k (Ioc a b ×ˢ Ioc c d))
    (h2 : IntegrableOn (fun p => k p ^ 2) (Ioc a b ×ˢ Ioc c d)) :
    ∫ t in Ioc c d, (∫ x in Ioc a b, k (x, t)) ^ 2 ≤ (b - a) * ∫ p in Ioc a b ×ˢ Ioc c d, k p ^ 2 := by
  have e : volume.restrict (Ioc a b ×ˢ Ioc c d) = (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) := by rw [Measure.prod_restrict]; rfl
  rw [IntegrableOn, e] at h1 h2
  rw [e, integral_prod_symm _ h2, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun t => sq_nonneg _) (h2.integral_prod_right.const_mul _) ?_
  filter_upwards [h1.prod_left_ae, h2.prod_left_ae] with t h3 h4
  exact sq_integral_le hab h3 h4

/-- The mixed derivative on a rectangle where the potential is bounded. -/
theorem mx_sq_le {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsCore closed F) (m n : ℝ) {a b c d K M : ℝ} (hab : 0 ≤ a) (hb : b ≤ 2) (hc : 0 ≤ c) (hd : d ≤ Real.pi)
    (hab' : a ≤ b) (hcd : c ≤ d) (hK : ∀ p ∈ Ioc a b ×ˢ Ioc c d, |potential m n 0 0 p| ≤ K) (hM : ∀ p ∈ Icc 0 2 ×ˢ Icc 0 Real.pi, |F p| ≤ M) :
    ∫ p in Ioc a b ×ˢ Ioc c d, mx F p ^ 2 ≤ (∫ p in Icc 0 2 ×ˢ Icc 0 Real.pi, stripL m n 0 0 F p ^ 2) + (b - a) * (d - c) * (K * M) ^ 2 := by
  have hQ : Ioc a b ×ˢ Ioc c d ⊆ Icc 0 2 ×ˢ Icc 0 Real.pi := prod_mono (fun x hx => ⟨hab.trans hx.1.le, hx.2.trans hb⟩) fun x hx => ⟨hc.trans hx.1.le, hx.2.trans hd⟩
  have hm : MeasurableSet (Ioc a b ×ˢ Ioc c d) := measurableSet_Ioc.prod measurableSet_Ioc
  have hG := stripL_cont hF m n 0 0
  have i1 : IntegrableOn (fun p => stripL m n 0 0 F p ^ 2) (Icc 0 2 ×ˢ Icc 0 Real.pi) := integrableOn_strip (hG.pow 2) (subset_refl _)
  have hv : volume.real (Ioc a b ×ˢ Ioc c d) = (b - a) * (d - c) := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  have hf : volume (Ioc a b ×ˢ Ioc c d) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; exact (ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne
  have i2 : IntegrableOn (fun _ : ℝ × ℝ => (K * M) ^ 2) (Ioc a b ×ˢ Ioc c d) := integrableOn_const hf
  calc _ ≤ ∫ p in Ioc a b ×ˢ Ioc c d, (stripL m n 0 0 F p ^ 2 + (K * M) ^ 2) := by
        refine setIntegral_mono_on ?_ ((i1.mono_set hQ).add i2) hm fun p hp => ?_
        · exact integrableOn_strip (((mx_smooth hF.1).continuous.pow 2).continuousOn) hQ
        · have h1 := hK p hp
          have h2 := hM p (hQ hp)
          have h3 : |potential m n 0 0 p * F p| ≤ K * M := by
            rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
          have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
          rw [sq_abs] at h4
          have h5 := stripL_eq m n 0 0 F p
          have h6 : mx F p = (stripL m n 0 0 F p - potential m n 0 0 p * F p) / 2 := by rw [h5]; ring
          rw [h6]
          nlinarith [sq_nonneg (stripL m n 0 0 F p + potential m n 0 0 p * F p), sq_nonneg (stripL m n 0 0 F p)]
    _ = (∫ p in Ioc a b ×ˢ Ioc c d, stripL m n 0 0 F p ^ 2) + (b - a) * (d - c) * (K * M) ^ 2 := by
        rw [integral_add (i1.mono_set hQ) i2, setIntegral_const, hv, smul_eq_mul]
    _ ≤ _ := by
        exact add_le_add (setIntegral_mono_set (s := Ioc a b ×ˢ Ioc c d) i1 (.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hQ)) le_rfl

end FreeEnd.LeftEnd
