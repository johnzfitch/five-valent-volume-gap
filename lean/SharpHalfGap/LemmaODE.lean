/-
"The Sharp Five-Valent Gap at Common Spin One Half", the proof of Lemma 3.2: existence, uniqueness and
stability for `β(x) = ∫_0^x f(s, β(s)) ds` on the half-line.
-/
import SharpHalfGap.LemmaGronwall

namespace SharpHalfGap

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

/-- `β` solves `β' = f(x, β)`, `β(0) = 0` on `[0, ∞)`, in the integrated form (absolutely continuous
solutions). -/
def Sol (f : ℝ → ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  ContinuousOn β (Ici 0) ∧ ∀ x, 0 ≤ x →
    IntervalIntegrable (fun s => f s (β s)) volume 0 x ∧ β x = ∫ s in 0..x, f s (β s)

/-- Two solutions of two equations. -/
theorem sol_compare {f f' : ℝ → ℝ → ℝ} {β β' k r : ℝ → ℝ} {T : ℝ} (h : Sol f β) (h' : Sol f' β')
    (hk : IntervalIntegrable k volume 0 T) (hk0 : ∀ x ∈ Icc 0 T, 0 ≤ k x)
    (hr : IntervalIntegrable r volume 0 T) (hr0 : ∀ x ∈ Icc 0 T, 0 ≤ r x)
    (hd : ∀ s ∈ Ioo 0 T, |f s (β s) - f' s (β' s)| ≤ k s * |β s - β' s| + r s) :
    ∀ x ∈ Icc 0 T, |β x - β' x| ≤ (∫ s in 0..T, r s) * Real.exp (∫ s in 0..x, k s) := by
  have hcont : ContinuousOn (fun x => |β x - β' x|) (Icc 0 T) :=
    ((h.1.mono Icc_subset_Ici_self).sub (h'.1.mono Icc_subset_Ici_self)).abs
  refine gronwall_int hcont hk hk0 fun x hx => ?_
  have hT : 0 ≤ T := hx.1.trans hx.2
  have hsub : uIcc 0 x ⊆ uIcc 0 T := by
    rw [uIcc_of_le hx.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl hx.2
  obtain ⟨i1, e1⟩ := h.2 x hx.1
  obtain ⟨i2, e2⟩ := h'.2 x hx.1
  have i3 := hr.mono_set hsub
  have i4 : IntervalIntegrable (fun s => k s * |β s - β' s|) volume 0 x :=
    (hk.mono_set hsub).mul_continuousOn (hcont.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2))
  rw [e1, e2, ← intervalIntegral.integral_sub i1 i2]
  have h1 : |∫ s in 0..x, (f s (β s) - f' s (β' s))| ≤ ∫ s in 0..x, (k s * |β s - β' s| + r s) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
    refine intervalIntegral.integral_mono_on_of_le_Ioo hx.1 (i1.sub i2).abs (i4.add i3) fun s hs => ?_
    exact hd s ⟨hs.1, hs.2.trans_le hx.2⟩
  rw [intervalIntegral.integral_add i4 i3] at h1
  have h2 : ∫ s in 0..x, r s ≤ ∫ s in 0..T, r s :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => hr0 s ⟨hs.1.le, hs.2⟩)) hr
  linarith

lemma prim_neg (h : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) : ∫ s in 0..x, (Ioi (0 : ℝ)).indicator h s = 0 := by
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => ?_)
  rw [uIoc_of_ge hx] at hs
  exact indicator_of_notMem (by simpa using hs.2) _

lemma prim_ind (h : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in 0..x, (Ioi (0 : ℝ)).indicator h s = ∫ s in 0..x, h s := by
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
  rw [uIoc_of_le hx] at hs
  exact indicator_of_mem hs.1 _

/-- **Existence.** -/
theorem exists_sol {f : ℝ → ℝ → ℝ} {k g : ℝ → ℝ} (hk : IntegrableOn k (Ioi 0)) (hk0 : ∀ s, 0 < s → 0 ≤ k s)
    (hg : IntegrableOn g (Ioi 0))
    (hm : ∀ y : ℝ → ℝ, Continuous y → AEStronglyMeasurable (fun s => f s (y s)) (volume.restrict (Ioi 0)))
    (h0 : ∀ s, 0 < s → |f s 0| ≤ g s) (hL : ∀ s, 0 < s → ∀ y y', |f s y - f s y'| ≤ k s * |y - y'|) :
    ∃ β, Sol f β := by
  obtain ⟨kk, hkk⟩ : ∃ kk, kk = (Ioi (0 : ℝ)).indicator k := ⟨_, rfl⟩
  have ikk : Integrable kk := by rw [hkk]; exact (integrable_indicator_iff measurableSet_Ioi).2 hk
  have kk0 : ∀ s, 0 ≤ kk s := fun s => by rw [hkk]; exact indicator_nonneg (fun s hs => hk0 s hs) s
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun x => ∫ s in 0..x, kk s := ⟨_, rfl⟩
  have Kc : Continuous K := by
    rw [hK]; exact intervalIntegral.continuous_primitive (fun a b => ikk.intervalIntegrable) 0
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ s, kk s := ⟨_, rfl⟩
  have Kneg : ∀ x ≤ 0, K x = 0 := fun x hx => by rw [hK, hkk]; exact prim_neg k hx
  have K0 : ∀ x, 0 ≤ K x := fun x => by
    rcases le_total x 0 with h | h
    · rw [Kneg x h]
    · rw [hK]; exact intervalIntegral.integral_nonneg h fun s _ => kk0 s
  have KB : ∀ x, K x ≤ B := fun x => by
    rcases le_total x 0 with h | h
    · rw [Kneg x h, hB]; exact integral_nonneg kk0
    · rw [hK, hB]; dsimp only
      rw [intervalIntegral.integral_of_le h]
      exact setIntegral_le_integral ikk (Eventually.of_forall kk0)
  -- the integrand for a bounded continuous function
  have hint : ∀ γ : ℝ →ᵇ ℝ, Integrable ((Ioi (0 : ℝ)).indicator fun s => f s (Real.exp (2 * K s) * γ s)) := by
    intro γ
    rw [integrable_indicator_iff measurableSet_Ioi]
    have hc : Continuous fun s => Real.exp (2 * K s) * γ s := by fun_prop
    refine Integrable.mono' (hg.add (hk.mul_const (Real.exp (2 * B) * ‖γ‖))) (hm _ hc)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
    have h1 := hL s hs (Real.exp (2 * K s) * γ s) 0
    have h2 := h0 s hs
    have h3 : |Real.exp (2 * K s) * γ s - 0| ≤ Real.exp (2 * B) * ‖γ‖ := by
      rw [sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.2 (by linarith [KB s])) (γ.norm_coe_le_norm s) (abs_nonneg _)
        (Real.exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_left h3 (hk0 s hs)
    have h5 := abs_sub_abs_le_abs_sub (f s (Real.exp (2 * K s) * γ s)) (f s 0)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    linarith
  have hcP : ∀ γ : ℝ →ᵇ ℝ, Continuous fun x => Real.exp (-(2 * K x)) *
      ∫ s in 0..x, (Ioi (0 : ℝ)).indicator (fun s => f s (Real.exp (2 * K s) * γ s)) s := fun γ =>
    (Real.continuous_exp.comp (Kc.const_mul 2).neg).mul
      (intervalIntegral.continuous_primitive (fun a b => (hint γ).intervalIntegrable) 0)
  have hbP : ∀ γ : ℝ →ᵇ ℝ, ∀ x, ‖Real.exp (-(2 * K x)) *
      ∫ s in 0..x, (Ioi (0 : ℝ)).indicator (fun s => f s (Real.exp (2 * K s) * γ s)) s‖ ≤
      ∫ s, ‖(Ioi (0 : ℝ)).indicator (fun s => f s (Real.exp (2 * K s) * γ s)) s‖ := fun γ x => by
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(2 * K x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [K0 x])
    refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ?_
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    exact setIntegral_le_integral (hint γ).norm (Eventually.of_forall fun s => norm_nonneg _)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ), ∀ γ x, Φ γ x = Real.exp (-(2 * K x)) *
      ∫ s in 0..x, (Ioi (0 : ℝ)).indicator (fun s => f s (Real.exp (2 * K s) * γ s)) s :=
    ⟨fun γ => BoundedContinuousFunction.ofNormedAddCommGroup _ (hcP γ) _ (hbP γ), fun _ _ => rfl⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun γ γ' => ?_⟩
    have hR : (0 : ℝ) ≤ ((1 / 2 : NNReal) : ℝ) * dist γ γ' := by positivity
    refine (BoundedContinuousFunction.dist_le hR).2 fun x => ?_
    rw [Real.dist_eq, hΦ, hΦ, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    rcases le_total x 0 with hx | hx
    · rw [prim_neg _ hx, prim_neg _ hx]; simp
    rw [← intervalIntegral.integral_sub (hint γ).intervalIntegrable (hint γ').intervalIntegrable]
    have ie : IntervalIntegrable (fun s => kk s * Real.exp (2 * K s)) volume 0 x :=
      ikk.intervalIntegrable.mul_continuousOn (by fun_prop)
    have h1 : |∫ s in 0..x, ((Ioi (0 : ℝ)).indicator (fun s => f s (Real.exp (2 * K s) * γ s)) s -
        (Ioi (0 : ℝ)).indicator (fun s => f s (Real.exp (2 * K s) * γ' s)) s)| ≤
        ∫ s in 0..x, kk s * Real.exp (2 * K s) * dist γ γ' := by
      refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
      refine intervalIntegral.integral_mono_on_of_le_Ioo hx
        ((hint γ).intervalIntegrable.sub (hint γ').intervalIntegrable).abs (ie.mul_const _) fun s hs => ?_
      have hs' : s ∈ Ioi (0 : ℝ) := hs.1
      rw [indicator_of_mem hs', indicator_of_mem hs', hkk, indicator_of_mem hs']
      refine (hL s hs.1 _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (hk0 s hs.1)
      rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist s
    have h2 : ∫ s in 0..x, kk s * Real.exp (2 * K s) = (Real.exp (2 * K x) - 1) / 2 := by
      rw [hK]; exact int_k_exp (T := x) ikk.intervalIntegrable ⟨hx, le_rfl⟩
    rw [intervalIntegral.integral_mul_const, h2] at h1
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    have h3 : Real.exp (-(2 * K x)) * Real.exp (2 * K x) = 1 := by rw [← Real.exp_add]; simp
    have h4 : 0 ≤ Real.exp (-(2 * K x)) * dist γ γ' := by positivity
    push_cast
    calc _ = (Real.exp (-(2 * K x)) * Real.exp (2 * K x)) * dist γ γ' / 2 -
          Real.exp (-(2 * K x)) * dist γ γ' / 2 := by ring
      _ ≤ _ := by rw [h3]; linarith
  obtain ⟨γ, hγ⟩ : ∃ γ, Φ γ = γ := ⟨_, hcontr.fixedPoint_isFixedPt⟩
  refine ⟨fun x => Real.exp (2 * K x) * γ x, Continuous.continuousOn (by fun_prop), fun x hx => ⟨?_, ?_⟩⟩
  · refine (hint γ).intervalIntegrable.congr fun s hs => ?_
    rw [uIoc_of_le hx] at hs
    exact indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs.1) _
  · have h1 := hΦ γ x
    rw [hγ, prim_ind _ hx] at h1
    dsimp only
    rw [h1, ← mul_assoc, ← Real.exp_add]; simp

end SharpHalfGap
