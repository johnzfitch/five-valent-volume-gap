/-
Tools for `connection`: the behaviour of a linear system at an end of the interval. With a positive solution `y₁` of the model equation and
`F = f / y₁`, `b = y₁ f' - y₁' f` the equation becomes `F' = α b`, `b' = β (R F + H)`. The number `b(∞)` is the coefficient of the second solution.
It is bounded by the data at the start of the interval. The same estimate serves for the corner and for infinity.
-/
import PhaseRule.EquationDefs

namespace PhaseRule.Connection

open Filter Topology Set

/-- Integration of a bound for a derivative. -/
theorem norm_le_of_deriv {f f' : ℝ → ℂ} {B B' : ℝ → ℝ} {a : ℝ} (hf : ∀ t, a ≤ t → HasDerivAt f (f' t) t)
    (hB : ∀ t, a ≤ t → HasDerivAt B (B' t) t) {T : ℝ} (hb : ∀ t, a ≤ t → t ≤ T → ‖f' t‖ ≤ B' t) (h0 : ‖f a‖ ≤ B a) {t : ℝ} (ht : a ≤ t) (hT : t ≤ T) :
    ‖f t‖ ≤ B t :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary' (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hf s hs.1).hasDerivWithinAt) h0 (fun s hs => (hB s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hB s hs.1).hasDerivWithinAt) (fun s hs => hb s hs.1 hs.2.le) ⟨ht, hT⟩

/-- l'Hôpital's rule for a complex numerator and a real denominator that tends to infinity. -/
theorem lhopital {F c : ℝ → ℂ} {G G' : ℝ → ℝ} {a : ℝ} {l : ℂ} (hF : ∀ t, a ≤ t → HasDerivAt F (G' t * c t) t)
    (hG : ∀ t, a ≤ t → HasDerivAt G (G' t) t) (hG' : ∀ t, a ≤ t → 0 ≤ G' t) (hG1 : Tendsto G atTop atTop) (hc : Tendsto c atTop (𝓝 l)) :
    Tendsto (fun t => F t / (G t : ℂ)) atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at hc ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hc (ε / 2) (by positivity)
  set T := max a T₀
  have hD : ∀ t, T ≤ t → HasDerivAt (fun t => F t - l * G t) (G' t * c t - l * G' t) t := fun t ht =>
    (hF t ((le_max_left _ _).trans ht)).sub ((hG t ((le_max_left _ _).trans ht)).ofReal_comp.const_mul l)
  have hB : ∀ t, T ≤ t → HasDerivAt (fun t => ‖F T - l * G T‖ + ε / 2 * (G t - G T)) (ε / 2 * G' t) t := fun t ht =>
    (((hG t ((le_max_left _ _).trans ht)).sub_const _).const_mul _).const_add _
  have key : ∀ t, T ≤ t → ‖F t - l * G t‖ ≤ ‖F T - l * G T‖ + ε / 2 * (G t - G T) := fun t ht =>
    norm_le_of_deriv hD hB (T := t) (fun s hs _ => by
      have h0 := hG' s ((le_max_left _ _).trans hs)
      have h1 := (hT₀ s ((le_max_right _ _).trans hs)).le
      rw [dist_eq_norm] at h1
      rw [show (G' s : ℂ) * c s - l * G' s = (c s - l) * G' s by ring, norm_mul, Complex.norm_of_nonneg h0]
      gcongr) (by simp) ht le_rfl
  have h2 := hG1.eventually_gt_atTop (max 0 (2 * (‖F T - l * G T‖ - ε / 2 * G T) / ε))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (h2.and (eventually_ge_atTop T))
  refine ⟨T₁, fun t ht => ?_⟩
  obtain ⟨h3, h4⟩ := hT₁ t ht
  have hpos : 0 < G t := (le_max_left _ _).trans_lt h3
  have h5 := (le_max_right _ _).trans_lt h3
  rw [div_lt_iff₀ hε] at h5
  have hne : (G t : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [dist_eq_norm, show F t / (G t : ℂ) - l = (F t - l * G t) / G t by field_simp, norm_div, Complex.norm_of_nonneg hpos.le, div_lt_iff₀ hpos]
  have := key t h4
  nlinarith

/-- The weights of the system: `Φ' ≥ α`, `Φ ≥ 1`, and `β Φ` decays. -/
structure EndSys (α β Φ Φ' : ℝ → ℝ) (A a : ℝ) : Prop where
  α_nonneg : ∀ t, a ≤ t → 0 ≤ α t
  β_nonneg : ∀ t, a ≤ t → 0 ≤ β t
  hasDeriv : ∀ t, a ≤ t → HasDerivAt Φ (Φ' t) t
  le_deriv : ∀ t, a ≤ t → α t ≤ Φ' t
  one_le : ∀ t, a ≤ t → 1 ≤ Φ t
  decay : ∀ t, a ≤ t → β t * Φ t ≤ A * Real.exp (-t)

theorem hasDerivAt_exp_neg (A a t : ℝ) : HasDerivAt (fun t => A * (Real.exp (-a) - Real.exp (-t))) (A * Real.exp (-t)) t := by
  have h := (((hasDerivAt_neg t).exp).const_sub (Real.exp (-a))).const_mul A
  simpa using h

/-- The bounds for the system. -/
theorem end_bound {α β Φ Φ' : ℝ → ℝ} {A a : ℝ} (hs : EndSys α β Φ Φ' A a) {F b R H : ℝ → ℂ} {M h : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h) (hA : 0 ≤ A)
    (hF : ∀ t, a ≤ t → HasDerivAt F (α t * b t) t) (hb : ∀ t, a ≤ t → HasDerivAt b (β t * (R t * F t + H t)) t)
    (hR : ∀ t, a ≤ t → ‖R t‖ ≤ M) (hH : ∀ t, a ≤ t → ‖H t‖ ≤ h * Φ t) (h1 : A * Real.exp (-a) ≤ 1 / 2) (h2 : M * (A * Real.exp (-a)) ≤ 1 / 2) :
    (∀ t, a ≤ t → ‖b t‖ ≤ 2 * (‖F a‖ + ‖b a‖) + h ∧ ‖F t‖ ≤ (3 * (‖F a‖ + ‖b a‖) + h) * Φ t) ∧
      ∃ l, Tendsto b atTop (𝓝 l) ∧ ‖l‖ ≤ 2 * (‖F a‖ + ‖b a‖) + h := by
  have hF0 := norm_nonneg (F a)
  have hb0 := norm_nonneg (b a)
  have hE := Real.exp_pos
  -- a bound for `b` on `[a, T]` gives a bound for `F`
  have stepF : ∀ B T, 0 ≤ B → (∀ t, a ≤ t → t ≤ T → ‖b t‖ ≤ B) → ∀ t, a ≤ t → t ≤ T → ‖F t‖ ≤ (‖F a‖ + B) * Φ t := by
    intro B T hB hbB t ht hT
    have h3 := norm_le_of_deriv (B := fun t => ‖F a‖ + B * (Φ t - 1)) (B' := fun t => B * Φ' t) hF
      (fun t ht => (((hs.hasDeriv t ht).sub_const 1).const_mul B).const_add _) (T := T) (fun s hs1 hs2 => by
        rw [norm_mul, Complex.norm_of_nonneg (hs.α_nonneg s hs1), mul_comm]
        exact mul_le_mul (hbB s hs1 hs2) (hs.le_deriv s hs1) (hs.α_nonneg s hs1) hB)
      (by nlinarith [hs.one_le a le_rfl]) ht hT
    nlinarith [hs.one_le t ht]
  have stepb : ∀ K T, 0 ≤ K → (∀ t, a ≤ t → t ≤ T → ‖F t‖ ≤ K * Φ t) → ∀ s, a ≤ s → ∀ t, s ≤ t → t ≤ T →
      ‖b t - b s‖ ≤ (M * K + h) * A * (Real.exp (-s) - Real.exp (-t)) := by
    intro K T hK hFK s hs0 t ht hT
    refine norm_le_of_deriv (f := fun t => b t - b s) (B := fun t => (M * K + h) * A * (Real.exp (-s) - Real.exp (-t)))
      (B' := fun t => (M * K + h) * A * Real.exp (-t)) (a := s)
      (fun t ht => (hb t (hs0.trans ht)).sub_const _) (fun t _ => hasDerivAt_exp_neg _ s t) (T := T) (fun u hu1 hu2 => ?_) (by simp) ht hT
    have hu := hs0.trans hu1
    have hβ := hs.β_nonneg u hu
    rw [norm_mul, Complex.norm_of_nonneg hβ]
    have hΦ := hs.one_le u hu
    have h4 : ‖R u * F u + H u‖ ≤ (M * K + h) * Φ u := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, add_mul, mul_assoc]
      exact add_le_add (mul_le_mul (hR u hu) (hFK u hu hu2) (norm_nonneg _) hM) (hH u hu)
    have hMK : 0 ≤ M * K + h := by positivity
    calc β u * ‖R u * F u + H u‖ ≤ β u * ((M * K + h) * Φ u) := by gcongr
      _ = (M * K + h) * (β u * Φ u) := by ring
      _ ≤ (M * K + h) * (A * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hs.decay u hu) hMK
      _ = _ := by ring
  have hbB : ∀ t, a ≤ t → ‖b t‖ ≤ 2 * (‖F a‖ + ‖b a‖) + h := by
    intro T hT
    obtain ⟨s, hs1, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) (f := fun t => ‖b t‖)
      (fun t ht => (hb t ht.1).continuousAt.norm.continuousWithinAt)
    have hB : ∀ t, a ≤ t → t ≤ T → ‖b t‖ ≤ ‖b s‖ := fun t h1 h2 => hmax ⟨h1, h2⟩
    have h3 := stepb _ T (by positivity) (stepF _ T (norm_nonneg _) hB) a le_rfl s hs1.1 hs1.2
    have h4 : ‖b s‖ ≤ ‖b s - b a‖ + ‖b a‖ := by simpa using norm_add_le (b s - b a) (b a)
    set B := ‖b s‖
    have hB0 : 0 ≤ B := norm_nonneg _
    have h5 : (M * (‖F a‖ + B) + h) * A * (Real.exp (-a) - Real.exp (-s)) ≤ (M * (‖F a‖ + B) + h) * A * Real.exp (-a) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [hE (-s)]
    have h6 : (M * (‖F a‖ + B) + h) * A * Real.exp (-a) = (‖F a‖ + B) * (M * (A * Real.exp (-a))) + h * (A * Real.exp (-a)) := by ring
    have h7 : (‖F a‖ + B) * (M * (A * Real.exp (-a))) ≤ (‖F a‖ + B) * (1 / 2) := by gcongr
    have h8 : h * (A * Real.exp (-a)) ≤ h * (1 / 2) := by gcongr
    have h9 := hB T hT le_rfl
    linarith
  have hB0 : 0 ≤ 2 * (‖F a‖ + ‖b a‖) + h := by positivity
  have hFB : ∀ t, a ≤ t → ‖F t‖ ≤ (3 * (‖F a‖ + ‖b a‖) + h) * Φ t := fun t ht => by
    refine (stepF _ t hB0 (fun s h _ => hbB s h) t ht le_rfl).trans ?_
    have := hs.one_le t ht
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine ⟨fun t ht => ⟨hbB t ht, hFB t ht⟩, ?_⟩
  set K := (M * (3 * (‖F a‖ + ‖b a‖) + h) + h) * A
  have hK : 0 ≤ K := by positivity
  have hdist : ∀ s, a ≤ s → ∀ t, s ≤ t → ‖b t - b s‖ ≤ K * Real.exp (-s) := fun s hs1 t ht => by
    refine (stepb _ t (by positivity) (fun u hu _ => hFB u hu) s hs1 t ht le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK
    linarith [hE (-t)]
  have hC : CauchySeq fun t : ℝ => b (max t a) := by
    refine cauchySeq_of_le_tendsto_0 (fun s => K * Real.exp (-max s a) + K * Real.exp (-max s a)) (fun t u s h3 h4 => ?_) ?_
    · have h5 := hdist (max s a) (le_max_right _ _) (max t a) (max_le_max_right a h3)
      have h6 := hdist (max s a) (le_max_right _ _) (max u a) (max_le_max_right a h4)
      rw [← dist_eq_norm] at h5 h6
      exact (dist_triangle_right _ _ _).trans (add_le_add h5 h6)
    · have h3 : Tendsto (fun s : ℝ => Real.exp (-max s a)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_mono (fun s => le_max_left s a) tendsto_id)
      simpa using (h3.const_mul K).add (h3.const_mul K)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hC
  have hl' : Tendsto b atTop (𝓝 l) := hl.congr' (by filter_upwards [eventually_ge_atTop a] with t ht; rw [max_eq_left ht])
  exact ⟨l, hl', le_of_tendsto hl'.norm (by filter_upwards [eventually_ge_atTop a] with t ht using hbB t ht)⟩

end PhaseRule.Connection
