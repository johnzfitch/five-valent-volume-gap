/-
The weighted norms of `HalfStrip/FreeTail.lean` in the strip, and integrals over the boxes below a point. For Section 3 of
`HalfStrip/FREETAIL.md`.
-/
import HalfStrip.FreeTail
import HalfStrip.FreeTailStripMap

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology Corner HalfStrip.Tail
open scoped ENNReal

variable {c a : ℝ}

theorem bra_pos (U : ℝ) : 0 < bra U := Real.sqrt_pos.2 (by positivity)

theorem one_le_bra (U : ℝ) : 1 ≤ bra U := by
  rw [bra]; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg U])

theorem le_bra (U : ℝ) : U ≤ bra U := Real.le_sqrt_of_sq_le (by linarith)

theorem continuous_bra : Continuous bra := by unfold bra; fun_prop

theorem continuous_wall (c : ℝ) : Continuous (wall c) := by unfold wall; fun_prop

@[fun_prop] theorem measurable_bra : Measurable bra := continuous_bra.measurable

@[fun_prop] theorem measurable_wall (c : ℝ) : Measurable (wall c) := (continuous_wall c).measurable

theorem wall_nonneg (c v : ℝ) : 0 ≤ wall c v := Real.sqrt_nonneg _

theorem wall_pos {v : ℝ} (hv : v ∈ Ioo (-c) c) : 0 < wall c v := Real.sqrt_pos.2 (by nlinarith [hv.1, hv.2])

theorem wall_le (hc : 0 < c) (v : ℝ) : wall c v ≤ c := Real.sqrt_le_iff.2 ⟨hc.le, by nlinarith [sq_nonneg v]⟩

theorem measurableSet_band (c : ℝ) : MeasurableSet (band c) := MeasurableSet.univ.prod measurableSet_Ioo

theorem wall_Phi (hc : 0 < c) {p : ℝ × ℝ} (hp : p ∈ strip) : wall c (Phi c p).2 = c * Real.sin p.2 := by
  have h := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  rw [wall, Phi, show c ^ 2 - (-(c * Real.cos p.2)) ^ 2 = (c * Real.sin p.2) ^ 2 by nlinarith [Real.sin_sq_add_cos_sq p.2]]
  exact Real.sqrt_sq (by positivity)

/-- The constant that compares `⟨U⟩` and `√(U² - c²)` for `s ≥ a`. -/
noncomputable def cmp (c a : ℝ) : ℝ := (1 + c) / (c * Real.sinh a) + 1

theorem cmp_pos (hc : 0 < c) (ha : 0 < a) : 0 < cmp c a := by
  have := Real.sinh_pos_iff.2 ha; unfold cmp; positivity

theorem sinh_le_bra (hc : 0 < c) (p : ℝ × ℝ) : c * Real.sinh p.1 ≤ bra (Phi c p).1 :=
  (mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh _).le hc.le).trans (le_bra _)

theorem bra_le_sinh (hc : 0 < c) (ha : 0 < a) {p : ℝ × ℝ} (hp : a ≤ p.1) : bra (Phi c p).1 ≤ cmp c a * (c * Real.sinh p.1) := by
  have h1 := Real.sinh_pos_iff.2 ha
  have h2 : Real.sinh a ≤ Real.sinh p.1 := Real.sinh_le_sinh.2 hp
  have h3 : Real.cosh p.1 ≤ 1 + Real.sinh p.1 := by
    have e1 := Real.cosh_sub_sinh p.1
    have e2 : Real.exp (-p.1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have h4 : bra (Phi c p).1 ≤ 1 + c * Real.cosh p.1 := by
    have := Real.cosh_pos p.1
    exact Real.sqrt_le_iff.2 ⟨by positivity, by simp only [Phi]; nlinarith [mul_pos hc this]⟩
  have h5 : 1 + c ≤ (1 + c) / (c * Real.sinh a) * (c * Real.sinh p.1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr
  unfold cmp
  nlinarith

theorem weight_f (hc : 0 < c) {p : ℝ × ℝ} (hp : p ∈ strip) (x : ℝ) :
    jac c p * (x ^ 2 / (bra (Phi c p).1 * wall c (Phi c p).2)) = c * Real.sinh p.1 / bra (Phi c p).1 * x ^ 2 := by
  have h := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  have h1 := bra_pos (Phi c p).1
  rw [wall_Phi hc hp, jac]; field_simp

theorem weight_k (hc : 0 < c) {p : ℝ × ℝ} (hp : p ∈ strip) (x : ℝ) :
    jac c p * (x ^ 2 * (bra (Phi c p).1 * wall c (Phi c p).2)) = bra (Phi c p).1 / (c * Real.sinh p.1) * (jac c p * x) ^ 2 := by
  have h := Real.sinh_pos_iff.2 hp.1
  rw [wall_Phi hc hp, jac]; field_simp

theorem lintegral_band (hc : 0 < c) {g : ℝ × ℝ → ℝ≥0∞} (h : ∀ p : ℝ × ℝ, p.1 ≤ c → g p = 0) :
    ∫⁻ q in band c, g q = ∫⁻ p, ENNReal.ofReal (jac c p) * g (Phi c p) ∂mu := by
  have h1 := lintegral_far hc MeasurableSet.univ g
  rw [inter_univ, preimage_univ, inter_univ] at h1
  rw [← h1, ← lintegral_indicator (measurableSet_band c), ← lintegral_indicator (measurableSet_far c)]
  congr 1; ext q
  by_cases h2 : q ∈ far c
  · rw [indicator_of_mem h2, indicator_of_mem (show q ∈ band c from ⟨trivial, h2.2⟩)]
  · rw [indicator_of_notMem h2]
    by_cases h3 : q ∈ band c
    · rw [indicator_of_mem h3]; exact h q (not_lt.1 fun h4 => h2 ⟨h4, h3.2⟩)
    · rw [indicator_of_notMem h3]

theorem lt_cosh (hc : 0 < c) (ha : 0 < a) : c < c * Real.cosh a := by
  have := Real.one_lt_cosh.2 ha.ne'; nlinarith

theorem Phi_le_iff (hc : 0 < c) (ha : 0 < a) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : (Phi c p).1 ≤ c * Real.cosh a ↔ p.1 ≤ a := by
  simp only [Phi]
  rw [mul_le_mul_iff_right₀ hc, Real.cosh_le_cosh, abs_of_nonneg hp, abs_of_pos ha]

section Norms

variable (hc : 0 < c) (ha : 0 < a) {f : ℝ × ℝ → ℝ} (h0 : ∀ p : ℝ × ℝ, p.1 ≤ c * Real.cosh a → f p = 0)
include hc ha h0

theorem norm_f_le : ∫⁻ q in band c, ENNReal.ofReal (f q ^ 2 / (bra q.1 * wall c q.2)) ≤ ∫⁻ p, ENNReal.ofReal (f (Phi c p) ^ 2) ∂mu := by
  rw [lintegral_band hc fun p hp => by rw [h0 p (hp.trans (lt_cosh hc ha).le)]; simp]
  refine lintegral_mono_ae (ae_mem_strip.mono fun p hp => ?_)
  rw [← ENNReal.ofReal_mul (jac_pos hc hp).le, weight_f hc hp]
  refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (bra_pos _)).2 (sinh_le_bra hc p)))

theorem le_norm_f : ∫⁻ p, ENNReal.ofReal (f (Phi c p) ^ 2) ∂mu ≤
    ENNReal.ofReal (cmp c a) * ∫⁻ q in band c, ENNReal.ofReal (f q ^ 2 / (bra q.1 * wall c q.2)) := by
  rw [lintegral_band hc fun p hp => by rw [h0 p (hp.trans (lt_cosh hc ha).le)]; simp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_mem_strip.mono fun p hp => ?_)
  rw [← ENNReal.ofReal_mul (jac_pos hc hp).le, weight_f hc hp, ← ENNReal.ofReal_mul (cmp_pos hc ha).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt p.1 a with h | h
  · rw [h0 _ ((Phi_le_iff hc ha hp.1.le).2 h)]; simp
  · rw [← mul_assoc]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    rw [← mul_div_assoc, one_le_div (bra_pos _)]
    exact bra_le_sinh hc ha h.le

theorem norm_k_le : ∫⁻ q in band c, ENNReal.ofReal (f q ^ 2 * (bra q.1 * wall c q.2)) ≤
    ENNReal.ofReal (cmp c a) * ∫⁻ p, ENNReal.ofReal ((jac c p * f (Phi c p)) ^ 2) ∂mu := by
  rw [lintegral_band hc fun p hp => by rw [h0 p (hp.trans (lt_cosh hc ha).le)]; simp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_mem_strip.mono fun p hp => ?_)
  rw [← ENNReal.ofReal_mul (jac_pos hc hp).le, weight_k hc hp, ← ENNReal.ofReal_mul (cmp_pos hc ha).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt p.1 a with h | h
  · rw [h0 _ ((Phi_le_iff hc ha hp.1.le).2 h)]; simp
  · have h1 := Real.sinh_pos_iff.2 hp.1
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    exact bra_le_sinh hc ha h.le

theorem le_norm_k : ∫⁻ p, ENNReal.ofReal ((jac c p * f (Phi c p)) ^ 2) ∂mu ≤
    ∫⁻ q in band c, ENNReal.ofReal (f q ^ 2 * (bra q.1 * wall c q.2)) := by
  rw [lintegral_band hc fun p hp => by rw [h0 p (hp.trans (lt_cosh hc ha).le)]; simp]
  refine lintegral_mono_ae (ae_mem_strip.mono fun p hp => ?_)
  rw [← ENNReal.ofReal_mul (jac_pos hc hp).le, weight_k hc hp]
  have h1 := Real.sinh_pos_iff.2 hp.1
  refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _) ((one_le_div (by positivity)).2 (sinh_le_bra hc p)))

end Norms

/-! ### Boxes -/

theorem preimage_low (hc : 0 < c) (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc 0 Real.pi) :
    strip ∩ Phi c ⁻¹' (Ioc (c * Real.cosh a) (c * Real.cosh s) ×ˢ Ioo (-c) (-(c * Real.cos t))) = Ioc a s ×ˢ Ioo 0 t := by
  ext p
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    refine ⟨⟨not_le.1 fun h => absurd h2 (not_lt.2 ((Phi_le_iff hc ha h1.1.le).2 h)), ?_⟩, h1.2.1, ?_⟩
    · simp only [Phi] at h3
      rwa [mul_le_mul_iff_right₀ hc, Real.cosh_le_cosh, abs_of_pos h1.1, abs_of_nonneg hs] at h3
    · simp only [Phi] at h5
      by_contra h
      have := Real.cos_le_cos_of_nonneg_of_le_pi ht.1 h1.2.2.le (not_lt.1 h)
      nlinarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hp : p ∈ strip := ⟨ha.trans h1, h3, h4.trans_le ht.2⟩
    refine ⟨hp, ⟨not_le.1 fun h => absurd ((Phi_le_iff hc ha hp.1.le).1 h) (not_le.2 h1), ?_⟩, (Phi_mem hc hp).2.1, ?_⟩
    · simp only [Phi]
      rwa [mul_le_mul_iff_right₀ hc, Real.cosh_le_cosh, abs_of_pos hp.1, abs_of_nonneg hs]
    · simp only [Phi]
      have := Real.cos_lt_cos_of_nonneg_of_le_pi h3.le ht.2 h4
      nlinarith

theorem low_subset_far (hc : 0 < c) (ha : 0 < a) {U v : ℝ} (hv : v ≤ c) : Ioc (c * Real.cosh a) U ×ˢ Ioo (-c) v ⊆ far c := fun _ hp =>
  ⟨(lt_cosh hc ha).trans hp.1.1, hp.2.1, hp.2.2.trans_le hv⟩

section Box

variable (hc : 0 < c) (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc 0 Real.pi)
include hc ha hs ht

theorem integral_low (K : ℝ × ℝ → ℝ) {g : ℝ × ℝ → ℝ} (h0 : ∀ p : ℝ × ℝ, p.1 ≤ a → g p = 0)
    (hg : ∀ p ∈ Ioc a s ×ˢ Ioo 0 t, g p = jac c p * K (Phi c p)) :
    ∫ q in Ioc (c * Real.cosh a) (c * Real.cosh s) ×ˢ Ioo (-c) (-(c * Real.cos t)), K q = ∫ p in box s t, g p := by
  have hm : MeasurableSet (Ioc (c * Real.cosh a) (c * Real.cosh s) ×ˢ Ioo (-c) (-(c * Real.cos t))) := measurableSet_Ioc.prod measurableSet_Ioo
  have hv : -(c * Real.cos t) ≤ c := (Phi_mem_band (p := (s, t)) hc).2
  have h1 := integral_far hc hm K
  rw [inter_eq_self_of_subset_right (low_subset_far hc ha hv), preimage_low hc ha hs ht] at h1
  have h2 : (Ioc 0 s ×ˢ Ioo 0 t : Set (ℝ × ℝ)) =ᵐ[volume] box s t := by
    rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq (ae_eq_refl _) Ioo_ae_eq_Ioc
  rw [h1, ← setIntegral_congr_set h2]
  refine (setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo) fun p hp => (hg p hp).symm).trans ?_
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.prod measurableSet_Ioo)
    (prod_mono (Ioc_subset_Ioc_left ha.le) le_rfl) fun p hp => h0 p (not_lt.1 fun h => hp.2 ⟨⟨h, hp.1.1.2⟩, hp.1.2⟩)).symm

theorem integrableOn_low (K : ℝ × ℝ → ℝ) {g : ℝ × ℝ → ℝ}
    (hg : ∀ p ∈ Ioc a s ×ˢ Ioo 0 t, g p = jac c p * K (Phi c p)) (hi : IntegrableOn g (box s t)) :
    IntegrableOn K (Ioc (c * Real.cosh a) (c * Real.cosh s) ×ˢ Ioo (-c) (-(c * Real.cos t))) := by
  have hm : MeasurableSet (Ioc (c * Real.cosh a) (c * Real.cosh s) ×ˢ Ioo (-c) (-(c * Real.cos t))) := measurableSet_Ioc.prod measurableSet_Ioo
  have hv : -(c * Real.cos t) ≤ c := (Phi_mem_band (p := (s, t)) hc).2
  have h1 := integrableOn_far hc hm K
  rw [inter_eq_self_of_subset_right (low_subset_far hc ha hv), preimage_low hc ha hs ht] at h1
  rw [h1, ← integrableOn_congr_fun hg (measurableSet_Ioc.prod measurableSet_Ioo)]
  exact hi.mono_set (prod_mono (Ioc_subset_Ioc_left ha.le) Ioo_subset_Ioc_self)

end Box

end HalfStrip.FreeTail.Strip
