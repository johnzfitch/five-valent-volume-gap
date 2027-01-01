/-
The outer part of a flattened tail, cut off at small `U`, is a tail. For Section 3 of `HalfStrip/FREETAIL.md`.
-/
import HalfStrip.FreeTailStripDom

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology Corner HalfStrip.Tail
open scoped ENNReal ContDiff

variable {lam c a b : ℝ} {f k f' k' : ℝ × ℝ → ℝ}

/-- Integration by parts with a primitive. -/
theorem parts {χ E φ : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hχ : ContDiff ℝ ∞ χ) (h0 : χ x = 0) (hφ : IntegrableOn φ (Ioc x y))
    (hE : ∀ z ∈ Icc x y, E z - E x = ∫ u in Ioc x z, φ u) : χ y * E y = ∫ z in Ioc x y, (deriv χ z * E z + χ z * φ z) := by
  have hi : IntervalIntegrable φ volume x y := (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2 hφ
  set G : ℝ → ℝ := fun z => (∫ u in x..z, φ u) + E x with hG
  have e1 : ∀ z ∈ Icc x y, G z = E z := fun z hz => by
    simp only [hG]; rw [intervalIntegral.integral_of_le hz.1, ← hE z hz]; ring
  have a1 : AbsolutelyContinuousOnInterval χ x y := (hχ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have a2 : AbsolutelyContinuousOnInterval G x y :=
    (hi.absolutelyContinuousOnInterval_intervalIntegral (c := x) (by simp)).fun_add
      (contDiff_const.contDiffOn.absolutelyContinuousOnInterval (f := fun _ => E x))
  have h1 := a1.integral_deriv_mul_eq_sub a2
  rw [h0, zero_mul, sub_zero, e1 y ⟨hxy, le_rfl⟩, intervalIntegral.integral_of_le hxy] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Ioc] with z h2 h3
  have h4 := (h2 (by rw [uIcc_of_le hxy]; exact ⟨h3.1.le, h3.2⟩) x (by simp)).add_const (E x)
  rw [e1 z ⟨h3.1.le, h3.2⟩, h4.deriv]

theorem tail_mono {U₀ U₁ : ℝ} (h : IsTail c lam U₀ f k) (hU : U₁ ≤ U₀) : IsTail c lam U₁ f k := by
  refine ⟨h.cont, h.meas, h.meas', fun p hp => h.left p (hp.trans hU), fun U v h1 hv => ?_, h.normf, h.normk⟩
  have h0 : ∀ p : ℝ × ℝ, p.1 ≤ U₀ → k p + p.1 * p.2 * f p - lam * f p = 0 := fun p hp => by
    rw [(h.left p hp).1, (h.left p hp).2]; ring
  rcases le_or_gt U₀ U with h2 | h2
  · rw [h.prim U v h2 hv]
    congr 1
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioc.prod measurableSet_Ioo)
      (prod_mono (Ioc_subset_Ioc_left hU) le_rfl) fun p hp => h0 p (not_lt.1 fun h => hp.2 ⟨⟨h, hp.1.1.2⟩, hp.1.2⟩)).symm
  · rw [(h.left (U, v) h2.le).1, setIntegral_eq_zero_of_forall_eq_zero fun p hp => h0 p (hp.1.2.trans h2.le), mul_zero]

theorem tail_sub (hc : 0 < c) (ha : 0 < a) (h : IsTail c lam (c * Real.cosh a) f k) (h' : IsTail c lam (c * Real.cosh a) f' k') :
    IsTail c lam (c * Real.cosh a) (fun p => f p - f' p) (fun p => k p - k' p) := by
  have key : ∀ (W : ℝ × ℝ → ℝ) (_ : Measurable W) (_ : ∀ p ∈ band c, 0 ≤ W p) (x y : ℝ × ℝ → ℝ), Measurable x → Measurable y →
      ∫⁻ p in band c, ENNReal.ofReal (x p ^ 2 * W p) < ⊤ → ∫⁻ p in band c, ENNReal.ofReal (y p ^ 2 * W p) < ⊤ →
        ∫⁻ p in band c, ENNReal.ofReal ((x p - y p) ^ 2 * W p) < ⊤ := fun W hW h0 x y hx hy h1 h2 => by
    calc _ ≤ ∫⁻ p in band c, (2 * ENNReal.ofReal (x p ^ 2 * W p) + 2 * ENNReal.ofReal (y p ^ 2 * W p)) := by
          refine setLIntegral_mono' (measurableSet_band c) fun p hp => ?_
          have := h0 p hp
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [mul_nonneg (sq_nonneg (x p + y p)) this]
      _ < ⊤ := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
          exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) h1, ENNReal.mul_lt_top (by simp) h2⟩
  refine ⟨h.cont.sub h'.cont, h.meas.sub h'.meas, h.meas'.sub h'.meas', fun p hp => ?_, fun U v hU hv => ?_, ?_, ?_⟩
  · simp [h.left p hp, h'.left p hp]
  · rw [h.prim U v hU hv, h'.prim U v hU hv, ← mul_sub, ← integral_sub (tail_integrableOn hc ha h hU hv) (tail_integrableOn hc ha h' hU hv)]
    congr 2; ext p; ring
  · have h1 := h.normf
    have h2 := h'.normf
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    exact key (fun p => (bra p.1 * wall c p.2)⁻¹) (by fun_prop) (fun p _ => inv_nonneg.2 (mul_nonneg (bra_pos _).le (wall_nonneg _ _))) _ _ h.meas h'.meas h1 h2
  · exact key (fun p => bra p.1 * wall c p.2) (by fun_prop) (fun p _ => mul_nonneg (bra_pos _).le (wall_nonneg _ _)) _ _ h.meas' h'.meas' h.normk h'.normk

/-- `⟨U⟩ / w` is integrable on the boxes. -/
theorem integrableOn_weight (hc : 0 < c) (hb : 0 < b) (U : ℝ) :
    IntegrableOn (fun p => bra p.1 / wall c p.2) (Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) c) := by
  rcases le_or_gt U (c * Real.cosh b) with h | h
  · rw [Ioc_eq_empty (not_lt.2 h), empty_prod]; exact integrableOn_empty
  have h1 := Phi_Psi hc (q := (U, c)) ((lt_cosh hc hb).le.trans h.le) ⟨by linarith, le_rfl⟩
  have h2 := Psi_mem c (U, c)
  have e1 : c * Real.cosh (Psi c (U, c)).1 = U := congrArg Prod.fst h1
  have e2 : -(c * Real.cos (Psi c (U, c)).2) = c := congrArg Prod.snd h1
  have h3 := integrableOn_low hc hb h2.1 h2.2 (fun p => bra p.1 / wall c p.2) (g := fun p => c * Real.sinh p.1 * bra (Phi c p).1)
    (fun p hp => by
      have hp' : p ∈ strip := ⟨hb.trans hp.1.1, hp.2.1, hp.2.2.trans_le h2.2.2⟩
      have := Real.sin_pos_of_pos_of_lt_pi hp'.2.1 hp'.2.2
      rw [wall_Phi hc hp', jac]; field_simp)
    ((((continuous_const.mul (Real.continuous_sinh.comp continuous_fst)).mul
      (continuous_bra.comp (continuous_Phi c).fst)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  rwa [e1, e2] at h3

theorem integrableOn_of_weight (hc : 0 < c) (hb : 0 < b) (U : ℝ) {x W : ℝ × ℝ → ℝ} (hx : Measurable x)
    (hW : ∀ p ∈ band c, 0 < W p ∧ (W p)⁻¹ ≤ bra p.1 / wall c p.2) (h : ∫⁻ p in band c, ENNReal.ofReal (x p ^ 2 * W p) < ⊤)
    (hWm : Measurable W) : IntegrableOn x (Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) c) := by
  have hm : MeasurableSet (Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) c) := measurableSet_Ioc.prod measurableSet_Ioo
  have hs : Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) c ⊆ band c := prod_mono (subset_univ _) le_rfl
  have h1 : IntegrableOn (fun p => x p ^ 2 * W p) (band c) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine (setLIntegral_congr_fun (measurableSet_band c) fun p hp => ?_).trans_lt h
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hW p hp).1.le)]
  refine Integrable.mono' ((h1.mono_set hs).add (integrableOn_weight hc hb U)) (by fun_prop) ?_
  refine (ae_restrict_iff' hm).2 (.of_forall fun p hp => ?_)
  obtain ⟨h2, h3⟩ := hW p (hs hp)
  simp only [Pi.add_apply]
  refine le_trans ?_ (add_le_add_right h3 _)
  rw [Real.norm_eq_abs, ← sq_abs (x p), ← sub_nonneg]
  have : |x p| ^ 2 * W p + (W p)⁻¹ - |x p| = ((|x p| * W p - 1) ^ 2 + |x p| * W p) / W p := by field_simp; ring
  rw [this]; positivity

/-- The data of the outer part, as in `exists_outer`. -/
structure IsOuter (c lam : ℝ) (g e l : ℝ × ℝ → ℝ) : Prop where
  mg : Measurable g
  me : Measurable e
  ml : Measurable l
  cont : ContinuousOn g (univ ×ˢ Icc (-c) c)
  prim : ∀ U, ∀ v ∈ Icc (-c) c, IntegrableOn (fun x => e (U, x)) (Ioo (-c) v) ∧ g (U, v) = ∫ x in Ioo (-c) v, e (U, x)
  prim' : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∀ U₁ U₂, U₁ ≤ U₂ → IntegrableOn (fun U => l (U, v)) (Ioc U₁ U₂) ∧
        e (U₂, v) - e (U₁, v) = 1 / 4 * ∫ U in Ioc U₁ U₂, (l (U, v) + U * v * g (U, v) - lam * g (U, v))
  normg : ∫⁻ p in band c, ENNReal.ofReal (g p ^ 2 / wall c p.2) < ⊤
  norml : ∫⁻ p in band c, ENNReal.ofReal (l p ^ 2 * (bra p.1 * wall c p.2)) < ⊤
  norme : ∫⁻ p in band c, ENNReal.ofReal (e p ^ 2 * wall c p.2 / bra p.1) < ⊤

section Outer

variable {g e l : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} (h : IsOuter c lam g e l) (hc : 0 < c) (hb : 0 < b) (hχ : ContDiff ℝ ∞ χ)
include h hc

omit hc in
theorem slice_cont {v : ℝ} (hv : v ∈ Icc (-c) c) : Continuous fun U => g (U, v) :=
  h.cont.comp_continuous (by fun_prop) fun _ => ⟨trivial, hv⟩

omit hc in
include hχ in
/-- The derivative in `v` of the cut-off outer part. -/
theorem cut_slice {U₁ : ℝ} (h0 : χ U₁ = 0) : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∀ U, U₁ ≤ U →
    χ U * e (U, v) = ∫ y in Ioc U₁ U, (deriv χ y * e (y, v) + χ y * (1 / 4 * (l (y, v) + y * v * g (y, v) - lam * g (y, v)))) := by
  filter_upwards [h.prim', ae_restrict_mem measurableSet_Ioo] with v h1 hv U hU
  have h2 := slice_cont h (Ioo_subset_Icc_self hv)
  have h3 : IntegrableOn (fun y => 1 / 4 * (l (y, v) + y * v * g (y, v) - lam * g (y, v))) (Ioc U₁ U) := by
    have h4 : Continuous fun y => y * v * g (y, v) - lam * g (y, v) :=
      ((continuous_id.mul continuous_const).mul h2).sub (continuous_const.mul h2)
    have h5 := (h1 U₁ U hU).1.add ((h4.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    exact (h5.const_mul (1 / 4)).congr (.of_forall fun y => by simp only [Pi.add_apply]; ring)
  refine parts (E := fun y => e (y, v)) hU hχ h0 h3 fun z hz => ?_
  rw [(h1 U₁ z hz.1).2, integral_const_mul]

include hb in
theorem integrableOn_e (U : ℝ) : IntegrableOn e (Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) c) := by
  refine integrableOn_of_weight hc hb U (W := fun p => wall c p.2 / bra p.1) h.me (fun p hp => ?_) ?_ (by fun_prop)
  · exact ⟨div_pos (wall_pos hp.2) (bra_pos _), by rw [inv_div]⟩
  · simpa only [mul_div_assoc] using h.norme

include hb in
theorem integrableOn_l (U : ℝ) : IntegrableOn l (Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) c) := by
  refine integrableOn_of_weight hc hb U (W := fun p => bra p.1 * wall c p.2) h.ml (fun p hp => ?_) h.norml (by fun_prop)
  have h1 := wall_pos hp.2
  have h2 := one_le_bra p.1
  refine ⟨mul_pos (bra_pos _) h1, ?_⟩
  rw [mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ h2).trans h2) (inv_nonneg.2 h1.le)

include hb hχ in
/-- The cut-off outer part is a tail. -/
theorem cut_tail (h1 : ∀ U, |χ U| ≤ 1) {D U₀ : ℝ} (h2 : ∀ U, |deriv χ U| ≤ D) (h3 : ∀ U ≤ c * Real.cosh b, χ U = 0 ∧ deriv χ U = 0)
    (h4 : ∀ U, U₀ ≤ U → deriv χ U = 0) :
    IsTail c lam (c * Real.cosh b) (fun p => χ p.1 * g p) (fun p => χ p.1 * l p + 4 * (deriv χ p.1 * e p)) := by
  have mχ : Measurable χ := hχ.continuous.measurable
  have cχ : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have mχ' : Measurable (deriv χ) := cχ.measurable
  have mg := h.mg
  have me := h.me
  have ml := h.ml
  have hD : 0 ≤ D := (abs_nonneg _).trans (h2 0)
  refine ⟨(hχ.continuous.comp continuous_fst).continuousOn.mul h.cont, by fun_prop, by fun_prop, fun p hp => ?_, fun U v hU hv => ?_, ?_, ?_⟩
  · simp [h3 _ hp]
  · set N : ℝ × ℝ → ℝ := fun p => deriv χ p.1 * e p + χ p.1 * (1 / 4 * (l p + p.1 * p.2 * g p - lam * g p)) with hN
    have hsub : Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) c ⊆ Icc (c * Real.cosh b) U ×ˢ Icc (-c) c := prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
    have i1 : IntegrableOn N (Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) c) := by
      have e1 : IntegrableOn (fun p => deriv χ p.1 * e p) (Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) c) :=
        (integrableOn_e h hc hb U).bdd_mul (c := D) (by fun_prop) (.of_forall fun p => h2 _)
      have e2 : IntegrableOn (fun p => χ p.1 * l p) (Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) c) :=
        (integrableOn_l h hc hb U).bdd_mul (c := 1) (by fun_prop) (.of_forall fun p => h1 _)
      have e3 : ContinuousOn (fun p : ℝ × ℝ => χ p.1 * (p.1 * p.2 * g p - lam * g p)) (Icc (c * Real.cosh b) U ×ˢ Icc (-c) c) := by
        have e4 : ContinuousOn g (Icc (c * Real.cosh b) U ×ˢ Icc (-c) c) := h.cont.mono (prod_mono (subset_univ _) le_rfl)
        have e5 := hχ.continuous
        exact (e5.comp continuous_fst).continuousOn.mul (((continuous_fst.mul continuous_snd).continuousOn.mul e4).sub (continuousOn_const.mul e4))
      have e6 := (e3.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
      exact (e1.add ((e2.add e6).const_mul (1 / 4))).congr (.of_forall fun p => by simp only [Pi.add_apply, hN]; ring)
    have i2 : IntegrableOn N (Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) v) := i1.mono_set (prod_mono le_rfl (Ioo_subset_Ioo_right hv.2))
    have e1 : χ U * g (U, v) = ∫ p in Ioc (c * Real.cosh b) U ×ˢ Ioo (-c) v, N p := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ (by rw [Measure.prod_restrict]; exact i2), (h.prim U v hv).2, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hv.2) (cut_slice h hχ (h3 _ le_rfl).1)] with x hx
      exact hx U hU
    change χ U * g (U, v) = _
    rw [e1, ← integral_const_mul]
    congr 1; ext p; simp only [hN]; ring
  · refine (setLIntegral_mono' (measurableSet_band c) fun p hp => ENNReal.ofReal_le_ofReal ?_).trans_lt h.normg
    have h5 := wall_pos hp.2
    have h6 : χ p.1 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h1 _)
    rw [mul_pow]
    calc _ ≤ 1 * g p ^ 2 / (1 * wall c p.2) := by
          have := one_le_bra p.1
          gcongr
      _ = _ := by ring
  · have key : ∀ p ∈ band c, (χ p.1 * l p + 4 * (deriv χ p.1 * e p)) ^ 2 * (bra p.1 * wall c p.2) ≤
        2 * (l p ^ 2 * (bra p.1 * wall c p.2)) + 32 * D ^ 2 * (bra U₀) ^ 2 * (e p ^ 2 * wall c p.2 / bra p.1) := fun p hp => by
      have h5 := wall_pos hp.2
      have h7 := bra_pos p.1
      have h6 : χ p.1 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h1 _)
      have h8 : deriv χ p.1 ^ 2 * bra p.1 ^ 2 ≤ D ^ 2 * bra U₀ ^ 2 := by
        by_cases h9 : p.1 ≤ c * Real.cosh b ∨ U₀ ≤ p.1
        · rw [h9.elim (fun h => (h3 _ h).2) (h4 _)]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]; positivity
        · push Not at h9
          have h10 : 0 < p.1 := (mul_pos hc (Real.cosh_pos _)).trans h9.1
          have h11 : bra p.1 ≤ bra U₀ := Real.sqrt_le_sqrt (by gcongr; exact h9.2.le)
          have h12 : deriv χ p.1 ^ 2 ≤ D ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h2 _) 2
          gcongr
      have e1 : (χ p.1 * l p + 4 * (deriv χ p.1 * e p)) ^ 2 ≤ 2 * (χ p.1 ^ 2 * l p ^ 2) + 32 * (deriv χ p.1 ^ 2 * e p ^ 2) := by
        nlinarith [sq_nonneg (χ p.1 * l p - 4 * (deriv χ p.1 * e p))]
      calc _ ≤ (2 * (χ p.1 ^ 2 * l p ^ 2) + 32 * (deriv χ p.1 ^ 2 * e p ^ 2)) * (bra p.1 * wall c p.2) := by gcongr
        _ = χ p.1 ^ 2 * (2 * (l p ^ 2 * (bra p.1 * wall c p.2))) + (deriv χ p.1 ^ 2 * bra p.1 ^ 2) * (32 * (e p ^ 2 * wall c p.2 / bra p.1)) := by
            field_simp
        _ ≤ 1 * (2 * (l p ^ 2 * (bra p.1 * wall c p.2))) + (D ^ 2 * bra U₀ ^ 2) * (32 * (e p ^ 2 * wall c p.2 / bra p.1)) := by gcongr
        _ = _ := by ring
    refine (setLIntegral_mono' (measurableSet_band c) fun p hp => ENNReal.ofReal_le_ofReal (key p hp)).trans_lt ?_
    have e2 : ∀ p ∈ band c, ENNReal.ofReal (2 * (l p ^ 2 * (bra p.1 * wall c p.2)) + 32 * D ^ 2 * (bra U₀) ^ 2 * (e p ^ 2 * wall c p.2 / bra p.1)) =
        ENNReal.ofReal 2 * ENNReal.ofReal (l p ^ 2 * (bra p.1 * wall c p.2)) +
          ENNReal.ofReal (32 * D ^ 2 * (bra U₀) ^ 2) * ENNReal.ofReal (e p ^ 2 * wall c p.2 / bra p.1) := fun p hp => by
      have h5 := wall_pos hp.2
      have h7 := bra_pos p.1
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 2) (by norm_num),
        ENNReal.ofReal_mul (p := 32 * D ^ 2 * (bra U₀) ^ 2) (by positivity)]
    rw [setLIntegral_congr_fun (measurableSet_band c) e2, lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) h.norml, ENNReal.mul_lt_top (by simp) h.norme⟩

end Outer

end HalfStrip.FreeTail.Strip
