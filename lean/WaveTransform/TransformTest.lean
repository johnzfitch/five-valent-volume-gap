/-
The transform, part 6: the products `η(y) cos (R t / 2)` are in the domain of `H*`, and the products with the sines and with the cosines are complete beyond each radius `n`.
-/
import WaveTransform.TransformBasis
import ZeroWaves.WaveWallB

namespace WaveTransform.Test

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves ZeroWaves.Wall
open scoped ContDiff

variable {E : End} {η : ℝ → ℝ} {c d : ℝ} {R : ℕ}

theorem sin_pi (R : ℕ) (hR : Even R) : Real.sin (R / 2 * Real.pi) = 0 := by
  obtain ⟨n, rfl⟩ := hR
  rw [show ((n + n : ℕ) : ℝ) / 2 = n by push_cast; ring]
  exact Real.sin_nat_mul_pi n

theorem cos_pi (R : ℕ) (hR : ¬Even R) : Real.cos (R / 2 * Real.pi) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.1 hR
  rw [show ((2 * n + 1 : ℕ) : ℝ) / 2 * Real.pi = n * Real.pi + Real.pi / 2 by push_cast; ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

theorem ds (R : ℕ) (t : ℝ) : deriv (fun t => Real.sin (R / 2 * t)) t = R / 2 * Real.cos (R / 2 * t) := by
  have := ((hasDerivAt_id t).const_mul (R / 2 : ℝ)).sin
  simp only [id, mul_one] at this
  rw [this.deriv, mul_comm]

theorem dc (R : ℕ) (t : ℝ) : deriv (fun t => Real.cos (R / 2 * t)) t = -(R / 2 * Real.sin (R / 2 * t)) := by
  have := ((hasDerivAt_id t).const_mul (R / 2 : ℝ)).cos
  simp only [id, mul_one] at this
  rw [this.deriv]; ring

/-- The cosines are in the domain of the adjoint. -/
theorem adj_cos (h : Tst E η c d) (hR : Even R ↔ E.Integral) {u v : Cyl E.rad} (hu : u =ᵐ[volume.restrict (cyl E.rad)] fun p => η p.1 * Real.cos (R / 2 * p.2))
    (hv : v =ᵐ[volume.restrict (cyl E.rad)] fun p => -(R * (deriv η p.1 * Real.sin (R / 2 * p.2))) + E.pot p * (η p.1 * Real.cos (R / 2 * p.2))) :
    ∀ x ∈ E.graph, inner ℝ x.2 u = inner ℝ x.1 v := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.cos (R / 2 * t) := by fun_prop
  refine graph_core fun φ hφ h0 hπ x h1 h2 => ?_
  obtain ⟨A, B, C, hA⟩ := Rg.reg_of_smooth (Fun.rad_open E) hφ.contDiffOn
  have z0 : ∀ y ∈ E.rad, A (y, 0) = 0 := fun y hy => by
    have e := hA.dy y hy 0 ⟨le_rfl, Real.pi_pos.le⟩
    refine e.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(Fun.rad_open E).mem_nhds hy] with s hs using h0 s hs
  have zπ : ∀ y ∈ E.rad, A (y, Real.pi) * Real.cos (R / 2 * Real.pi) = 0 := fun y hy => by
    by_cases hI : E.Integral
    · have e := hA.dy y hy Real.pi ⟨Real.pi_pos.le, le_rfl⟩
      rw [e.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_), zero_mul]
      filter_upwards [(Fun.rad_open E).mem_nhds hy] with s hs using hπ hI s hs
    · rw [cos_pi R fun e => hI (hR.1 e), mul_zero]
  have key := green h hs hA
  rw [show ∫ y in c..d, η y * (A (y, Real.pi) * Real.cos (R / 2 * Real.pi) - A (y, 0) * Real.cos (R / 2 * 0)) = 0 by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun y hy => ?_]
    · simp
    · rw [uIcc_of_le h.lt.le] at hy
      simp only [zπ y (h.sub hy), z0 y (h.sub hy)]; ring] at key
  have i1 := Pair.integrable_mul h2 hu
  have i2 := Pair.integrable_mul h1 hv
  rw [Pair.inner_int h2 hu, Pair.inner_int h1 hv, ← sub_eq_zero, ← integral_sub i1 i2, ← mul_zero (2 : ℝ), ← key, ← integral_const_mul]
  refine setIntegral_congr_fun (CutW.meas E) fun p hp => ?_
  simp only [hA.op (Fun.rad_open E) E.pot hp, dc]
  ring

/-- The functions `q(y) = ∫ z(y, t) b(t) dt` are locally integrable. -/
theorem coef_int {n : ℝ} (hn : n ∈ E.rad) (z : Cyl E.rad) {b : ℝ → ℝ} (hb : Continuous b) {K : Set ℝ} (hK : IsCompact K) (hKn : K ⊆ Ioi n) :
    Integrable (fun p : ℝ × ℝ => z p * b p.2) ((volume.restrict K).prod (volume.restrict (Ioo 0 Real.pi))) := by
  have e : (volume.restrict K).prod (volume.restrict (Ioo 0 Real.pi)) = (volume.restrict (cyl E.rad)).restrict (K ×ˢ Ioo 0 Real.pi) := by
    rw [Measure.restrict_restrict (hK.measurableSet.prod measurableSet_Ioo), Measure.prod_restrict, inter_eq_left.2]
    · rfl
    · exact prod_mono (fun y hy => Fun.rad_up hn (hKn hy).le) le_rfl
  have hf : IsFiniteMeasure ((volume.restrict K).prod (volume.restrict (Ioo 0 Real.pi))) := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    infer_instance
  have hz : Integrable z ((volume.restrict K).prod (volume.restrict (Ioo 0 Real.pi))) := by
    have := (Lp.memLp z).mono_measure (Measure.restrict_le_self (s := K ×ˢ Ioo 0 Real.pi))
    rw [← e] at this
    exact this.integrable one_le_two
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hb.continuousOn
  refine Integrable.mul_bdd (c := C) hz (hb.comp continuous_snd).aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (hK.measurableSet.prod measurableSet_Ioo)] with p hp using hC p.2 (Ioo_subset_Icc_self hp.2)

theorem coef_zero {n : ℝ} (hn : n ∈ E.rad) (z : Cyl E.rad) {b : ℝ → ℝ} (hb : Continuous b)
    (h : ∀ η d, Tst E η n d → ∫ p in cyl E.rad, z p * (η p.1 * b p.2) = 0) : ∀ᵐ y, y ∈ Ioi n → ∫ t in Ioo 0 Real.pi, z (y, t) * b t = 0 := by
  refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun g h1 h2 h3 => ?_
  · rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K hKn hK
    exact (coef_int hn z hb hK hKn).integral_prod_left
  obtain ⟨d, hd⟩ := h2.isCompact.bddAbove
  have hT : Tst E g n (max d n + 1) := ⟨h1, by linarith [le_max_right d n], hn, fun y hy => by
    by_contra h0
    have := subset_tsupport _ h0
    exact hy ⟨h3 this, by linarith [hd this, le_max_left d n]⟩⟩
  refine Eq.trans ?_ (h g _ hT)
  obtain ⟨M, hM⟩ := h1.continuous.bounded_above_of_compact_support h2
  have hi := (coef_int hn z hb h2.isCompact h3).bdd_mul (c := M) (f := fun p : ℝ × ℝ => g p.1) (h1.continuous.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => hM _)
  have hsub : tsupport g ×ˢ Ioo 0 Real.pi ⊆ cyl E.rad := prod_mono (fun y hy => Fun.rad_up hn (h3 hy).le) le_rfl
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport g) fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]]
  simp only [smul_eq_mul, ← integral_const_mul]
  rw [← integral_prod _ hi, Measure.prod_restrict]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (CutW.meas E) hsub fun p hp => ?_]
  · exact integral_congr_ae (.of_forall fun p => by simp only; ring)
  · have : p.1 ∉ tsupport g := fun h' => hp.2 ⟨h', hp.1.2⟩
    simp [image_eq_zero_of_notMem_tsupport this]

theorem ae_of_rows {n : ℝ} (hn : n ∈ E.rad) (z : Cyl E.rad)
    (h : ∀ᵐ y, y ∈ Ioi n → (IntegrableOn (fun t => z (y, t)) (Ioo 0 Real.pi) → ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi), z (y, t) = 0)) :
    ∀ᵐ p ∂volume.restrict (cyl E.rad), n < p.1 → z p = 0 := by
  have hi : ∀ᵐ y, y ∈ Ioi n → IntegrableOn (fun t => z (y, t)) (Ioo 0 Real.pi) := by
    have : ∀ k : ℕ, ∀ᵐ y, y ∈ Icc (n + 1 / (k + 1)) (n + k) → IntegrableOn (fun t => z (y, t)) (Ioo 0 Real.pi) := fun k => by
      have := (coef_int hn z (b := fun _ => 1) continuous_const (isCompact_Icc (a := n + 1 / ((k : ℝ) + 1)) (b := n + k)) fun y hy => ?_).prod_right_ae
      · rw [ae_restrict_iff' measurableSet_Icc] at this
        simpa [IntegrableOn] using this
      · have : (0 : ℝ) < 1 / (k + 1) := by positivity
        exact lt_of_lt_of_le (by linarith) hy.1
    filter_upwards [ae_all_iff.2 this] with y hy h0
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (show n < y from h0))
    obtain ⟨l, hl⟩ := exists_nat_ge (y - n)
    refine hy (max k l) ⟨?_, ?_⟩
    · have : 1 / (((max k l : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
        gcongr; exact le_max_left _ _
      linarith
    · have : (l : ℝ) ≤ ((max k l : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
      linarith
  have h2 : ∀ᵐ y, y ∈ Ioi n → ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi), z (y, t) = 0 := by
    filter_upwards [h, hi] with y a b c using a c (b c)
  have hm : AEStronglyMeasurable z ((volume.restrict (Ioi n)).prod (volume.restrict (Ioo 0 Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (Lp.aestronglyMeasurable z).mono_measure (Measure.restrict_mono (prod_mono (fun y hy => Fun.rad_up hn (le_of_lt hy)) le_rfl) le_rfl)
  have h3 : ∀ᵐ p ∂((volume.restrict (Ioi n)).prod (volume.restrict (Ioo 0 Real.pi))), z p = 0 := by
    have e := (Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Ioi n)) (ν := volume.restrict (Ioo 0 Real.pi)) (p := fun p => hm.mk z p = 0)
      (measurableSet_eq_fun hm.stronglyMeasurable_mk.measurable measurable_const)).2 ?_
    · filter_upwards [e, hm.ae_eq_mk] with p h1 h2 using h2.trans h1
    · filter_upwards [(ae_restrict_iff' measurableSet_Ioi).2 h2, Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with y h1 h2
      filter_upwards [h1, h2] with t h3 h4 using h4 ▸ h3
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)] at h3
  rw [ae_restrict_iff' (CutW.meas E)]
  filter_upwards [h3] with p h4 h5 h6 using h4 ⟨h6, h5.2⟩

theorem sin_complete {n : ℝ} (hn : n ∈ E.rad) (z : Cyl E.rad)
    (h : ∀ R, E.Freq R → ∀ η d, Tst E η n d → ∫ p in cyl E.rad, z p * (η p.1 * Real.sin (R / 2 * p.2)) = 0) : ∀ᵐ p ∂volume.restrict (cyl E.rad), n < p.1 → z p = 0 := by
  refine ae_of_rows hn z ?_
  have : ∀ R : ℕ, ∀ᵐ y, E.Freq R → y ∈ Ioi n → ∫ t in Ioo 0 Real.pi, z (y, t) * Real.sin (R / 2 * t) = 0 := fun R => by
    by_cases hR : E.Freq R
    · filter_upwards [coef_zero hn z (b := fun t => Real.sin (R / 2 * t)) (by fun_prop) (h R hR)] with y hy _ using hy
    · exact .of_forall fun y h' => absurd h' hR
  filter_upwards [ae_all_iff.2 this] with y hy h1 h2
  exact Basis.sines (P := E.Integral) h2 fun R h3 h4 => hy R ⟨h3, h4⟩ h1

theorem cos_complete {n : ℝ} (hn : n ∈ E.rad) (z : Cyl E.rad)
    (h : ∀ R : ℕ, (Even R ↔ E.Integral) → ∀ η d, Tst E η n d → ∫ p in cyl E.rad, z p * (η p.1 * Real.cos (R / 2 * p.2)) = 0) :
    ∀ᵐ p ∂volume.restrict (cyl E.rad), n < p.1 → z p = 0 := by
  refine ae_of_rows hn z ?_
  have : ∀ R : ℕ, ∀ᵐ y, (Even R ↔ E.Integral) → y ∈ Ioi n → ∫ t in Ioo 0 Real.pi, z (y, t) * Real.cos (R / 2 * t) = 0 := fun R => by
    by_cases hR : Even R ↔ E.Integral
    · filter_upwards [coef_zero hn z (b := fun t => Real.cos (R / 2 * t)) (by fun_prop) (h R hR)] with y hy _ using hy
    · exact .of_forall fun y h' => absurd h' hR
  filter_upwards [ae_all_iff.2 this] with y hy h1 h2
  exact Basis.cosines (P := E.Integral) h2 fun R h4 => hy R h4 h1

end WaveTransform.Test
