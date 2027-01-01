/-
The potential away from `s = 0`, the cutoffs in `s`, products `a(s) b(t)` in the operator, and the mixed derivative of a pair of the domain
as a vector of `H`.
-/
import HalfStrip.TailPrim
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal ContDiff

variable {m n lam c : ℝ} {closed : Prop}

/-- The part of the potential that is bounded for `s ≥ a > 0`; it vanishes for `m = n = 1/2`. -/
noncomputable def wpot (m n : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sinh p.1 * Real.sin p.2 / 2 * ((1 - 4 * m ^ 2) / (Real.cosh p.1 - Real.cos p.2) ^ 2 +
      (4 * n ^ 2 - 1) / (Real.cosh p.1 + Real.cos p.2) ^ 2)

theorem potential_half (lam c : ℝ) (p : ℝ × ℝ) : potential (1 / 2) (1 / 2) lam c p =
    Real.sinh p.1 * Real.sin p.2 / 2 * (lam * c ^ 2 + c ^ 4 * (Real.cosh p.1 * Real.cos p.2)) := by
  unfold potential; norm_num

theorem potential_eq (m n lam c : ℝ) (p : ℝ × ℝ) : potential m n lam c p = potential (1 / 2) (1 / 2) lam c p + wpot m n p := by
  rw [potential_half]; unfold potential wpot; ring

theorem measurable_wpot (m n : ℝ) : Measurable (wpot m n) := by
  have : wpot m n = fun p => potential m n 0 0 p - potential (1 / 2) (1 / 2) 0 0 p := by
    ext p; rw [potential_eq m n]; ring
  rw [this]; fun_prop

theorem wpot_bound (m n : ℝ) {a : ℝ} (ha : 0 < a) : ∃ C, 0 ≤ C ∧ ∀ p : ℝ × ℝ, a ≤ p.1 → |wpot m n p| ≤ C := by
  set d := Real.cosh a - 1 with hd
  have hd0 : 0 < d := by have := Real.one_lt_cosh.2 ha.ne'; linarith
  have hd1 : 0 ≤ (1 / d ^ 2 + 1 / d) := by positivity
  refine ⟨(1 / d ^ 2 + 1 / d) * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|), by positivity, fun p hp => ?_⟩
  have hc : Real.cosh a ≤ Real.cosh p.1 := by rw [Real.cosh_le_cosh, abs_of_pos ha]; exact hp.trans (le_abs_self _)
  have hX : 0 < Real.cosh p.1 - 1 := by linarith
  have hdX : d ≤ Real.cosh p.1 - 1 := by linarith
  have hs0 : 0 ≤ Real.sinh p.1 := Real.sinh_nonneg_iff.2 (ha.le.trans hp)
  have hs : Real.sinh p.1 ≤ Real.cosh p.1 := (Real.sinh_lt_cosh _).le
  have h1 := Real.neg_one_le_cos p.2
  have h2 := Real.cos_le_one p.2
  -- one term
  have key : ∀ x y : ℝ, Real.cosh p.1 - 1 ≤ y → Real.sinh p.1 * |x / y ^ 2| ≤ (1 / d ^ 2 + 1 / d) * |x| := fun x y hy => by
    have hy0 : 0 < y := hX.trans_le hy
    have hdy : d ≤ y := hdX.trans hy
    rw [abs_div, abs_of_pos (pow_pos hy0 2)]
    have h3 : Real.sinh p.1 / y ^ 2 ≤ 1 / d ^ 2 + 1 / d := by
      calc Real.sinh p.1 / y ^ 2 ≤ (1 + y) / y ^ 2 := by gcongr; linarith
        _ = 1 / y ^ 2 + 1 / y := by field_simp
        _ ≤ _ := by gcongr
    calc _ = Real.sinh p.1 / y ^ 2 * |x| := by ring
      _ ≤ _ := by gcongr
  unfold wpot
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hs0, abs_two]
  have hsin := Real.abs_sin_le_one p.2
  calc Real.sinh p.1 * |Real.sin p.2| / 2 * _ ≤ Real.sinh p.1 * 1 / 1 * (|(1 - 4 * m ^ 2) / (Real.cosh p.1 - Real.cos p.2) ^ 2| +
        |(4 * n ^ 2 - 1) / (Real.cosh p.1 + Real.cos p.2) ^ 2|) := by
        gcongr
        · norm_num
        · exact abs_add_le _ _
    _ ≤ _ := by
        have := key (1 - 4 * m ^ 2) (Real.cosh p.1 - Real.cos p.2) (by linarith)
        have := key (4 * n ^ 2 - 1) (Real.cosh p.1 + Real.cos p.2) (by linarith)
        linarith

theorem potential_bound (m n lam c : ℝ) {a : ℝ} (ha : 0 < a) (S : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ p : ℝ × ℝ, a ≤ p.1 → p.1 ≤ S → |potential m n lam c p| ≤ C := by
  obtain ⟨C, hC, h⟩ := wpot_bound m n ha
  refine ⟨Real.cosh S * (|lam| * c ^ 2 + c ^ 4 * Real.cosh S) + C, by positivity, fun p hp hS => ?_⟩
  rw [potential_eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h p hp))
  have hp0 : 0 ≤ p.1 := ha.le.trans hp
  have hc : Real.cosh p.1 ≤ Real.cosh S := by rw [Real.cosh_le_cosh, abs_of_nonneg hp0]; exact hS.trans (le_abs_self _)
  have hs0 : 0 ≤ Real.sinh p.1 := Real.sinh_nonneg_iff.2 hp0
  have hs : Real.sinh p.1 ≤ Real.cosh S := (Real.sinh_lt_cosh _).le.trans hc
  have h1 := Real.abs_sin_le_one p.2
  have h2 := Real.abs_cos_le_one p.2
  have h3 := Real.cosh_pos p.1
  rw [potential_half, abs_mul, abs_div, abs_mul, abs_of_nonneg hs0, abs_two]
  calc Real.sinh p.1 * |Real.sin p.2| / 2 * |lam * c ^ 2 + c ^ 4 * (Real.cosh p.1 * Real.cos p.2)|
      ≤ Real.cosh S * 1 / 1 * (|lam| * c ^ 2 + c ^ 4 * (Real.cosh S * 1)) := by
        gcongr
        · norm_num
        · refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos h3, abs_of_nonneg (sq_nonneg c), abs_of_nonneg (by positivity : 0 ≤ c ^ 4)]
          gcongr
    _ = _ := by ring

/-- The operator on a product. -/
theorem stripL_prod (m n lam c : ℝ) {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (p : ℝ × ℝ) :
    stripL m n lam c (fun p => a p.1 * b p.2) p = 2 * (deriv a p.1 * deriv b p.2) + potential m n lam c p * (a p.1 * b p.2) := by
  unfold stripL
  simp only
  have h1 : (fun s => deriv (fun t => a s * b t) p.2) = fun s => a s * deriv b p.2 := by
    ext s; exact deriv_const_mul _ (hb _)
  rw [h1, deriv_mul_const (ha _)]

/-- The cutoff: `1` for `s ≤ 0` and `0` for `s ≥ 1`. -/
theorem exists_cut : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s ≤ 0, χ s = 1) ∧ (∀ s, 1 ≤ s → χ s = 0) ∧ (∀ s, |χ s| ≤ 1) ∧
    (∃ D, 0 ≤ D ∧ ∀ s, |deriv χ s| ≤ D) ∧ (∀ s, s ∉ Ioo 0 1 → deriv χ s = 0) ∧ ∀ s, 0 ≤ χ s := by
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (1 - s)
  have h1 : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h2 : ∀ s ≤ 0, χ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by linarith)
  have h3 : ∀ s, 1 ≤ s → χ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hc : Continuous (deriv χ) := h1.continuous_deriv (by simp)
  have h4 : ∀ s, s ∉ Ioo 0 1 → deriv χ s = 0 := fun s hs => by
    have e : EqOn (deriv χ) 0 (Iio 0 ∪ Ioi 1) := by
      rintro x (hx | hx)
      · have e : χ =ᶠ[𝓝 x] fun _ => 1 := (eventually_lt_nhds hx).mono fun y hy => h2 y (le_of_lt hy)
        rw [e.deriv_eq]; simp
      · have e : χ =ᶠ[𝓝 x] fun _ => 0 := (eventually_gt_nhds hx).mono fun y hy => h3 y (le_of_lt hy)
        rw [e.deriv_eq]; simp
    refine e.closure hc continuous_const ?_
    rw [closure_union, closure_Iio, closure_Ioi]
    rcases le_or_gt s 0 with h | h
    · exact .inl h
    · exact .inr (not_lt.1 fun h' => hs ⟨h, h'⟩)
  refine ⟨χ, h1, h2, h3, fun s => ?_, ?_, h4, fun s => Real.smoothTransition.nonneg _⟩
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  · obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 1))
    refine ⟨|D|, abs_nonneg _, fun s => ?_⟩
    by_cases h : s ∈ Ioo 0 1
    · exact (hD s ⟨h.1.le, h.2.le⟩).trans (le_abs_self _)
    · rw [h4 s h, abs_zero]; exact abs_nonneg _

/-- The mixed derivative of a pair of the domain, cut off at `S`. -/
theorem exists_mixed {q : H × H} (hq : InDomain m n lam c closed q) {s₁ : ℝ} (h1 : 0 < s₁)
    (hl : ∀ᵐ p ∂mu, p.1 < s₁ → q.1 p = 0) {S : ℝ} (hS : s₁ ≤ S) :
    ∃ h : H, (∀ᵐ p ∂mu, p.1 ≤ S → 2 * h p + potential m n lam c p * q.1 p = q.2 p) ∧
      (∀ᵐ p ∂mu, p.1 ∉ Ioo (s₁ / 2) S → h p = 0) ∧ (∀ᵐ p ∂mu, p.1 ≤ S → dprim h p = q.1 p) ∧
      (closed → ∀ s ∈ Icc 0 S, dprim h (s, Real.pi) = 0) ∧
      (∀ᵐ p ∂mu, p.1 ≤ S → ∫ x in Ioc 0 p.1, h (x, p.2) =
        1 / 2 * ∫ x in Ioc 0 p.1, (q.2 (x, p.2) - potential m n lam c (x, p.2) * q.1 (x, p.2))) ∧
      ∀ s₀, 0 ≤ s₀ → (∀ᵐ p ∂mu, s₀ ≤ p.1 → q.1 p = 0) → ∀ s ∈ Ioc s₀ S, ∀ t ∈ Icc 0 Real.pi, dprim h (s, t) = 0 := by
  obtain ⟨F, hFc, hF, -, hF0, hFpi, -, hFe⟩ := hq
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hV⟩ := potential_bound m n lam c h1 S
  set a : ℝ × ℝ → ℝ := (Icc s₁ S ×ˢ univ).indicator (potential m n lam c) with ha
  have hms : MeasurableSet (Icc s₁ S ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_Icc.prod .univ
  have hm : Measurable a := (measurable_potential m n lam c).indicator hms
  have hab : ∀ p, |a p| ≤ C := fun p => by
    by_cases h : p ∈ (Icc s₁ S ×ˢ univ : Set (ℝ × ℝ))
    · rw [ha, indicator_of_mem h]; exact hV p h.1.1 h.1.2
    · rw [ha, indicator_of_notMem h, abs_zero]; exact hC
  have hg : MemLp (fun p => q.2 p - a p * q.1 p) 2 mu :=
    (Lp.memLp q.2).sub (memLp_two_of_bound (Lp.memLp q.1) hm.aestronglyMeasurable (.of_forall hab))
  have hms' : MeasurableSet (Iic S ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_Iic.prod .univ
  have hh := (hg.const_mul (1 / 2)).indicator hms'.nullMeasurableSet
  set h := hh.toLp _ with hhd
  have e1 : ∀ᵐ p ∂mu, p.1 ≤ S → h p = 1 / 2 * (q.2 p - potential m n lam c p * q.1 p) := by
    filter_upwards [hh.coeFn_toLp, hl] with p h2 h3 h4
    rw [← hhd] at h2
    rw [h2, indicator_of_mem (show p ∈ Iic S ×ˢ univ from ⟨h4, trivial⟩)]
    rcases lt_or_ge p.1 s₁ with h5 | h5
    · rw [h3 h5]; ring
    · rw [ha, indicator_of_mem (show p ∈ (Icc s₁ S ×ˢ univ : Set (ℝ × ℝ)) from ⟨⟨h5, h4⟩, trivial⟩)]
  have e2 : ∀ᵐ p ∂mu, S < p.1 → h p = 0 := by
    filter_upwards [hh.coeFn_toLp] with p h2 h4
    rw [← hhd] at h2
    rw [h2, indicator_of_notMem (fun h5 : p ∈ Iic S ×ˢ univ => absurd h5.1 (not_le.2 h4))]
  -- the double primitive is `F`
  have e3 : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 Real.pi, dprim h (s, t) = F (s, t) := fun s hs t ht => by
    rw [(hFe s t hs.1 ht).2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (box_le_mu s ht.2) e1, ae_mono (box_le_mu s ht.2) hF, ae_restrict_mem (measurableSet_box s t)] with p h2 h3 h4
    rw [h2 (h4.1.2.trans hs.2), h3]
  -- `F` vanishes for `s ≤ s₁`
  have e4 : ∀ x y : ℝ, 0 ≤ x → x < y → (∀ᵐ p ∂mu, p.1 ∈ Ioo x y → q.1 p = 0) →
      EqOn F (fun _ => 0) (Icc x y ×ˢ Icc 0 Real.pi) := fun x y hx hxy hz => by
    have hsub : (Ioo x y ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ strip :=
      Set.prod_mono (fun z (hz : z ∈ Ioo x y) => hx.trans_lt hz.1) le_rfl
    have e4 : EqOn F (fun _ => 0) (Ioo x y ×ˢ Ioo 0 Real.pi) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_Ioo.prod isOpen_Ioo)
        (hFc.mono (hsub.trans strip_subset_closedStrip)) continuousOn_const
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hF, ae_mono (Measure.restrict_mono hsub le_rfl) hz,
        ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p h2 h3 h4
      rw [← h2, h3 h4.1]
    refine e4.of_subset_closure (hFc.mono (Set.prod_mono (fun z (hz : z ∈ Icc x y) => hx.trans hz.1) le_rfl)) continuousOn_const
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) ?_
    rw [closure_prod_eq, closure_Ioo hxy.ne, closure_Ioo hpi.ne]
  have e5 := e4 0 s₁ le_rfl h1 (hl.mono fun p h2 h3 => h2 h3.2)
  have e6 : h =ᵐ[volume.restrict (box s₁ Real.pi)] 0 := ae_eq_zero_of_dprim h1.le hpi.le (integrableOn_box h _) fun s hs t ht => by
    rw [e3 s ⟨hs.1, hs.2.trans hS⟩ t ht]; exact e5 ⟨hs, ht⟩
  have e7 := ae_restrict_of_ae (s := strip) ((ae_restrict_iff' (measurableSet_box _ _)).1 e6)
  refine ⟨h, e1.mono fun p h2 h3 => by rw [h2 h3]; ring, ?_, ?_, fun hc s hs => ?_, ?_,
    fun s₀ hs₀ h2 s hs t ht => ?_⟩
  · have e8 : ∀ᵐ p ∂mu, p.1 ≠ S := ae_restrict_of_ae (ae_fst_ne S)
    filter_upwards [e2, e7, ae_mem_strip, e8] with p h2 h3 h4 h5 h6
    rcases lt_or_ge S p.1 with h7 | h7
    · exact h2 h7
    · have : p.1 ≤ s₁ / 2 := not_lt.1 fun h8 => h6 ⟨h8, lt_of_le_of_ne h7 h5⟩
      exact h3 ⟨⟨h4.1, by linarith⟩, h4.2.1, h4.2.2.le⟩
  · filter_upwards [hF, ae_mem_strip] with p h2 h3 h4
    rw [h2]; exact e3 p.1 ⟨(show (0 : ℝ) < p.1 from h3.1).le, h4⟩ p.2 ⟨h3.2.1.le, h3.2.2.le⟩
  · rw [e3 s hs _ ⟨hpi.le, le_rfl⟩]; exact hFpi hc s hs.1
  · -- the slices in `s`
    have e9 : ∀ᵐ p ∂mu, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ≤ S →
        h (x, p.2) = 1 / 2 * (q.2 (x, p.2) - potential m n lam c (x, p.2) * q.1 (x, p.2)) := by
      have h2 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod nu, p.1 ≤ S →
          h p = 1 / 2 * (q.2 p - potential m n lam c p * q.1 p) := by rw [← mu_eq]; exact e1
      have h3 := Measure.measurePreserving_swap (μ := nu) (ν := volume.restrict (Ioi (0 : ℝ))) |>.quasiMeasurePreserving.ae h2
      have h4 := Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ))) (ν := nu) |>.ae (Measure.ae_ae_of_ae_prod h3)
      rw [← mu_eq] at h4
      exact h4
    filter_upwards [e9] with p h2 h3
    rw [← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have := (ae_restrict_iff' measurableSet_Ioi).1 h2
    exact this.mono fun x h4 h5 => h4 h5.1 (h5.2.trans h3)
  · rw [e3 s ⟨hs₀.trans hs.1.le, hs.2⟩ t ht]
    exact e4 s₀ s hs₀ hs.1 (h2.mono fun p h3 h4 => h3 h4.1.le) ⟨⟨hs.1.le, le_rfl⟩, ht⟩

end HalfStrip.Tail
