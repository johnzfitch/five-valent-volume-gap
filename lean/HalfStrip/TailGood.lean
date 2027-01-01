/-
Steps 1 and 2 of `HalfStrip/TAIL.md`: the density of the test functions if the integrals of `F_t²` over unit bands stay bounded, and on bounded
bands.
-/
import HalfStrip.TailCut

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal ContDiff

variable {m n lam c : ℝ} {closed : Prop}

theorem integrable_mul (u v : H) : Integrable (fun p => u p * v p) mu := (Lp.memLp u).integrable_mul (Lp.memLp v)

/-- Dominated convergence for multipliers. -/
theorem tendsto_inner_mul {a : ℕ → ℝ × ℝ → ℝ} {b : ℝ × ℝ → ℝ} {C : ℝ} (hb : ∀ k, ∀ᵐ p ∂mu, |a k p| ≤ C)
    (hl : ∀ᵐ p ∂mu, Tendsto (fun k => a k p) atTop (𝓝 (b p))) {v w' : H} {w : ℕ → H} (hw : ∀ k, w k =ᵐ[mu] fun p => a k p * v p)
    (hw' : w' =ᵐ[mu] fun p => b p * v p) (u : H) : Tendsto (fun k => inner ℝ u (w k)) atTop (𝓝 (inner ℝ u w')) := by
  simp_rw [inner_eq]
  refine tendsto_integral_of_dominated_convergence (fun p => C * |u p * v p|) (fun k => (integrable_mul u (w k)).aestronglyMeasurable)
    ((integrable_mul u v).abs.const_mul C) (fun k => ?_) ?_
  · filter_upwards [hw k, hb k] with p h1 h2
    rw [h1, show u p * (a k p * v p) = a k p * (u p * v p) by ring, Real.norm_eq_abs, abs_mul]; gcongr
  · filter_upwards [hl, hw', ae_all_iff.2 hw] with p h1 h2 h3
    simp_rw [h3, h2]
    exact (h1.mul_const _).const_mul _

/-- One cut-off pair, with a bounded error in the output. -/
theorem band_pair {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ s, 1 ≤ s → χ s = 0) (h1 : ∀ s, |χ s| ≤ 1) {D : ℝ} (hD : 0 ≤ D)
    (h2 : ∀ s, |deriv χ s| ≤ D) (h3 : ∀ s, s ∉ Ioo 0 1 → deriv χ s = 0) {q : H × H} (hq : InDomain m n lam c closed q) {s₁ : ℝ}
    (hs : 0 < s₁) (hl : ∀ᵐ p ∂mu, p.1 < s₁ → q.1 p = 0) {C R : ℝ} (hR : s₁ ≤ R)
    (hb : ∫ p in Ioo R (R + 1) ×ˢ Ioo 0 Real.pi,
      (∫ x in (0 : ℝ)..p.1, (q.2 (x, p.2) - potential m n lam c (x, p.2) * q.1 (x, p.2))) ^ 2 ≤ C) {q₁ q₂ : H}
    (hq1 : q₁ =ᵐ[mu] fun p => χ (p.1 - R) * q.1 p) (hq2 : q₂ =ᵐ[mu] fun p => χ (p.1 - R) * q.2 p) :
    ∃ E : H, ‖E‖ ^ 2 ≤ D ^ 2 * C ∧ (∀ᵐ p ∂mu, p.1 ≤ R → E p = 0) ∧ (q₁, q₂ + E) ∈ stripGraph m n lam c closed := by
  have hR0 : 0 < R := hs.trans_le hR
  obtain ⟨h, e1, e2, e3, e4, e5, -⟩ := exists_mixed hq hs hl (S := R + 1) (by linarith)
  have hd : ∀ s, deriv (fun s => χ (s - R)) s = deriv χ (s - R) := fun s => deriv_comp_sub_const _ _ _
  have hχR : ContDiff ℝ ∞ fun s => χ (s - R) := hχ.comp (contDiff_id.sub contDiff_const)
  have k1 : ∀ s, |deriv (fun s => χ (s - R)) s| ≤ D := fun s => by rw [hd]; exact h2 _
  have k2 : ∀ s, R + 1 ≤ s → χ (s - R) = 0 := fun s hs => h0 _ (by linarith)
  have k3 : ∀ s, R + 1 ≤ s → deriv (fun s => χ (s - R)) s = 0 := fun s hs => by rw [hd]; exact h3 _ fun h => by linarith [h.2]
  obtain ⟨A₁, A₂, A₃, A₄, hA⟩ := exists_cut_ops m n lam c (half_pos hs) (by linarith : 0 ≤ R + 1) hχR (fun s => h1 _) hD k1 k2 k3
  have hE : (2 : ℝ) • A₄ h =ᵐ[mu] fun p => 2 * (deriv χ (p.1 - R) * ∫ x in Ioc 0 p.1, h (x, p.2)) := by
    filter_upwards [Lp.coeFn_smul (2 : ℝ) (A₄ h), (hA h).2.2.2] with p f1 f2
    rw [f1, Pi.smul_apply, f2, hd, smul_eq_mul]
  refine ⟨(2 : ℝ) • A₄ h, ?_, ?_, ?_⟩
  · obtain ⟨J, hJ⟩ := exists_sprim (by linarith : 0 ≤ R + 1)
    have hsub : (Ioo R (R + 1) ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ strip := Set.prod_mono (fun x (hx : x ∈ Ioo R (R + 1)) => hR0.trans hx.1) le_rfl
    have hms : MeasurableSet (Ioo R (R + 1) ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) := measurableSet_Ioo.prod measurableSet_Ioo
    have hle := Measure.restrict_mono (μ := volume) hsub le_rfl
    set X : ℝ × ℝ → ℝ := fun p => ∫ x in (0 : ℝ)..p.1, (q.2 (x, p.2) - potential m n lam c (x, p.2) * q.1 (x, p.2)) with hX
    have f0 : ∀ᵐ p ∂volume.restrict (Ioo R (R + 1) ×ˢ Ioo 0 Real.pi), (2 * J h p = X p) ∧ 2 * (∫ x in Ioc 0 p.1, h (x, p.2)) = X p := by
      filter_upwards [ae_mono hle (hJ h), ae_mono hle e5, ae_restrict_mem hms] with p f1 f2 f3
      have f4 : p.1 ≤ R + 1 := f3.1.2.le
      simp only [hX]
      rw [intervalIntegral.integral_of_le (hR0.trans f3.1.1).le, f1, ite_eq_left f4, f2 f4]
      constructor <;> ring
    have hXi : Integrable (fun p => X p ^ 2) (volume.restrict (Ioo R (R + 1) ×ˢ Ioo 0 Real.pi)) := by
      have := ((integrable_mul (J h) (J h)).mono_measure hle).const_mul 4
      refine this.congr (f0.mono fun p f1 => ?_)
      simp only; rw [← f1.1]; ring
    rw [← real_inner_self_eq_norm_sq, inner_eq]
    calc ∫ p, ((2 : ℝ) • A₄ h : H) p * ((2 : ℝ) • A₄ h : H) p ∂mu
        = ∫ p, (2 * (deriv χ (p.1 - R) * ∫ x in Ioc 0 p.1, h (x, p.2))) ^ 2 ∂mu :=
          integral_congr_ae (hE.mono fun p f1 => by simp only [f1]; ring)
      _ = ∫ p in Ioo R (R + 1) ×ˢ Ioo 0 Real.pi, (2 * (deriv χ (p.1 - R) * ∫ x in Ioc 0 p.1, h (x, p.2))) ^ 2 := by
          refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_strip hsub fun p hp => ?_
          rw [h3 _ fun f1 => hp.2 ⟨⟨by linarith [f1.1], by linarith [f1.2]⟩, hp.1.2⟩]; ring
      _ ≤ ∫ p in Ioo R (R + 1) ×ˢ Ioo 0 Real.pi, D ^ 2 * X p ^ 2 := by
          refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (hXi.const_mul _) (f0.mono fun p f1 => ?_)
          simp only
          rw [← f1.2, show ∀ x y : ℝ, (2 * (x * y)) ^ 2 = x ^ 2 * (2 * y) ^ 2 by intros; ring]
          have := pow_le_pow_left₀ (abs_nonneg _) (h2 (p.1 - R)) 2
          rw [sq_abs] at this
          gcongr
      _ ≤ D ^ 2 * C := by rw [integral_const_mul]; gcongr
  · filter_upwards [hE] with p f1 f2
    rw [f1, h3 _ fun f3 => by linarith [f3.1]]; ring
  · refine cut_mem (half_pos hs) (by linarith : s₁ / 2 ≤ R + 1) hχR (fun s => h1 _) hD k1 k2 k3 e2 e4 ?_ ?_
    · filter_upwards [hq1, e3] with p f1 f2
      rw [f1]
      rcases le_or_gt (R + 1) p.1 with f3 | f3
      · rw [k2 _ f3]; ring
      · rw [f2 f3.le]
    · filter_upwards [hq2, Lp.coeFn_add q₂ ((2 : ℝ) • A₄ h), hE, e1, e3, hl] with p f1 f2 f3 f4 f5 f6
      rw [f2, Pi.add_apply, f1, f3, hd]
      congr 1
      rcases le_or_gt (R + 1) p.1 with f7 | f7
      · rw [k2 _ f7]; ring
      · rw [← f4 f7.le, f5 f7.le]
        split_ifs with f8
        · rfl
        · rw [f6 (by linarith)]; ring

theorem good {q : H × H} (hq : InDomain m n lam c closed q) {s₁ : ℝ} (h1 : 0 < s₁)
    (hl : ∀ᵐ p ∂mu, p.1 < s₁ → q.1 p = 0) {C : ℝ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hb : ∀ k, ∫ p in Ioo (R k) (R k + 1) ×ˢ Ioo 0 Real.pi,
      (∫ x in (0 : ℝ)..p.1, (q.2 (x, p.2) - potential m n lam c (x, p.2) * q.1 (x, p.2))) ^ 2 ≤ C) :
    q ∈ stripGraph m n lam c closed := by
  obtain ⟨χ, k0, k1, k2, k3, ⟨D, hD, k4⟩, k5, -⟩ := exists_cut
  have hms : ∀ k, Measurable fun p : ℝ × ℝ => χ (p.1 - R k) := fun k => k0.continuous.measurable.comp (by fun_prop)
  have hM := fun k => exists_mul (a := fun p => χ (p.1 - R k)) zero_le_one (hms k).aestronglyMeasurable (.of_forall fun p => k3 _)
  choose M hM _ using hM
  have key : ∀ k, ∃ E : H, s₁ ≤ R k → ‖E‖ ^ 2 ≤ D ^ 2 * C ∧ (∀ᵐ p ∂mu, p.1 ≤ R k → E p = 0) ∧
      (M k q.1, M k q.2 + E) ∈ stripGraph m n lam c closed := fun k => by
    by_cases h : s₁ ≤ R k
    · obtain ⟨E, hE⟩ := band_pair k0 k2 k3 hD k4 k5 hq h1 hl h (hb k) (hM k q.1) (hM k q.2)
      exact ⟨E, fun _ => hE⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose E hE using key
  have hev : ∀ᶠ k in atTop, s₁ ≤ R k := hR.eventually_ge_atTop s₁
  have hlim : ∀ v u : H, Tendsto (fun k => inner ℝ u (M k v)) atTop (𝓝 (inner ℝ u v)) := fun v u => by
    refine tendsto_inner_mul (a := fun k p => χ (p.1 - R k)) (b := fun _ => 1) (C := 1) (fun k => .of_forall fun p => k3 _)
      (.of_forall fun p => ?_) (fun k => hM k v) (.of_forall fun p => (one_mul _).symm) u
    exact tendsto_const_nhds.congr' ((hR.eventually_ge_atTop p.1).mono fun k hk => (k1 _ (by linarith)).symm)
  refine mem_of_weak isClosed_stripGraph (p := fun k => (M k q.1, M k q.2 + E k)) (hev.mono fun k hk => (hE k hk).2.2) (hlim q.1) fun u => ?_
  -- the error tends to zero weakly
  have hms' : ∀ k, MeasurableSet {p : ℝ × ℝ | R k < p.1} := fun k => measurableSet_lt measurable_const measurable_fst
  have hN := fun k => exists_mul (a := {p : ℝ × ℝ | R k < p.1}.indicator fun _ => 1) zero_le_one
    (measurable_const.indicator (hms' k)).aestronglyMeasurable (.of_forall fun p => by
      by_cases h : p ∈ {p : ℝ × ℝ | R k < p.1} <;> simp [indicator, h])
  choose N hN _ using hN
  have hNu : Tendsto (fun k => ‖N k u‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => inner ℝ u (N k u)) atTop (𝓝 (inner ℝ u (0 : H))) := by
      refine tendsto_inner_mul (a := fun k => {p : ℝ × ℝ | R k < p.1}.indicator fun _ => (1 : ℝ)) (b := fun _ => (0 : ℝ)) (C := 1) (fun k => .of_forall fun p => ?_) (.of_forall fun p => ?_) (fun k => hN k u)
        ((Lp.coeFn_zero ℝ 2 mu).mono fun p hp => by rw [hp]; simp) u
      · by_cases h : p ∈ {p : ℝ × ℝ | R k < p.1} <;> simp [indicator, h]
      · refine tendsto_const_nhds.congr' ((hR.eventually_ge_atTop p.1).mono fun k hk => ?_)
        exact (indicator_of_notMem (s := {p : ℝ × ℝ | R k < p.1}) (fun h : R k < p.1 => absurd h (not_lt.2 hk)) _).symm
    rw [inner_zero_right] at h2
    have h3 : ∀ k, ‖N k u‖ = √(inner ℝ u (N k u)) := fun k => by
      rw [← Real.sqrt_sq (norm_nonneg (N k u)), ← real_inner_self_eq_norm_sq, inner_eq, inner_eq]
      congr 1
      refine integral_congr_ae ((hN k u).mono fun p hp => ?_)
      simp only [hp]
      by_cases h : p ∈ {p : ℝ × ℝ | R k < p.1}
      · rw [indicator_of_mem h]; ring
      · rw [indicator_of_notMem h]; ring
    simp_rw [h3]
    simpa using h2.sqrt
  have hEu : Tendsto (fun k => inner ℝ u (E k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (hev.mono fun k hk => ?_) (by simpa using hNu.mul_const √(D ^ 2 * C))
    have h2 : inner ℝ u (E k) = inner ℝ (N k u) (E k) := by
      rw [inner_eq, inner_eq]
      refine integral_congr_ae ?_
      filter_upwards [hN k u, (hE k hk).2.1] with p f1 f2
      simp only [f1]
      by_cases h : p ∈ {p : ℝ × ℝ | R k < p.1}
      · rw [indicator_of_mem h, one_mul]
      · rw [indicator_of_notMem h, f2 (not_lt.1 h)]; ring
    rw [h2]
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    exact Real.le_sqrt_of_sq_le (hE k hk).1
  simp only [inner_add_right]
  simpa using (hlim q.2 u).add hEu

/-- For a pair with support in `s ≤ s₀` the derivative `F_t` vanishes for `s > s₀`. -/
theorem band {q : H × H} (hq : InDomain m n lam c closed q) {s₁ s₀ : ℝ} (h1 : 0 < s₁)
    (hl : ∀ᵐ p ∂mu, p.1 < s₁ → q.1 p = 0) (hr : ∀ᵐ p ∂mu, s₀ ≤ p.1 → q.1 p = 0) : q ∈ stripGraph m n lam c closed := by
  set r := max s₀ s₁ with hrd
  have hr1 : s₁ ≤ r := le_max_right _ _
  have hr0 : 0 ≤ r := h1.le.trans hr1
  refine good hq h1 hl (C := 0) (R := fun k : ℕ => r + k) (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop) fun k => ?_
  set S : ℝ := r + k + 1 with hS
  have hrS : r ≤ S := by have := k.cast_nonneg (α := ℝ); linarith
  obtain ⟨h, -, -, -, -, e5, e6⟩ := exists_mixed hq h1 hl (hr1.trans hrS)
  have e6 := e6 r hr0 (hr.mono fun p h2 h3 => h2 ((le_max_left _ _).trans h3))
  obtain ⟨J, hJ⟩ := exists_sprim (hr0.trans hrS)
  have hms : MeasurableSet (Ioi r ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_Ioi.prod .univ
  have hz : IntegrableOn ((Ioi r ×ˢ univ).indicator (J h)) (box S Real.pi) := (integrableOn_box (J h) S).indicator hms
  -- the slices of `J h`
  have hsl : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ y ∂nu, J h (x, y) = if x ≤ S then ∫ z in Ioc 0 x, h (z, y) else 0 := by
    have h2 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod nu, J h p = if p.1 ≤ S then ∫ z in Ioc 0 p.1, h (z, p.2) else 0 := by
      rw [← mu_eq]; exact hJ h
    exact (ae_restrict_iff' measurableSet_Ioi).1 (Measure.ae_ae_of_ae_prod h2)
  have h0 := ae_eq_zero_of_dprim (hr0.trans hrS) Real.pi_pos.le hz fun s hs t ht => by
    rw [dprim_iter (hz.mono_set (box_mono hs.2 ht.2))]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hsl, ae_restrict_mem measurableSet_Ioc] with x h2 hx
    by_cases h' : r < x
    · have hxS := hx.2.trans hs.2
      refine Eq.trans ?_ (e6 x ⟨h', hxS⟩ t ht)
      rw [dprim_iter' ((integrableOn_box h S).mono_set (box_mono hxS ht.2)), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      have h3 := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) (h2 hx.1)
      refine integral_congr_ae ?_
      filter_upwards [h3] with y hy
      rw [ite_eq_left hxS] at hy
      exact (indicator_of_mem (show (x, y) ∈ (Ioi r ×ˢ univ : Set (ℝ × ℝ)) from ⟨h', trivial⟩) _).trans hy
    · exact integral_eq_zero_of_ae (.of_forall fun y => indicator_of_notMem (fun h'' => h' h''.1) _)
  have h2 := ae_restrict_of_ae (s := strip) ((ae_restrict_iff' (measurableSet_box _ _)).1 h0)
  have hsub : (Ioo (r + k) (r + k + 1) ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ strip :=
    Set.prod_mono (fun x (hx : x ∈ Ioo (r + k) (r + k + 1)) => by
      have := k.cast_nonneg (α := ℝ); exact lt_of_le_of_lt (by linarith) hx.1) le_rfl
  have hle := Measure.restrict_mono (μ := volume) hsub le_rfl
  refine (integral_eq_zero_of_ae ?_).le
  filter_upwards [ae_mono hle h2, ae_mono hle (hJ h), ae_mono hle e5, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
    with p f1 f2 f3 f4
  have f5 := k.cast_nonneg (α := ℝ)
  have f6 : r < p.1 := lt_of_le_of_lt (by linarith) f4.1.1
  have f7 : p.1 ≤ S := f4.1.2.le
  have f8 := f1 ⟨⟨hr0.trans_lt f6, f7⟩, f4.2.1, f4.2.2.le⟩
  rw [indicator_of_mem (show p ∈ (Ioi r ×ˢ univ : Set (ℝ × ℝ)) from ⟨f6, trivial⟩), f2, ite_eq_left f7, f3 f7] at f8
  rw [intervalIntegral.integral_of_le (hr0.trans f6.le)]
  have : ∀ x : ℝ, 1 / 2 * x = 0 → x ^ 2 = 0 := fun x hx => by rw [show x = 0 by linarith]; ring
  exact this _ f8

end HalfStrip.Tail
