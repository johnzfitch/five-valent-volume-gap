/-
"Which Wave at Zero?" (`masses.tex`), Section 2, the left end: radial cutoffs of a pair with the data at the corners are in the graphs of `H` and `H*`.
-/
import ZeroWaves.WaveLeftA
import ZeroWaves.WaveLocF
import ZeroWaves.WaveLocG
import ZeroWaves.WaveCorner
import ZeroWaves.WaveDefs

namespace ZeroWaves.LeftC

open MeasureTheory Filter Topology Set HalfStrip HalfStrip.Corner PhaseRule.LinearTest ZeroWaves.LeftA ZeroWaves.LocF ZeroWaves.LocG PrescribedMean
open scoped ContDiff

/-- An identity for the test functions passes to the closed graph. -/
theorem graph_test {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] {S : Set (H₁ × H₂)} {u : H₂} {v : H₁}
    (h : ∀ x ∈ S, inner ℝ x.2 u = inner ℝ x.1 v) : ∀ x ∈ (Submodule.span ℝ S).topologicalClosure, inner ℝ x.2 u = inner ℝ x.1 v := by
  have hclosed : IsClosed {x : H₁ × H₂ | inner ℝ x.2 u = inner ℝ x.1 v} := isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  refine fun x hx => closure_minimal (fun x hx => ?_) hclosed hx
  refine Submodule.span_induction (p := fun x _ => inner ℝ x.2 u = inner ℝ x.1 v) (fun x hx => h x hx) ?_ ?_ ?_ hx
  · simp
  · intro x y _ _ hx hy; rw [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_left, hx, hy]
  · intro c x _ hx; rw [Prod.smul_fst, Prod.smul_snd, inner_smul_left, inner_smul_left, hx]

/-- A radial cutoff. -/
structure Cut (χ : ℝ → ℝ) (a b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  one : ∀ y ≤ a, χ y = 1
  zero : ∀ y, b ≤ y → χ y = 0

namespace Cut
variable {χ : ℝ → ℝ} {a b : ℝ} (h : Cut χ a b)
include h

theorem hd (y : ℝ) : HasDerivAt χ (deriv χ y) y := ((h.smooth.differentiable (by simp)) y).hasDerivAt
theorem cont' : Continuous (deriv χ) := h.smooth.continuous_deriv (by simp)

theorem d_one {y : ℝ} (hy : y ≤ a) : deriv χ y = 0 :=
  (uniqueDiffOn_Iic y y self_mem_Iic).eq_deriv _ (h.hd y).hasDerivWithinAt
    ((hasDerivWithinAt_const y (Iic y) (1 : ℝ)).congr (fun x hx => h.one x (le_trans hx hy)) (h.one y hy))

theorem d_zero {y : ℝ} (hy : b ≤ y) : deriv χ y = 0 :=
  (uniqueDiffOn_Ici y y self_mem_Ici).eq_deriv _ (h.hd y).hasDerivWithinAt
    ((hasDerivWithinAt_const y (Ici y) (0 : ℝ)).congr (fun x hx => h.zero x (le_trans hy hx)) (h.zero y hy))

theorem bdd : ∃ M, 0 ≤ M ∧ ∀ y, 0 ≤ y → |χ y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn h.smooth.continuous.continuousOn
  refine ⟨|M|, abs_nonneg M, fun y hy => ?_⟩
  rcases le_total y b with h1 | h1
  · exact (hM y ⟨hy, h1⟩).trans (le_abs_self M)
  · rw [h.zero y h1, abs_zero]; exact abs_nonneg M
end Cut

/-- A continuous function with bounded support that is bounded at the corners. -/
theorem exp_bound {A : ℝ × ℝ → ℝ} {b C r : ℝ} (hA : ContinuousOn A Dm) (hr : 0 < r) (hC : ∀ p ∈ Dm, dist p (0, 0) ≤ r ∨ dist p (0, Real.pi) ≤ r → |A p| ≤ C)
    (hz : ∀ p ∈ Dm, b ≤ p.1 → A p = 0) : ∃ M, 0 ≤ M ∧ ∀ p ∈ Dm, |A p| ≤ M * Real.exp (-p.1) := by
  have hK : IsCompact ((Icc 0 b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ∩ {p | r ≤ dist p (0, 0) ∧ r ≤ dist p (0, Real.pi)}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le (f := fun _ => r) (g := fun p : ℝ × ℝ => dist p (0, 0)) (by fun_prop) (by fun_prop)).inter
        (isClosed_le (f := fun _ => r) (g := fun p : ℝ × ℝ => dist p (0, Real.pi)) (by fun_prop) (by fun_prop)))
  have hKs : ((Icc 0 b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ∩ {p | r ≤ dist p (0, 0) ∧ r ≤ dist p (0, Real.pi)}) ⊆ Dm := fun p hp =>
    ⟨⟨hp.1.1.1, hp.1.2⟩, fun h => by have := hp.2.1; rw [h, dist_self] at this; linarith, fun h => by
      have := hp.2.2; rw [h, dist_self] at this; linarith⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hA.mono hKs)
  refine ⟨(|C| + |M|) * Real.exp b, by positivity, fun p hp => ?_⟩
  by_cases hb : b ≤ p.1
  · rw [hz p hp hb, abs_zero]; positivity
  have h1 : |A p| ≤ |C| + |M| := by
    by_cases h2 : dist p (0, 0) ≤ r ∨ dist p (0, Real.pi) ≤ r
    · linarith [hC p hp h2, le_abs_self C, abs_nonneg M]
    · push Not at h2
      linarith [hM p ⟨⟨⟨hp.1.1, (not_le.1 hb).le⟩, hp.1.2⟩, h2.1.le, h2.2.le⟩, le_abs_self M, abs_nonneg C, Real.norm_eq_abs (A p)]
  rw [mul_assoc, ← Real.exp_add]
  exact h1.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith)))

/-- The product of the derivative of a cutoff with a function on `s > 0`. -/
theorem cont_cut {χ : ℝ → ℝ} {a b : ℝ} (h : Cut χ a b) (ha : 0 < a) {B : ℝ × ℝ → ℝ} (hB : ContinuousOn B {p | 0 < p.1}) :
    ContinuousOn (fun p : ℝ × ℝ => deriv χ p.1 * B p) Dm := fun p hp => by
  have hO : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h0 : 0 < p.1
  · exact (h.cont'.comp continuous_fst).continuousAt.mul (hB.continuousAt (hO.mem_nhds h0))
  · have h2 : (fun p : ℝ × ℝ => deriv χ p.1 * B p) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (show p.1 < a by linarith [not_lt.1 h0])] with q hq
      rw [h.d_one (le_of_lt hq), zero_mul]
    exact h2.continuousAt

variable {m dn : ℕ} {σ : ℝ} {F G Fs Gs Ft Gt : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} {a b : ℝ}

/-- **The cutoff of `F`.** -/
theorem cutF (P : Pt (potential m (dn / 2) 0 0) σ (Even dn) F G Fs Gs) (h : Cut χ a b) (ha : 0 < a) (hFt : ContinuousOn Ft {p | 0 < p.1})
    (hd : ∀ p ∈ Dm, 0 < p.1 → HasDerivAt (fun t => F (p.1, t)) (Ft p) p.2) :
    ∃ q ∈ leftGraph m dn, q.1 =ᵐ[volume.restrict (cyl (Ioi 0))] (fun p => χ p.1 * F p) ∧
      q.2 =ᵐ[volume.restrict (cyl (Ioi 0))] fun p => σ * (χ p.1 * G p) + 2 * deriv χ p.1 * Ft p := by
  have hχc : Continuous fun p : ℝ × ℝ => χ p.1 := h.smooth.continuous.comp continuous_fst
  have hχc' : Continuous fun p : ℝ × ℝ => deriv χ p.1 := h.cont'.comp continuous_fst
  have cH : ContinuousOn (fun p => σ * (χ p.1 * G p) + 2 * deriv χ p.1 * Ft p) Dm := by
    refine ((hχc.continuousOn.mul P.cG).const_mul σ).add ?_
    exact ((cont_cut h ha hFt).const_mul 2).congr fun p _ => by ring
  obtain ⟨C, r, hC, hr, hr1, hc⟩ := P.corner
  have hcorner : ∀ p ∈ Dm, (dist p (0, 0) ≤ min r a → |χ p.1 * F p| ≤ (1 + |σ|) * C * dist p (0, 0) ^ (1 / 2 : ℝ) ∧
        |σ * (χ p.1 * G p) + 2 * deriv χ p.1 * Ft p| ≤ (1 + |σ|) * C * dist p (0, 0) ^ (1 / 2 : ℝ)) ∧
      (dist p (0, Real.pi) ≤ min r a → |χ p.1 * F p| ≤ (1 + |σ|) * C * dist p (0, Real.pi) ^ (1 / 2 : ℝ) ∧
        |σ * (χ p.1 * G p) + 2 * deriv χ p.1 * Ft p| ≤ (1 + |σ|) * C * dist p (0, Real.pi) ^ (1 / 2 : ℝ)) := fun p hp => by
    have key : ∀ t₀ : ℝ, dist p (0, t₀) ≤ min r a → |F p| ≤ C * dist p (0, t₀) ^ (1 / 2 : ℝ) ∧ |G p| ≤ C * dist p (0, t₀) ^ (1 / 2 : ℝ) →
        |χ p.1 * F p| ≤ (1 + |σ|) * C * dist p (0, t₀) ^ (1 / 2 : ℝ) ∧
        |σ * (χ p.1 * G p) + 2 * deriv χ p.1 * Ft p| ≤ (1 + |σ|) * C * dist p (0, t₀) ^ (1 / 2 : ℝ) := fun t₀ h1 h2 => by
      have h3 : p.1 ≤ a := by
        refine (le_abs_self p.1).trans (le_trans ?_ (h1.trans (min_le_right _ _)))
        rw [Prod.dist_eq, Real.dist_eq, sub_zero]; exact le_max_left _ _
      rw [h.one _ h3, h.d_one h3, mul_zero, zero_mul, add_zero, one_mul, one_mul, abs_mul]
      have h4 : 0 ≤ C * dist p (0, t₀) ^ (1 / 2 : ℝ) := by positivity
      constructor
      · nlinarith [h2.1, abs_nonneg σ]
      · nlinarith [mul_le_mul_of_nonneg_left h2.2 (abs_nonneg σ)]
    exact ⟨fun h1 => key 0 h1 ((hc p hp).1 (h1.trans (min_le_left _ _))), fun h1 => key _ h1 ((hc p hp).2 (h1.trans (min_le_left _ _)))⟩
  have hsmall : ∀ d : ℝ, 0 ≤ d → d ≤ min r a → (1 + |σ|) * C * d ^ (1 / 2 : ℝ) ≤ (1 + |σ|) * C := fun d h0 h1 =>
    mul_le_of_le_one_right (by positivity) (Real.rpow_le_one h0 (h1.trans ((min_le_left _ _).trans hr1)) (by norm_num))
  have hra : 0 < min r a := lt_min hr ha
  obtain ⟨M₁, hM1, b1⟩ := exp_bound (A := fun p => χ p.1 * F p) (b := b) (C := (1 + |σ|) * C) (hχc.continuousOn.mul P.cF) hra (fun p hp hh => by
    rcases hh with hh | hh
    · exact ((hcorner p hp).1 hh).1.trans (hsmall _ dist_nonneg hh)
    · exact ((hcorner p hp).2 hh).1.trans (hsmall _ dist_nonneg hh)) fun p _ hb => by simp only [h.zero _ hb, zero_mul]
  obtain ⟨M₂, hM2, b2⟩ := exp_bound (A := fun p => σ * (χ p.1 * G p) + 2 * deriv χ p.1 * Ft p) (b := b) (C := (1 + |σ|) * C) cH hra (fun p hp hh => by
    rcases hh with hh | hh
    · exact ((hcorner p hp).1 hh).2.trans (hsmall _ dist_nonneg hh)
    · exact ((hcorner p hp).2 hh).2.trans (hsmall _ dist_nonneg hh)) fun p _ hb => by simp only [h.zero _ hb, h.d_zero hb]; ring
  have Q : PF (potential m (dn / 2) 0 0) (Even dn) (fun p => χ p.1 * F p) (fun p => σ * (χ p.1 * G p) + 2 * deriv χ p.1 * Ft p)
      (fun p => deriv χ p.1 * F p + χ p.1 * Fs p) := {
    dF := fun p hp => (h.hd p.1).mul (P.dF p hp)
    dFt := fun p hp => by
      by_cases h0 : 0 < p.1
      · refine (((hd p hp h0).const_mul (deriv χ p.1)).add ((P.dFt p hp).const_mul (χ p.1))).congr_deriv ?_
        ring
      · have h1 : deriv χ p.1 = 0 := h.d_one (by linarith [not_lt.1 h0])
        simp only [h1, zero_mul, zero_add, mul_zero, add_zero]
        exact ((P.dFt p hp).const_mul _).congr_deriv (by ring)
    cF := hχc.continuousOn.mul P.cF
    cG := cH
    cFs := (hχc'.continuousOn.mul P.cF).add (hχc.continuousOn.mul P.cFs)
    left := fun t ht => by simp only [P.left t ht, mul_zero]
    low := fun s hs => by simp only [P.low s hs, mul_zero]
    high := fun hc s hs => by simp only [P.high hc s hs, mul_zero]
    corner := ⟨(1 + |σ|) * C, min r a, by positivity, hra, (min_le_left _ _).trans hr1, hcorner⟩
    bound := ⟨M₁ + M₂, by positivity, fun p hp => ⟨(b1 p hp).trans (by gcongr; linarith), (b2 p hp).trans (by gcongr; linarith)⟩⟩ }
  obtain ⟨L1, L2⟩ := Q.memLp
  have hq := Q.inDomain (q := (L1.toLp _, L2.toLp _)) L1.coeFn_toLp L2.coeFn_toLp
  refine ⟨(L1.toLp _, L2.toLp _), Corn.mem_local hq (b := b) ?_, L1.coeFn_toLp, L2.coeFn_toLp⟩
  filter_upwards [L1.coeFn_toLp] with p h1 h2
  rw [h1, h.zero _ h2, zero_mul]

/-- **The cutoff of `G`.** -/
theorem cutG (P : Pt (potential m (dn / 2) 0 0) σ (Even dn) F G Fs Gs) (h : Cut χ a b) (ha : 0 < a) (hGt : ContinuousOn Gt {p | 0 < p.1})
    (hd : ∀ p ∈ Dm, 0 < p.1 → HasDerivAt (fun t => G (p.1, t)) (Gt p) p.2) :
    ∃ u v : Cyl (Ioi 0), u =ᵐ[volume.restrict (cyl (Ioi 0))] (fun p => χ p.1 * G p) ∧
      v =ᵐ[volume.restrict (cyl (Ioi 0))] (fun p => σ * (χ p.1 * F p) + 2 * deriv χ p.1 * Gt p) ∧
      ∀ x ∈ leftGraph m dn, inner ℝ x.2 u = inner ℝ x.1 v := by
  have hχc : Continuous fun p : ℝ × ℝ => χ p.1 := h.smooth.continuous.comp continuous_fst
  have hχc' : Continuous fun p : ℝ × ℝ => deriv χ p.1 := h.cont'.comp continuous_fst
  have cH : ContinuousOn (fun p => σ * (χ p.1 * F p) + 2 * deriv χ p.1 * Gt p) Dm := by
    refine ((hχc.continuousOn.mul P.cF).const_mul σ).add ?_
    exact ((cont_cut h ha hGt).const_mul 2).congr fun p _ => by ring
  obtain ⟨C, r, hC, hr, hr1, hc⟩ := P.corner
  have hra : 0 < min r a := lt_min hr ha
  have hcorner : ∀ p ∈ Dm, dist p (0, 0) ≤ min r a ∨ dist p (0, Real.pi) ≤ min r a → |χ p.1 * G p| ≤ (1 + |σ|) * C ∧
      |σ * (χ p.1 * F p) + 2 * deriv χ p.1 * Gt p| ≤ (1 + |σ|) * C := fun p hp hh => by
    have key : ∀ t₀ : ℝ, dist p (0, t₀) ≤ min r a → |F p| ≤ C * dist p (0, t₀) ^ (1 / 2 : ℝ) ∧ |G p| ≤ C * dist p (0, t₀) ^ (1 / 2 : ℝ) →
        |χ p.1 * G p| ≤ (1 + |σ|) * C ∧ |σ * (χ p.1 * F p) + 2 * deriv χ p.1 * Gt p| ≤ (1 + |σ|) * C := fun t₀ h1 h2 => by
      have h3 : p.1 ≤ a := by
        refine (le_abs_self p.1).trans (le_trans ?_ (h1.trans (min_le_right _ _)))
        rw [Prod.dist_eq, Real.dist_eq, sub_zero]; exact le_max_left _ _
      have h5 := Real.rpow_le_one (dist_nonneg (x := p) (y := (0, t₀))) (h1.trans ((min_le_left _ _).trans hr1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h6 : C * dist p (0, t₀) ^ (1 / 2 : ℝ) ≤ C := mul_le_of_le_one_right hC h5
      rw [h.one _ h3, h.d_one h3, mul_zero, zero_mul, add_zero, one_mul, one_mul, abs_mul]
      constructor
      · nlinarith [h2.2, abs_nonneg σ, mul_nonneg (abs_nonneg σ) hC]
      · nlinarith [mul_le_mul_of_nonneg_left (h2.1.trans h6) (abs_nonneg σ)]
    rcases hh with hh | hh
    · exact key 0 hh ((hc p hp).1 (hh.trans (min_le_left _ _)))
    · exact key _ hh ((hc p hp).2 (hh.trans (min_le_left _ _)))
  obtain ⟨M₁, hM1, b1⟩ := exp_bound (A := fun p => χ p.1 * G p) (b := b) (hχc.continuousOn.mul P.cG) hra (fun p hp hh => (hcorner p hp hh).1)
    fun p _ hb => by simp only [h.zero _ hb, zero_mul]
  obtain ⟨M₂, hM2, b2⟩ := exp_bound (A := fun p => σ * (χ p.1 * F p) + 2 * deriv χ p.1 * Gt p) (b := b) cH hra (fun p hp hh => (hcorner p hp hh).2)
    fun p _ hb => by simp only [h.zero _ hb, h.d_zero hb]; ring
  have Q : PG (potential m (dn / 2) 0 0) (Even dn) (fun p => χ p.1 * G p) (fun p => σ * (χ p.1 * F p) + 2 * deriv χ p.1 * Gt p)
      (fun p => deriv χ p.1 * G p + χ p.1 * Gs p) := {
    dG := fun p hp => (h.hd p.1).mul (P.dG p hp)
    dGt := fun p hp => by
      by_cases h0 : 0 < p.1
      · refine (((hd p hp h0).const_mul (deriv χ p.1)).add ((P.dGt p hp).const_mul (χ p.1))).congr_deriv ?_
        ring
      · have h1 : deriv χ p.1 = 0 := h.d_one (by linarith [not_lt.1 h0])
        simp only [h1, zero_mul, zero_add, mul_zero, add_zero]
        exact ((P.dGt p hp).const_mul _).congr_deriv (by ring)
    cG := hχc.continuousOn.mul P.cG
    cF := cH
    cGs := (hχc'.continuousOn.mul P.cG).add (hχc.continuousOn.mul P.cGs)
    free := fun hc s hs => by simp only [P.free hc s hs, mul_zero] }
  have hs : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  have mem : ∀ {A : ℝ × ℝ → ℝ} {M : ℝ}, ContinuousOn A Dm → (∀ p ∈ Dm, |A p| ≤ M * Real.exp (-p.1)) → 0 ≤ M → MemLp A 2 (volume.restrict strip) := by
    intro A M hA hM hM0
    have h1 : MemLp (fun p : ℝ × ℝ => M * Real.exp (-p.1)) 2 (volume.restrict strip) := by
      refine MemLp.const_mul ?_ M
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      have h2 : Integrable (fun s : ℝ => Real.exp (-2 * s)) (volume.restrict (Ioi 0)) := integrableOn_exp_mul_Ioi (by norm_num) 0
      have h3 := h2.mul_prod (ν := volume.restrict (Ioo 0 Real.pi)) (g := fun _ : ℝ => (1 : ℝ)) (integrable_const _)
      rw [Measure.prod_restrict] at h3
      refine h3.congr (Eventually.of_forall fun p => ?_)
      simp only [mul_one]
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine h1.mono ((hA.mono strip_sub).aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with p hp
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact hM p (strip_sub hp)
  have L1 := mem (hχc.continuousOn.mul P.cG) b1 hM1
  have L2 := mem cH b2 hM2
  refine ⟨L1.toLp _, L2.toLp _, L1.coeFn_toLp, L2.coeFn_toLp, ?_⟩
  refine graph_test ?_
  rintro x ⟨φ, h1, h2, h3⟩
  refine (inner_eq x.2 _ h3 L1.coeFn_toLp).trans (Eq.trans ?_ (inner_eq x.1 _ h2 L2.coeFn_toLp).symm)
  exact Q.weak h1

end ZeroWaves.LeftC
