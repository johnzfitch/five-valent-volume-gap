/-
The left end, part 21: a pair for `(m, 1/2)` on the lower half and a reflected pair for `(n, 1/2)` on the upper half, glued at `t = π/2`. The difference
to the operator for `(m, n)` is a compact operator of the data.
-/
import PrescribedMean.LeftPhi

namespace PrescribedMean.LeftGlue

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit LeftHom LeftNorm LeftSeq LeftExt LeftFred LeftPhi

theorem hf1 : (((1 : ℕ) : ℝ) / 2) = 1 / 2 := by norm_num

/-- The glued function. -/
noncomputable def gl (F₁ F₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := lo.indicator F₁ p + loᶜ.indicator (fun p => F₂ (Corner.flip p)) p

/-- The product of the glued function with the difference of the potentials. -/
noncomputable def gd (m n : ℝ) (F₁ F₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  lo.indicator (fun p => (V m n p - V m (1 / 2) p) * F₁ p) p + loᶜ.indicator (fun p => -((V n m (Corner.flip p) - V n (1 / 2) (Corner.flip p)) * F₂ (Corner.flip p))) p

theorem gl_lo {F₁ F₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p ∈ lo) : gl F₁ F₂ p = F₁ p := by
  rw [gl, indicator_of_mem h, indicator_of_notMem (by simpa using h), add_zero]

theorem gl_hi {F₁ F₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p ∉ lo) : gl F₁ F₂ p = F₂ (Corner.flip p) := by
  rw [gl, indicator_of_notMem h, indicator_of_mem (by simpa using h), zero_add]

theorem gd_lo {m n : ℝ} {F₁ F₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p ∈ lo) : gd m n F₁ F₂ p = (V m n p - V m (1 / 2) p) * F₁ p := by
  rw [gd, indicator_of_mem h, indicator_of_notMem (by simpa using h), add_zero]

theorem gd_hi {m n : ℝ} {F₁ F₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p ∉ lo) :
    gd m n F₁ F₂ p = -((V n m (Corner.flip p) - V n (1 / 2) (Corner.flip p)) * F₂ (Corner.flip p)) := by
  rw [gd, indicator_of_notMem h, indicator_of_mem (by simpa using h), zero_add]

theorem flip_strip {p : ℝ × ℝ} (hp : p ∈ strip) : Corner.flip p ∈ strip := ⟨hp.1, sub_pos.2 hp.2.2, sub_lt_self _ hp.2.1⟩

theorem flip_lo {p : ℝ × ℝ} (h : p ∉ lo) : Corner.flip p ∈ lo := by
  have : Real.pi / 2 < p.2 := not_le.1 h
  change Real.pi - p.2 ≤ Real.pi / 2; linarith

theorem bf_flip (θ t : ℝ) : bf θ (Real.pi - t) = bf θ t := by rw [bf, bf, sub_sub_cancel, add_comm]

theorem flip_aesm {F : ℝ × ℝ → ℝ} (h : AEStronglyMeasurable F (volume.restrict strip)) :
    AEStronglyMeasurable (fun p => F (Corner.flip p)) (volume.restrict strip) := h.comp_quasiMeasurePreserving measurePreserving_flip.quasiMeasurePreserving

theorem gl_aesm {F₁ F₂ : ℝ × ℝ → ℝ} (h1 : AEStronglyMeasurable F₁ (volume.restrict strip)) (h2 : AEStronglyMeasurable F₂ (volume.restrict strip)) :
    AEStronglyMeasurable (gl F₁ F₂) (volume.restrict strip) := (h1.indicator lo_meas).add ((flip_aesm h2).indicator lo_meas.compl)

theorem gd_aesm (m n : ℝ) {F₁ F₂ : ℝ × ℝ → ℝ} (h1 : AEStronglyMeasurable F₁ (volume.restrict strip)) (h2 : AEStronglyMeasurable F₂ (volume.restrict strip)) :
    AEStronglyMeasurable (gd m n F₁ F₂) (volume.restrict strip) :=
  ((((measurable_potential _ _ _ _).sub (measurable_potential _ _ _ _)).aestronglyMeasurable.mul h1).indicator lo_meas).add
    ((flip_aesm (((measurable_potential _ _ _ _).sub (measurable_potential _ _ _ _)).aestronglyMeasurable.mul h2)).neg.indicator lo_meas.compl)

theorem half_bd (m : ℕ) (n : ℝ) : ∃ K, 0 ≤ K ∧ ∀ F G M, Sol m 1 F G → eg F G ≤ M → ∀ p ∈ strip, p ∈ lo →
    |V m n p * F p| ≤ K * √M * (af (3 / 8) p.1 * bf (7 / 8) p.2) ∧ |(V m n p - V m (1 / 2) p) * F p| ≤ K * √M * (Real.exp (-p.1) * (1 + p.1)) := by
  obtain ⟨K, hK, hp⟩ := ptw m 1 (Or.inr rfl)
  set w := |4 * n ^ 2 - 1|
  refine ⟨K + w * K * 8, by positivity, fun F G M h hM p hp' hl => ?_⟩
  obtain ⟨h1, h2⟩ := hp F G M h hM
  have hs : 0 < p.1 := hp'.1
  have a1 := h1 p hp'
  rw [hf1] at a1
  have a2 := pot_low m n (strip_subset_closedStrip hp') hl
  have a3 := h2 p (strip_subset_closedStrip hp')
  have a4 : √(1 + p.1) ≤ 1 + p.1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have a5 : |(V m n p - V m (1 / 2) p) * F p| ≤ w * K * √M * (Real.exp (-p.1) * (1 + p.1)) := by
    rw [abs_mul]
    calc _ ≤ (w * Real.exp (-p.1)) * (K * √M * (1 + p.1)) := mul_le_mul a2 (a3.trans (mul_le_mul_of_nonneg_left a4 (by positivity))) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hE : 0 ≤ Real.exp (-p.1) * (1 + p.1) := by positivity
  have a6 := exp_growth hs.le
  have a7 := bf_low (θ := 7 / 8) (by norm_num) (by norm_num) hp'.2
  have a8 := af_pos (3 / 8) p.1
  have a9 : Real.exp (-p.1) * (1 + p.1) ≤ 8 * (af (3 / 8) p.1 * bf (7 / 8) p.2) := by nlinarith
  have hwK : 0 ≤ w * K * √M := by positivity
  constructor
  · have e : V m n p * F p = V m (1 / 2) p * F p + (V m n p - V m (1 / 2) p) * F p := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add a1 (a5.trans (mul_le_mul_of_nonneg_left a9 hwK))).trans (le_of_eq (by ring)))
  · refine a5.trans (mul_le_mul_of_nonneg_right ?_ hE)
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have : 0 ≤ w * K := by positivity
    linarith

theorem glue_bd (m n : ℕ) : ∃ K, 0 ≤ K ∧ ∀ F₁ G₁ F₂ G₂ M, Sol m 1 F₁ G₁ → eg F₁ G₁ ≤ M → Sol n 1 F₂ G₂ → eg F₂ G₂ ≤ M → ∀ p ∈ strip,
    |V m n p * gl F₁ F₂ p| ≤ K * √M * (af (3 / 8) p.1 * bf (7 / 8) p.2) ∧ |gd m n F₁ F₂ p| ≤ K * √M * (Real.exp (-p.1) * (1 + p.1)) := by
  obtain ⟨K₁, hK1, h1⟩ := half_bd m n
  obtain ⟨K₂, hK2, h2⟩ := half_bd n m
  refine ⟨K₁ + K₂, by positivity, fun F₁ G₁ F₂ G₂ M hF1 hM1 hF2 hM2 p hp => ?_⟩
  have hs : 0 < p.1 := hp.1
  have b1 : 0 ≤ √M * (af (3 / 8) p.1 * bf (7 / 8) p.2) := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (af_pos _ _).le (bf_pos hp.2).le)
  have b2 : 0 ≤ √M * (Real.exp (-p.1) * (1 + p.1)) := by positivity
  by_cases hl : p ∈ lo
  · obtain ⟨a1, a2⟩ := h1 F₁ G₁ M hF1 hM1 p hp hl
    rw [gl_lo hl, gd_lo hl]
    exact ⟨a1.trans (by nlinarith), a2.trans (by nlinarith)⟩
  · obtain ⟨a1, a2⟩ := h2 F₂ G₂ M hF2 hM2 _ (flip_strip hp) (flip_lo hl)
    rw [gl_hi hl, gd_hi hl, abs_neg, pot_flip n m p, neg_mul, abs_neg]
    simp only [Corner.flip, bf_flip] at a1 a2 ⊢
    exact ⟨a1.trans (by nlinarith), a2.trans (by nlinarith)⟩

/-- The two halves of a function. -/
theorem exists_ri : ∃ R : H →L[ℝ] H, ∀ f : H, R f =ᵐ[volume.restrict strip] lo.indicator f := by
  have hm : ∀ f : H, MemLp (lo.indicator f) 2 (volume.restrict strip) := fun f => (Lp.memLp f).indicator lo_meas.nullMeasurableSet
  refine ⟨LinearMap.mkContinuous ⟨⟨fun f => (hm f).toLp _, fun f g => ?_⟩, fun c f => ?_⟩ 1 fun f => ?_, fun f => (hm f).coeFn_toLp⟩
  · refine Lp.ext ?_
    filter_upwards [(hm (f + g)).coeFn_toLp, Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _), (hm f).coeFn_toLp, (hm g).coeFn_toLp, Lp.coeFn_add f g] with p a1 a2 a3 a4 a5
    rw [a1, a2, Pi.add_apply, a3, a4]
    by_cases h : p ∈ lo
    · simp only [indicator_of_mem h, a5, Pi.add_apply]
    · simp only [indicator_of_notMem h, add_zero]
  · refine Lp.ext ?_
    simp only [RingHom.id_apply]
    filter_upwards [(hm (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hm f).toLp _), (hm f).coeFn_toLp, Lp.coeFn_smul c f] with p a1 a2 a3 a5
    rw [a1, a2, Pi.smul_apply, a3]
    by_cases h : p ∈ lo
    · simp only [indicator_of_mem h, a5, Pi.smul_apply]
    · simp only [indicator_of_notMem h, smul_zero]
  · rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(hm f).coeFn_toLp] with p a1
    change ‖(hm f).toLp _ p‖ ≤ _
    rw [a1]; exact norm_indicator_le_norm_self _ _

noncomputable def ri : H →L[ℝ] H := exists_ri.choose

theorem ri_ae (f : H) : ri f =ᵐ[volume.restrict strip] lo.indicator f := exists_ri.choose_spec f

noncomputable def rj : H →L[ℝ] H := -(ri ∘L (exists_flip_op.choose : H →L[ℝ] H))

theorem rj_ae (f : H) : rj f =ᵐ[volume.restrict strip] lo.indicator fun p => -f (Corner.flip p) := by
  have h1 := exists_flip_op.choose_spec.1 f
  have h2 := ri_ae (exists_flip_op.choose f)
  filter_upwards [Lp.coeFn_neg (ri (exists_flip_op.choose f)), h1, h2] with p a1 a2 a3
  change (-(ri (exists_flip_op.choose f)) : H) p = _
  rw [a1, Pi.neg_apply, a3]
  by_cases h : p ∈ lo
  · rw [indicator_of_mem h, indicator_of_mem h, a2]
  · rw [indicator_of_notMem h, indicator_of_notMem h, neg_zero]

end PrescribedMean.LeftGlue
