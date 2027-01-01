/-
The outer part of a tail, 19: the pairings of `f` and `k` with the outer multiplier, their bounds, and the equation.
-/
import HalfStrip.FreeTailOuterLim

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ} {f k : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ}

/-- The part of the outer multiplier (with the conjugate symbol) on the half-line `x > 0`. -/
noncomputable def Mi (c δ : ℝ) (Ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ := mult (c ^ 2 - p.2 ^ 2) (mu δ) (sl Ψ p.2) p.1

/-- The norm of a slice in `L²(dU/⟨U⟩)`. -/
noncomputable def Nm (g : ℝ × ℝ → ℝ) (v : ℝ) : ℝ≥0∞ := (∫⁻ U, ENNReal.ofReal ((bra U)⁻¹ * g (U, v) ^ 2)) ^ (1 / 2 : ℝ)

theorem measurable_Nm {g : ℝ × ℝ → ℝ} (hg : Measurable g) : Measurable (Nm g) := by
  have := continuous_bra.measurable
  unfold Nm
  exact (Measurable.lintegral_prod_left' (f := fun p : ℝ × ℝ => ENNReal.ofReal ((bra p.1)⁻¹ * g p ^ 2)) (by fun_prop)).pow_const _

theorem Nm_le_Nk (g : ℝ × ℝ → ℝ) (v : ℝ) : Nm g v ≤ Nk g v := half_mono (lintegral_mono fun U => ENNReal.ofReal_le_ofReal
  (mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ (one_le_bra U)).trans (one_le_bra U)) (sq_nonneg _)))

/-- Cauchy-Schwarz on a slice with the weight `1/⟨U⟩` on the first factor. -/
theorem cs_bra' {g : ℝ → ℝ} (hg : Measurable g) {G : ℝ → ℂ} (hG : AEStronglyMeasurable G) :
    ∫⁻ U, ‖(g U : ℂ) * G U‖ₑ ≤ (∫⁻ U, ENNReal.ofReal ((bra U)⁻¹ * g U ^ 2)) ^ (1 / 2 : ℝ) * (∫⁻ U, ENNReal.ofReal (bra U) * ‖G U‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hb := continuous_bra.measurable
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine le_rpow_half ?_
  have h := lintegral_cs (μ := volume) (f := fun U => ENNReal.ofReal (√(bra U)⁻¹ * |g U|)) (g := fun U => ENNReal.ofReal (√(bra U)) * ‖G U‖ₑ) (by fun_prop)
    (by have := hG.enorm; fun_prop)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 2; ext U
    have hp := bra_pos U
    rw [enorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm, ← Real.sqrt_mul (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne', Real.sqrt_one, one_mul,
      ← ofReal_norm (g U : ℂ), Complex.norm_real, Real.norm_eq_abs]
  · congr 1
    · congr 1; ext U
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (inv_pos.mpr (bra_pos U)).le, sq_abs]
    · congr 1; ext U
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (bra_pos U).le]

/-- Cauchy-Schwarz in `v`, with the weight `w`. -/
theorem cs_wall {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ v in Ioo (-c) c, F v * G v ≤ (∫⁻ v in Ioo (-c) c, F v ^ 2 * ENNReal.ofReal (wall c v)) ^ (1 / 2 : ℝ) *
      (∫⁻ v in Ioo (-c) c, G v ^ 2 * ENNReal.ofReal (wall c v)⁻¹) ^ (1 / 2 : ℝ) := by
  have hw := measurable_wall c
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine le_rpow_half ?_
  have h := lintegral_cs (μ := volume.restrict (Ioo (-c) c)) (f := fun v => F v * ENNReal.ofReal (√(wall c v))) (g := fun v => G v * ENNReal.ofReal (√(wall c v)⁻¹))
    (by fun_prop) (by fun_prop)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_mul (wall_pos hv).le, mul_inv_cancel₀ (wall_pos hv).ne']; simp
  · congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (wall_pos hv).le]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (inv_pos.mpr (wall_pos hv)).le]

theorem wall_int (hc : 0 < c) : ∫⁻ v in Ioo (-c) c, ENNReal.ofReal (wall c v) < ⊤ := by
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun v _ => ENNReal.ofReal_le_ofReal (wall_le hc v)) ?_
  simp [ENNReal.mul_lt_top_iff]

theorem wall_inv_int (hc : 0 < c) : ∫⁻ v in Ioo (-c) c, ENNReal.ofReal (wall c v)⁻¹ < ⊤ := (integrable_inv_wall hc).lintegral_lt_top

/-- The square of the norm of `f` in the slices. -/
theorem Nm_sq_int (ht : IsTail c lam U₀ f k) : ∫⁻ v in Ioo (-c) c, Nm f v ^ 2 * ENNReal.ofReal (wall c v)⁻¹ < ⊤ := by
  have hf := ht.meas
  have hb := continuous_bra.measurable
  have hw := measurable_wall c
  refine lt_of_eq_of_lt ?_ ht.normf
  rw [band_measure, lintegral_prod_symm' _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  simp only
  rw [Nm, rpow_half_sq, ← lintegral_mul_const _ (by fun_prop)]
  congr 1; ext U
  rw [← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr (bra_pos U)).le (sq_nonneg _))]; congr 1
  rw [div_eq_mul_inv, mul_inv]; ring

theorem Nm_f_int (hc : 0 < c) (ht : IsTail c lam U₀ f k) : ∫⁻ v in Ioo (-c) c, Nm f v < ⊤ := by
  have h := cs_wall (c := c) (F := fun _ => 1) (G := Nm f) measurable_const (measurable_Nm ht.meas)
  simp only [one_mul, one_pow] at h
  exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (wall_int hc).ne) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Nm_sq_int ht).ne))

theorem alp_zero_eq (δ n b : ℝ) : alp δ n b 0 = muc δ n := by ext z; simp [alp]

/-- The removal of the cut-off in a pairing. -/
theorem pass (hδ : 0 < δ) (hΨ : Tst c Ψ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hN : ∫⁻ v in Ioo (-c) c, Nm g v < ⊤) {m : ℕ → ℝ × ℝ → ℂ} {ρ : ℕ → ℝ → ℝ}
    (h : ∀ n : ℕ, Cutoff c δ ((n : ℝ) + 1) (m n) (ρ n)) (hi : ∀ n, Integrable (fun p => (g p : ℂ) * W (cs (m n) (ρ n) 0 Ψ) p) (volume.restrict (band c))) :
    Integrable (fun p => (g p : ℂ) * Mi c δ Ψ p) (volume.restrict (band c)) ∧
      Tendsto (fun n => pr c g (W (cs (m n) (ρ n) 0 Ψ))) atTop (𝓝 (pr c g (Mi c δ Ψ))) := by
  obtain ⟨B, hB, hE⟩ := Ed_lim hδ hΨ
  have np : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n => by positivity
  set X : ℕ → ℝ × ℝ → ℂ := fun n => W (cs (m n) (ρ n) 0 Ψ) with hX
  have cX : ∀ n, Continuous (X n) := fun n => continuous_W ((h n).cs_sm hΨ 0)
  have eX : ∀ n, ∀ v ∈ Ioo (-c) c, ∀ U, X n (U, v) = mult (c ^ 2 - v ^ 2) (muc δ ((n : ℝ) + 1)) (sl Ψ v) U := by
    intro n v hv U
    rw [hX]; simp only; rw [(h n).W_cs (np n) 0 Ψ ⟨hv.1.le, hv.2.le⟩, alp_zero_eq]
  have mM : AEStronglyMeasurable (Mi c δ Ψ) (volume.restrict (band c)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (cX n).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_band c)] with p hp
    have hv : p.2 ∈ Ioo (-c) c := hp.2
    refine ((hE p.2 hv).2.2 p.1).congr fun n => (eX n p.2 hv p.1).symm
  have eE : ∀ n, ∀ v ∈ Ioo (-c) c, Ed c δ Ψ n v = ∫⁻ U, ENNReal.ofReal (bra U) * ‖X n (U, v) - Mi c δ Ψ (U, v)‖ₑ ^ 2 := by
    intro n v hv; rw [Ed]; congr 1; ext U; rw [eX n v hv]; rfl
  have hb := continuous_bra.measurable
  have mM' : AEStronglyMeasurable (Mi c δ Ψ) ((volume : Measure ℝ).prod (volume.restrict (Ioo (-c) c))) := by rw [← band_measure]; exact mM
  have mD : ∀ n, AEStronglyMeasurable (fun p => X n p - Mi c δ Ψ p) ((volume : Measure ℝ).prod (volume.restrict (Ioo (-c) c))) := fun n =>
    (cX n).aestronglyMeasurable.sub mM'
  have mEd : ∀ n, AEMeasurable (fun v => ∫⁻ U, ENNReal.ofReal (bra U) * ‖X n (U, v) - Mi c δ Ψ (U, v)‖ₑ ^ 2) (volume.restrict (Ioo (-c) c)) := by
    intro n
    have h1 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (bra p.1) * ‖X n p - Mi c δ Ψ p‖ₑ ^ 2) ((volume : Measure ℝ).prod (volume.restrict (Ioo (-c) c))) := by
      have := (mD n).enorm; fun_prop
    exact h1.prod_swap.lintegral_prod_right'
  have mN := measurable_Nm hg
  have bd : ∀ n, ∫⁻ p in band c, ‖(g p : ℂ) * (X n p - Mi c δ Ψ p)‖ₑ ≤ ∫⁻ v in Ioo (-c) c, Nm g v * (Ed c δ Ψ n v) ^ (1 / 2 : ℝ) := by
    intro n
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => (g p : ℂ) * (X n p - Mi c δ Ψ p)) ((volume : Measure ℝ).prod (volume.restrict (Ioo (-c) c))) :=
      (Complex.measurable_ofReal.comp hg).aestronglyMeasurable.mul (mD n)
    rw [band_measure, lintegral_prod_symm _ h1.enorm]
    have hs := (mD n).prod_swap.prodMk_left
    refine lintegral_mono_ae ?_
    filter_upwards [hs, ae_restrict_mem measurableSet_Ioo] with v h2 hv
    rw [eE n v hv]
    exact cs_bra' (hg.comp (by fun_prop)) h2
  have lim : Tendsto (fun n => ∫⁻ v in Ioo (-c) c, Nm g v * (Ed c δ Ψ n v) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have fin : ∫⁻ v in Ioo (-c) c, Nm g v * B ^ (1 / 2 : ℝ) ≠ ⊤ := by
      rw [lintegral_mul_const _ mN]; exact ENNReal.mul_ne_top hN.ne (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB)
    have := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict (Ioo (-c) c)) (F := fun n v => Nm g v * (Ed c δ Ψ n v) ^ (1 / 2 : ℝ)) (f := fun _ => 0)
      (fun v => Nm g v * B ^ (1 / 2 : ℝ)) (fun n => ?_) (fun n => ?_) fin ?_
    · simpa using this
    · refine mN.aemeasurable.mul (AEMeasurable.pow_const ?_ _)
      exact (mEd n).congr (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv using (eE n v hv).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact mul_le_mul_right (half_mono ((hE v hv).1 n)) _
    · have hae : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), Nm g v < ⊤ := ae_lt_top mN hN.ne
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with v hv hv2
      have t1 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _ |>.comp (hE v hv).2.1
      have t2 := ENNReal.Tendsto.const_mul (a := Nm g v) t1 (Or.inr hv2.ne)
      simpa [Function.comp_def] using t2
  have hD : ∀ n, ∫⁻ v in Ioo (-c) c, Nm g v * (Ed c δ Ψ n v) ^ (1 / 2 : ℝ) < ⊤ → Integrable (fun p => (g p : ℂ) * (X n p - Mi c δ Ψ p)) (volume.restrict (band c)) := by
    intro n hn
    exact ⟨(Complex.measurable_ofReal.comp hg).aestronglyMeasurable.mul ((cX n).aestronglyMeasurable.sub mM), (bd n).trans_lt hn⟩
  obtain ⟨n₀, hn₀⟩ := (lim.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).exists
  have iM : Integrable (fun p => (g p : ℂ) * Mi c δ Ψ p) (volume.restrict (band c)) := by
    refine ((hi n₀).sub (hD n₀ hn₀)).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.sub_apply, hX]; ring
  refine ⟨iM, ?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun n => zero_le) fun n => ?_
  refine le_trans ?_ (bd n)
  rw [edist_eq_enorm_sub, pr, pr, ← integral_sub (hi n) iM]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  congr 1; ext p; congr 1; simp only [hX]; ring

/-- The pairings of a tail with the outer multiplier. -/
theorem outer_pairing (hc : 0 < c) (hU : 1 ≤ U₀) (hδ : 0 < δ) (ht : IsTail c lam U₀ f k) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ Ψ, Tst c Ψ →
    Integrable (fun p => (f p : ℂ) * Mi c δ Ψ p) (volume.restrict (band c)) ∧ Integrable (fun p => (k p : ℂ) * Mi c δ Ψ p) (volume.restrict (band c)) ∧
    ‖pr c f (Mi c δ Ψ)‖ₑ ≤ C * ∫⁻ v in Ioo (-c) c, T0 Ψ v ∧ ‖pr c f (Mi c δ (dV Ψ))‖ₑ ≤ C * ∫⁻ v in Ioo (-c) c, (1 + Nk k v) * T1 Ψ v ∧
    pr c f (Mi c δ (ZT lam Ψ)) = pr c k (Mi c δ Ψ) ∧ ‖pr c k (Mi c δ Ψ)‖ₑ ≤ C * ∫⁻ v in Ioo (-c) c, Nk k v * T0 Ψ v := by
  obtain ⟨C, hC, hu⟩ := uni_bound hc hU hδ ht
  obtain ⟨A, hA, hb⟩ := muc_bound c hδ
  set K : ℝ≥0∞ := ENNReal.ofReal ((4 * Real.pi) ^ 2 * A ^ 2) ^ (1 / 2 : ℝ) with hKd
  have hK : K ≠ ⊤ := by simp [hKd]
  have np : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n => by positivity
  choose m ρ h using fun n : ℕ => exists_cutoff c hδ (np n)
  have iN : ∫⁻ v in Ioo (-c) c, Nm k v < ⊤ := (lintegral_mono fun v => Nm_le_Nk k v).trans_lt (Nk_int hc ht)
  have pf := fun Θ (hΘ : Tst c Θ) => pass hδ hΘ ht.meas (Nm_f_int hc ht) h fun n => int_f_W hc hU ht ((h n).cs_sm hΘ 0)
  have pk := fun Θ (hΘ : Tst c Θ) => pass hδ hΘ ht.meas' iN h fun n => int_k_W hc ht ((h n).cs_sm hΘ 0)
  refine ⟨C + K, by simp [hC, hK], fun Ψ hΨ => ⟨(pf Ψ hΨ).1, (pk Ψ hΨ).1, ?_, ?_, ?_, ?_⟩⟩
  · refine (le_of_tendsto (pf Ψ hΨ).2.enorm (Eventually.of_forall fun n => (hu _ (np n) _ _ (h n) Ψ hΨ).1)).trans ?_
    exact mul_le_mul_left le_self_add _
  · refine (le_of_tendsto (pf _ hΨ.dV).2.enorm (Eventually.of_forall fun n => (hu _ (np n) _ _ (h n) Ψ hΨ).2)).trans ?_
    exact mul_le_mul_left le_self_add _
  · refine tendsto_nhds_unique (pf _ hΨ.ZT).2 ((pk Ψ hΨ).2.congr fun n => ((h n).commute hc hU ht hΨ).symm)
  · refine (le_of_tendsto (pk Ψ hΨ).2.enorm (Eventually.of_forall fun n => ?_)).trans (mul_le_mul_left (le_add_self : K ≤ C + K) _)
    have mT := hΨ.meas_T0
    have mN := measurable_Nk ht.meas'
    have S := (h n).cs_sm hΨ 0
    refine (pr_le (int_k_W hc ht S)).trans ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
    have hm : AEStronglyMeasurable fun U => W (cs (m n) (ρ n) 0 Ψ) (U, v) := ((continuous_W S).comp (by fun_prop)).aestronglyMeasurable
    refine (enorm_integral_le_lintegral_enorm _).trans ((cs_bra (ht.meas'.comp (by fun_prop)) hm).trans ?_)
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl ((Ti_le_T0 _).trans ?_)
    simp only [(h n).W_cs (np n) 0 Ψ (show v ∈ Icc (-c) c from ⟨hv.1.le, hv.2.le⟩), alp_zero_eq]
    refine le_trans (half_mono (mult_sq (contDiff_muc hδ (np n)).continuous (muc_zero (np n)) (fun z hz => (hb _ (np n) z hz).1) (hΨ.bdd v))) ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; exact le_rfl

end HalfStrip.FreeTail.Outer
