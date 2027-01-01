/-
The outer part of a tail, 20: the functions `g`, `e`, `l` from the bounds of the pairings, by the theorem of Riesz.
-/
import HalfStrip.FreeTailOuterPass

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ} {f k : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ}

/-- The space of the test functions. -/
def TT (c : ℝ) : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {Ψ | Tst c Ψ}
  add_mem' h g := h.add g
  zero_mem' := tst_zero c
  smul_mem' a _ h := h.smul a

/-- Test functions are square integrable with the weight `⟨U⟩/w`. -/
theorem Tst.int_sq (hc : 0 < c) (h : Tst c Ψ) : ∫⁻ p in band c, ENNReal.ofReal (Ψ p ^ 2 * (bra p.1 * (wall c p.2)⁻¹)) < ⊤ := by
  obtain ⟨R, hR⟩ := h.supp
  obtain ⟨C, hC, hb⟩ := h.bound (-c) c
  have hbd : ∀ U, |U| ≤ R → bra U ≤ 1 + R ^ 2 := by
    intro U hU
    have := bra_sq U; have := one_le_bra U
    have : U ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hU 2
    nlinarith
  have I : Integrable (fun p : ℝ × ℝ => (Icc (-R) R).indicator (fun _ => C ^ 2 * (1 + R ^ 2)) p.1 * (wall c p.2)⁻¹) (volume.restrict (band c)) := by
    rw [band_measure]
    exact Integrable.mul_prod ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp) enorm_ne_top)) (integrable_inv_wall hc)
  refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_band c) fun p hp => ENNReal.ofReal_le_ofReal ?_) I.lintegral_lt_top
  have hw := (inv_pos.mpr (wall_pos hp.2)).le
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hw
  by_cases hU : p.1 ∈ Icc (-R) R
  · rw [indicator_of_mem hU]
    have h1 : Ψ p ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb p.1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩) 2
    exact mul_le_mul h1 (hbd _ (abs_le.mpr hU)) (bra_pos _).le (sq_nonneg _)
  · rw [indicator_of_notMem hU, hR p.1 p.2 (not_le.mp fun hh => hU (abs_le.mp hh))]; simp

theorem toLp_norm {μ : Measure (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} (hu : MemLp u 2 μ) : ‖hu.toLp u‖ = ((∫⁻ p, ENNReal.ofReal (u p ^ 2) ∂μ) ^ (1 / 2 : ℝ)).toReal := by
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hu.aestronglyMeasurable]
  congr 2
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  refine lintegral_congr fun p => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- The representation of a bounded linear functional on the test functions. -/
theorem riesz {om : ℝ × ℝ → ℝ} (hm : Measurable om) (pos : ∀ p ∈ band c, 0 < om p) (fin : ∀ Ψ, Tst c Ψ → ∫⁻ p in band c, ENNReal.ofReal (Ψ p ^ 2 * om p) < ⊤)
    (N : TT c →ₗ[ℝ] ℝ) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hN : ∀ Ψ : TT c, ‖N Ψ‖ₑ ≤ C * (∫⁻ p in band c, ENNReal.ofReal ((Ψ : ℝ × ℝ → ℝ) p ^ 2 * om p)) ^ (1 / 2 : ℝ)) :
    ∃ u : ℝ × ℝ → ℝ, Measurable u ∧ ∫⁻ p in band c, ENNReal.ofReal (u p ^ 2 / om p) < ⊤ ∧
      ∀ Ψ : TT c, Integrable (fun p => u p * (Ψ : ℝ × ℝ → ℝ) p) (volume.restrict (band c)) ∧ N Ψ = ∫ p in band c, u p * (Ψ : ℝ × ℝ → ℝ) p := by
  set μ := (volume : Measure (ℝ × ℝ)).restrict (band c) with hμ
  have ae0 : ∀ᵐ p ∂μ, 0 < om p := by filter_upwards [ae_restrict_mem (measurableSet_band c)] with p hp using pos p hp
  have sqe : ∀ Ψ : ℝ × ℝ → ℝ, ∫⁻ p, ENNReal.ofReal ((√(om p) * Ψ p) ^ 2) ∂μ = ∫⁻ p, ENNReal.ofReal (Ψ p ^ 2 * om p) ∂μ := by
    intro Ψ; refine lintegral_congr_ae ?_
    filter_upwards [ae0] with p hp
    rw [mul_pow, Real.sq_sqrt hp.le, mul_comm]
  have hL : ∀ Ψ : TT c, MemLp (fun p => √(om p) * (Ψ : ℝ × ℝ → ℝ) p) 2 μ := by
    intro Ψ
    have hΨ : Tst c (Ψ : ℝ × ℝ → ℝ) := Ψ.2
    have := hΨ.cd.continuous.measurable
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _), sqe]
    exact fin _ hΨ
  let J : TT c →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun Ψ => (hL Ψ).toLp _
      map_add' := fun Ψ Θ => by
        rw [← MemLp.toLp_add]; congr 1; ext p; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun a Ψ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; congr 1; ext p; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
  have hJ : ∀ Ψ : TT c, ‖N Ψ‖ ≤ C.toReal * ‖J Ψ‖ := by
    intro Ψ
    have e : ‖J Ψ‖ = ((∫⁻ p, ENNReal.ofReal ((Ψ : ℝ × ℝ → ℝ) p ^ 2 * om p) ∂μ) ^ (1 / 2 : ℝ)).toReal := by
      change ‖(hL Ψ).toLp _‖ = _; rw [toLp_norm, sqe]
    have h1 := hN Ψ
    have ft : (∫⁻ p, ENNReal.ofReal ((Ψ : ℝ × ℝ → ℝ) p ^ 2 * om p) ∂μ) ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (fin _ Ψ.2).ne
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hC ft) h1
    rw [toReal_enorm, ENNReal.toReal_mul] at this
    rw [e]; exact this
  have hker : LinearMap.ker J ≤ LinearMap.ker N := by
    intro Ψ hΨ
    rw [LinearMap.mem_ker] at hΨ ⊢
    have := hJ Ψ
    rw [hΨ, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  let G : LinearMap.range J →ₗ[ℝ] ℝ := ((LinearMap.ker J).liftQ N hker).comp (J.quotKerEquivRange.symm : LinearMap.range J →ₗ[ℝ] _)
  have hG : ∀ Ψ : TT c, G ⟨J Ψ, LinearMap.mem_range_self J Ψ⟩ = N Ψ := by
    intro Ψ
    have : J.quotKerEquivRange.symm ⟨J Ψ, LinearMap.mem_range_self J Ψ⟩ = (LinearMap.ker J).mkQ Ψ := by
      rw [LinearEquiv.symm_apply_eq]; ext1; simp
    simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    simp
  have hG2 : ∀ y : LinearMap.range J, ‖G y‖ ≤ C.toReal * ‖y‖ := by
    rintro ⟨y, Ψ, rfl⟩; rw [hG]; exact hJ Ψ
  obtain ⟨E, hE, -⟩ := exists_extension_norm_eq (LinearMap.range J) (G.mkContinuous C.toReal hG2)
  set h : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm E with hh
  have hin : ∀ Ψ : TT c, N Ψ = ∫ p, h p * (√(om p) * (Ψ : ℝ × ℝ → ℝ) p) ∂μ := by
    intro Ψ
    have e1 : inner ℝ h (J Ψ) = E (J Ψ) := InnerProductSpace.toDual_symm_apply
    have e2 := hE ⟨J Ψ, LinearMap.mem_range_self J Ψ⟩
    rw [LinearMap.mkContinuous_apply, hG] at e2
    rw [← e2]
    change E (J Ψ) = _
    rw [← e1, L2.inner_def]
    refine integral_congr_ae ?_
    have : (J Ψ : ℝ × ℝ → ℝ) =ᵐ[μ] fun p => √(om p) * (Ψ : ℝ × ℝ → ℝ) p := (hL Ψ).coeFn_toLp
    filter_upwards [this] with p hp
    rw [hp]; simp [mul_comm]
  have hhm : Measurable h := (Lp.stronglyMeasurable h).measurable
  refine ⟨fun p => √(om p) * h p, by fun_prop, ?_, fun Ψ => ⟨?_, ?_⟩⟩
  · have e : ∫⁻ p, ENNReal.ofReal ((√(om p) * h p) ^ 2 / om p) ∂μ = ∫⁻ p, ENNReal.ofReal (h p ^ 2) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae0] with p hp
      rw [mul_pow, Real.sq_sqrt hp.le, mul_div_assoc, mul_div_cancel₀ _ hp.ne']
    rw [e, ← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _)]
    exact ((memLp_two_iff_integrable_sq hhm.aestronglyMeasurable).mp (Lp.memLp h)).2
  · have := (Lp.memLp h).integrable_mul (hL Ψ)
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.mul_apply]; ring
  · rw [hin]; congr 1; ext p; ring

/-- The outer multiplier is linear. -/
theorem Mi_add (hδ : 0 < δ) (h : Tst c Ψ) {Θ : ℝ × ℝ → ℝ} (g : Tst c Θ) {p : ℝ × ℝ} (hp : p ∈ band c) : Mi c δ (Ψ + Θ) p = Mi c δ Ψ p + Mi c δ Θ p := by
  have hv : p.2 ∈ Ioo (-c) c := hp.2
  obtain ⟨_, _, a⟩ := Ed_lim hδ h
  obtain ⟨_, _, b⟩ := Ed_lim hδ g
  obtain ⟨_, _, s⟩ := Ed_lim hδ (h.add g)
  refine tendsto_nhds_unique ((s p.2 hv).2.2 p.1) ((((a p.2 hv).2.2 p.1).add ((b p.2 hv).2.2 p.1)).congr fun n => ?_)
  have np : 0 < (n : ℝ) + 1 := by positivity
  have hc := (contDiff_muc hδ np).continuous
  have i1 := (mult_bdd (b := c ^ 2 - p.2 ^ 2) hc (muc_zero np) (h.bdd p.2)).integrable
  have i2 := (mult_bdd (b := c ^ 2 - p.2 ^ 2) hc (muc_zero np) (g.bdd p.2)).integrable
  rw [mult, mult, mult, ← wv_add i1 i2]
  congr 1; ext x
  have e : wv (sl (Ψ + Θ) p.2) (-x) = wv (sl Ψ p.2) (-x) + wv (sl Θ p.2) (-x) := by
    rw [← wv_add (h.bdd p.2).integrable (g.bdd p.2).integrable]; congr 1; ext U; simp [sl]
  simp only [multSym]; split_ifs
  · rw [e, mul_add]
  · simp

theorem Mi_smul (a : ℝ) (Ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Mi c δ (a • Ψ) p = a * Mi c δ Ψ p := by
  rw [Mi, Mi, mult, mult, ← wv_const_mul]
  congr 1; ext x
  have e : wv (sl (a • Ψ) p.2) (-x) = a * wv (sl Ψ p.2) (-x) := by
    rw [← wv_const_mul]; congr 1; ext U; simp [sl]
  simp only [multSym]; split_ifs
  · rw [e]; ring
  · simp

/-- The real pairing with the full outer multiplier. -/
noncomputable def Pr (c δ : ℝ) (g Ψ : ℝ × ℝ → ℝ) : ℝ := (2 * Real.pi)⁻¹ * (pr c g (Mi c δ Ψ)).re

theorem Pr_enorm (g Ψ : ℝ × ℝ → ℝ) : ‖Pr c δ g Ψ‖ₑ ≤ ‖pr c g (Mi c δ Ψ)‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Pr, norm_mul, Real.norm_eq_abs, abs_of_pos (by have := Real.pi_pos; positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))).trans ?_
  exact Complex.abs_re_le_norm _

theorem Pr_linear (hδ : 0 < δ) {g : ℝ × ℝ → ℝ} (hi : ∀ Ψ, Tst c Ψ → Integrable (fun p => (g p : ℂ) * Mi c δ Ψ p) (volume.restrict (band c))) :
    ∃ N : TT c →ₗ[ℝ] ℝ, ∀ Ψ : TT c, N Ψ = Pr c δ g (Ψ : ℝ × ℝ → ℝ) := by
  refine ⟨{ toFun := fun Ψ => Pr c δ g (Ψ : ℝ × ℝ → ℝ), map_add' := fun Ψ Θ => ?_, map_smul' := fun a Ψ => ?_ }, fun Ψ => rfl⟩
  · have : pr c g (Mi c δ ((Ψ + Θ : TT c) : ℝ × ℝ → ℝ)) = pr c g (Mi c δ (Ψ : ℝ × ℝ → ℝ)) + pr c g (Mi c δ (Θ : ℝ × ℝ → ℝ)) := by
      rw [pr, pr, pr, ← integral_add (hi _ Ψ.2) (hi _ Θ.2)]
      refine setIntegral_congr_fun (measurableSet_band c) fun p hp => ?_
      simp only [Submodule.coe_add]; rw [Mi_add hδ Ψ.2 Θ.2 hp]; ring
    rw [Pr, this, Complex.add_re, Pr, Pr]; ring
  · have : pr c g (Mi c δ ((a • Ψ : TT c) : ℝ × ℝ → ℝ)) = a * pr c g (Mi c δ (Ψ : ℝ × ℝ → ℝ)) := by
      rw [pr, pr, ← integral_const_mul]
      congr 1; ext p
      simp only [Submodule.coe_smul]; rw [Mi_smul]; ring
    rw [Pr, this, Complex.re_ofReal_mul, Pr, RingHom.id_apply, smul_eq_mul]; ring

end HalfStrip.FreeTail.Outer
