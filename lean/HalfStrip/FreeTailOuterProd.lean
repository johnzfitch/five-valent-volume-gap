/-
The outer part of a tail, 26: test functions that are products, and the passage from the band to almost every line `v = const`.
-/
import HalfStrip.FreeTailOuterLine

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ} {f k : ℝ × ℝ → ℝ}

/-- The product of a function of `U` and a function of `v`. -/
def prd (ψ θ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ψ p.1 * θ p.2

theorem prd_tst {ψ θ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ ψ) (h2 : HasCompactSupport ψ) (h3 : ContDiff ℝ ∞ θ) (h4 : ∃ ε, 0 < ε ∧ ∀ v, c - ε < v → θ v = 0) : Tst c (prd ψ θ) := by
  obtain ⟨R, hR⟩ := (fourier_test h1 h2).1.supp
  obtain ⟨ε, h0, hε⟩ := h4
  refine ⟨(h1.comp contDiff_fst).mul (h3.comp contDiff_snd), ⟨R, fun U v hU => ?_⟩, ε, h0, fun U v hv => ?_⟩
  · have := hR U hU
    simp only [prd]; rw [Complex.ofReal_eq_zero.mp this, zero_mul]
  · simp only [prd]; rw [hε v hv, mul_zero]

theorem van_deriv {θ θ' : ℝ → ℝ} (hd : ∀ v, HasDerivAt θ (θ' v) v) (h4 : ∃ ε, 0 < ε ∧ ∀ v, c - ε < v → θ v = 0) : ∃ ε, 0 < ε ∧ ∀ v, c - ε < v → θ' v = 0 := by
  obtain ⟨ε, h0, hε⟩ := h4
  refine ⟨ε, h0, fun v hv => (hd v).unique ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq ?_)⟩
  filter_upwards [Ioi_mem_nhds hv] with y hy using hε y hy

theorem dV_prd {ψ θ θ' : ℝ → ℝ} (h : Tst c (prd ψ θ)) (hd : ∀ v, HasDerivAt θ (θ' v) v) : dV (prd ψ θ) = prd ψ θ' := by
  ext ⟨U, v⟩
  exact (h.hasDerivAt_V U v).unique ((hd v).const_mul (ψ U))

theorem dU_prd {ψ ψ' θ : ℝ → ℝ} (h : Tst c (prd ψ θ)) (hd : ∀ v, HasDerivAt ψ (ψ' v) v) : dU (prd ψ θ) = prd ψ' θ := by
  ext ⟨U, v⟩
  exact (h.hasDerivAt_U U v).unique ((hd U).mul_const (θ v))

theorem van_of_supp {θ : ℝ → ℝ} (h : HasCompactSupport θ) (h2 : tsupport θ ⊆ Ioo (-c) c) : ∃ ε, 0 < ε ∧ ∀ v, c - ε < v → θ v = 0 := by
  have hf : Tendsto id (𝓝[<] c) (𝓝 c) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rcases (tsupport θ).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun v _ => image_eq_zero_of_notMem_tsupport (by simp [he])⟩
  · have hs := h.isCompact.sSup_mem hne
    refine ⟨c - sSup (tsupport θ), by linarith [(h2 hs).2], fun v hv => image_eq_zero_of_notMem_tsupport fun hh => ?_⟩
    have := le_csSup h.isCompact.bddAbove hh
    linarith

/-- Integrability of products against functions in the weighted space. -/
theorem int_band (hc : 0 < c) {u : ℝ × ℝ → ℝ} (hu : Measurable u) (hf : ∫⁻ p in band c, ENNReal.ofReal (u p ^ 2 * wall c p.2 / bra p.1) < ⊤) {φ θ : ℝ → ℝ} (hφ : Measurable φ)
    (hi : Integrable fun U => φ U ^ 2 * bra U) (hθ : Measurable θ) {B : ℝ} (hB : ∀ v ∈ Ioo (-c) c, |θ v| ≤ B) : Integrable (fun p => u p * prd φ θ p) (volume.restrict (band c)) := by
  have hw := measurable_wall c
  have hb := continuous_bra.measurable
  have hm : Measurable (prd φ θ) := by unfold prd; fun_prop
  have ae0 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict (band c), 0 < wall c p.2 / bra p.1 := by
    filter_upwards [ae_band_wall c] with p hp using div_pos hp (bra_pos _)
  refine integrable_cs (om := fun p => wall c p.2 / bra p.1) hu.aemeasurable hm.aemeasurable (by fun_prop) ae0 (by simpa only [mul_div_assoc] using hf) ?_
  have I : Integrable (fun p : ℝ × ℝ => (φ p.1 ^ 2 * bra p.1) * (B ^ 2 * (wall c p.2)⁻¹)) (volume.restrict (band c)) := by
    rw [band_measure]; exact hi.mul_prod ((integrable_inv_wall hc).const_mul (B ^ 2))
  refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_band c) fun p hp => ENNReal.ofReal_le_ofReal ?_) I.lintegral_lt_top
  have h1 := wall_pos hp.2
  have h2 := bra_pos p.1
  have h3 : θ p.2 ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _ hp.2) 2
  calc prd φ θ p ^ 2 / (wall c p.2 / bra p.1) = φ p.1 ^ 2 * bra p.1 * (θ p.2 ^ 2 * (wall c p.2)⁻¹) := by rw [prd]; field_simp
    _ ≤ _ := by gcongr

/-- From the band to almost every line. -/
theorem slice_eq {F G : ℝ × ℝ → ℝ} (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo (-c) c →
    Integrable (fun p => F p * θ p.2) (volume.restrict (band c)) ∧ Integrable (fun p => G p * θ p.2) (volume.restrict (band c)) ∧
      ∫ p in band c, F p * θ p.2 = ∫ p in band c, G p * θ p.2) :
    ∀ᵐ v ∂volume.restrict (Ioo (-c) c), Integrable (fun U => F (U, v)) ∧ Integrable (fun U => G (U, v)) ∧ ∫ U, F (U, v) = ∫ U, G (U, v) := by
  have key : ∀ q : ℚ × ℚ × ℕ, ∀ᵐ v ∂volume.restrict (Ioo (-c) c), -c < q.1 → (q.2.1 : ℝ) < c → fam q v ≠ 0 →
      Integrable (fun U => F (U, v)) ∧ Integrable (fun U => G (U, v)) ∧ ∫ U, F (U, v) = ∫ U, G (U, v) := by
    intro q
    by_cases h1 : -c < q.1
    swap; · exact ae_of_all _ fun v hh => absurd hh h1
    by_cases h2 : (q.2.1 : ℝ) < c
    swap; · exact ae_of_all _ fun v _ hh => absurd hh h2
    have ts : tsupport (fam q) ⊆ Ioo (-c) c := by
      refine (closure_minimal (fun U hU => ?_) isClosed_Icc : tsupport (fam q) ⊆ Icc (q.1 : ℝ) q.2.1).trans fun x hx => ⟨h1.trans_le hx.1, hx.2.trans_lt h2⟩
      exact Ioo_subset_Icc_self (by_contra fun hh => hU (fam_out q hh))
    obtain ⟨iF, iG, -⟩ := h _ (fam_smooth q) (fam_supp q) ts
    rw [band_measure] at iF iG
    have D : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), (∫ U, F (U, v) * fam q v) - ∫ U, G (U, v) * fam q v = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (iF.integral_prod_right.sub iG.integral_prod_right).locallyIntegrable fun g hg hgs => ?_
      have ts2 : tsupport (fun v => g v * fam q v) ⊆ Ioo (-c) c := (tsupport_mul_subset_right).trans ts
      obtain ⟨i1, i2, e⟩ := h (fun v => g v * fam q v) (hg.mul (fam_smooth q)) hgs.mul_right ts2
      rw [band_measure] at i1 i2 e
      rw [integral_prod_symm _ i1, integral_prod_symm _ i2] at e
      have a1 := i1.integral_prod_right
      have a2 := i2.integral_prod_right
      rw [← sub_eq_zero, ← integral_sub a1 a2] at e
      rw [← e]; congr 1; ext v
      simp only [smul_eq_mul]
      rw [mul_sub, ← integral_const_mul, ← integral_const_mul]
      congr 1 <;> (congr 1; ext U; ring)
    filter_upwards [D, iF.prod_left_ae, iG.prod_left_ae] with v h3 h4 h5 _ _ h6
    have j1 : Integrable fun U => F (U, v) := by simpa [mul_assoc, mul_inv_cancel₀ h6] using h4.mul_const (fam q v)⁻¹
    have j2 : Integrable fun U => G (U, v) := by simpa [mul_assoc, mul_inv_cancel₀ h6] using h5.mul_const (fam q v)⁻¹
    refine ⟨j1, j2, ?_⟩
    rw [integral_mul_const, integral_mul_const, ← sub_mul] at h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right h6)
  filter_upwards [ae_all_iff.mpr key, ae_restrict_mem measurableSet_Ioo] with v hv hm
  obtain ⟨a, a1, a2⟩ := exists_rat_btwn hm.1
  obtain ⟨b, b1, b2⟩ := exists_rat_btwn hm.2
  refine hv (a, b, 1) a1 b2 (mul_pos (Real.smoothTransition.pos_of_pos ?_) (Real.smoothTransition.pos_of_pos ?_)).ne'
  · simpa using a2
  · simpa using b1

theorem Mi_prd (ψ θ : ℝ → ℝ) (p : ℝ × ℝ) : Mi c δ (prd ψ θ) p = θ p.2 * mult (c ^ 2 - p.2 ^ 2) (mu δ) (fun U => (ψ U : ℂ)) p.1 := by
  rw [Mi, mult, mult, ← wv_const_mul]
  congr 1; ext x
  have e : wv (sl (prd ψ θ) p.2) (-x) = θ p.2 * wv (fun U => (ψ U : ℂ)) (-x) := by
    rw [← wv_const_mul]; congr 1; ext U; simp only [sl, prd]; push_cast; ring
  simp only [multSym]; split_ifs
  · rw [e]; ring
  · simp

/-- The pairings on almost every line. -/
theorem slice_pair {g l : ℝ × ℝ → ℝ} (h : ∀ Ψ, Tst c Ψ → Integrable (fun p => (g p : ℂ) * Mi c δ Ψ p) (volume.restrict (band c)) ∧
    Integrable (fun p => l p * Ψ p) (volume.restrict (band c)) ∧ Pr c δ g Ψ = ∫ p in band c, l p * Ψ p) {ψ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ ψ) (h2 : HasCompactSupport ψ) :
    ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∫ U, l (U, v) * ψ U = ∫ U, g (U, v) * ((2 * Real.pi)⁻¹ * (mult (c ^ 2 - v ^ 2) (mu δ) (fun U => (ψ U : ℂ)) U).re) := by
  refine (slice_eq (F := fun p => l p * ψ p.1) (G := fun p => g p * ((2 * Real.pi)⁻¹ * (mult (c ^ 2 - p.2 ^ 2) (mu δ) (fun U => (ψ U : ℂ)) p.1).re)) fun θ c1 c2 c3 => ?_).mono
    fun v hv => hv.2.2
  obtain ⟨i1, i2, e⟩ := h _ (prd_tst h1 h2 c1 (van_of_supp c2 c3))
  have r : ∀ p, g p * ((2 * Real.pi)⁻¹ * (mult (c ^ 2 - p.2 ^ 2) (mu δ) (fun U => (ψ U : ℂ)) p.1).re) * θ p.2 = (2 * Real.pi)⁻¹ * ((g p : ℂ) * Mi c δ (prd ψ θ) p).re := by
    intro p; rw [Mi_prd, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring
  have s : ∀ p, l p * ψ p.1 * θ p.2 = l p * prd ψ θ p := fun p => by rw [prd]; ring
  simp only [r, s]
  refine ⟨i2, i1.re.const_mul _, ?_⟩
  rw [← e, Pr, pr, integral_const_mul]; congr 1
  exact (integral_re i1).symm

end HalfStrip.FreeTail.Outer
