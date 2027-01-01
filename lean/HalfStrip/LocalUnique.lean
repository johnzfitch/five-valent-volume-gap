/-
Uniqueness at the corner: a bounded solution of `D = - I(W₀ D)` on a box with `W₀ D` integrable is zero. No decay of `D` at the corner is
needed. The proof uses the sign of `W₀`. With `v = W₀ D` the integral of `W₀ D²` is `- ∫ v I v`. By symmetry `2 ∫ v I v` is `(∫ v)²` minus
the integral of `v(p) v(q)` over the pairs with one coordinate larger and the other smaller, and Schur's test with the weight `s/t + t/s`
bounds this last integral by `∫ W₀ D²`.
-/
import HalfStrip.LocalHardy

namespace HalfStrip.Corner

open MeasureTheory Set
open scoped ENNReal

/-- The pairs of points of which none is in the past of the other. -/
def opp : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | (x.1.1 < x.2.1 ∧ x.2.2 < x.1.2) ∨ (x.2.1 < x.1.1 ∧ x.1.2 < x.2.2)}

theorem measurableSet_opp : MeasurableSet opp := by
  have m : ∀ f g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Measurable f → Measurable g → MeasurableSet {x | f x < g x} :=
    fun f g hf hg => measurableSet_lt hf hg
  exact ((m (fun x => x.1.1) (fun x => x.2.1) (by fun_prop) (by fun_prop)).inter
    (m (fun x => x.2.2) (fun x => x.1.2) (by fun_prop) (by fun_prop))).union
    ((m (fun x => x.2.1) (fun x => x.1.1) (by fun_prop) (by fun_prop)).inter
    (m (fun x => x.1.2) (fun x => x.2.2) (by fun_prop) (by fun_prop)))

theorem lintegral_Ioi_inv_sq {a : ℝ} (ha : 0 < a) : ∫⁻ x in Ioi a, ENNReal.ofReal (x ^ (-2 : ℝ)) = ENNReal.ofReal (1 / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) ha)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => Real.rpow_nonneg (ha.trans hx).le _), integral_Ioi_rpow_of_lt (by norm_num) ha]
  congr 1
  norm_num
  rw [Real.rpow_neg_one]

theorem lintegral_opp_le {S T : ℝ} {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2) :
    ∫⁻ q in box S T, {q | (p, q) ∈ opp}.indicator (fun q : ℝ × ℝ => ENNReal.ofReal (1 / (q.1 ^ 2 + q.2 ^ 2))) q ≤
      ENNReal.ofReal (p.1 / p.2 + p.2 / p.1) := by
  have hp : ∀ x : ℝ, 0 < x → x ^ (-2 : ℝ) = 1 / x ^ 2 := fun x hx => by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast, one_div]
  have a1 : ∫⁻ q in Ioi p.1 ×ˢ Ioc 0 p.2, ENNReal.ofReal (q.1 ^ (-2 : ℝ)) * 1 = ENNReal.ofReal (p.2 / p.1) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul (f := fun x => ENNReal.ofReal (x ^ (-2 : ℝ))) (g := fun _ => 1) (by fun_prop) (by fun_prop), lintegral_Ioi_inv_sq h1]
    rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have a2 : ∫⁻ q in Ioc 0 p.1 ×ˢ Ioi p.2, 1 * ENNReal.ofReal (q.2 ^ (-2 : ℝ)) = ENNReal.ofReal (p.1 / p.2) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul (g := fun x => ENNReal.ofReal (x ^ (-2 : ℝ))) (f := fun _ => 1) (by fun_prop) (by fun_prop), lintegral_Ioi_inv_sq h2]
    rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ← a1, ← a2, ← lintegral_indicator (measurableSet_box _ _),
    ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioc), ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi),
    ← lintegral_add_left (Measurable.indicator (by fun_prop) (measurableSet_Ioc.prod measurableSet_Ioi))]
  refine lintegral_mono fun q => ?_
  by_cases hq : q ∈ box S T
  swap
  · rw [indicator_of_notMem hq]; exact zero_le
  by_cases ho : (p, q) ∈ opp
  swap
  · rw [indicator_of_mem hq, indicator_of_notMem (show q ∉ {q | (p, q) ∈ opp} from ho)]; exact zero_le
  have hx : 0 < q.1 := hq.1.1
  have hy : 0 < q.2 := hq.2.1
  rw [indicator_of_mem hq, indicator_of_mem (show q ∈ {q | (p, q) ∈ opp} from ho)]
  rcases ho with ho | ho
  · refine le_trans ?_ (self_le_add_left _ _)
    rw [indicator_of_mem (show q ∈ Ioi p.1 ×ˢ Ioc 0 p.2 from ⟨ho.1, hy, ho.2.le⟩), mul_one, hp _ hx]
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  · refine le_trans ?_ (self_le_add_right _ _)
    rw [indicator_of_mem (show q ∈ Ioc 0 p.1 ×ˢ Ioi p.2 from ⟨⟨hx, ho.1.le⟩, ho.2⟩), one_mul, hp _ hy]
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by nlinarith))

theorem two_mul_abs_le {p q : ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2) (h3 : 0 < q.1) (h4 : 0 < q.2) (a b : ℝ) :
    2 * |cw p * a * (cw q * b)| ≤ cw p * a ^ 2 / (p.1 / p.2 + p.2 / p.1) * (1 / (q.1 ^ 2 + q.2 ^ 2)) +
      cw q * b ^ 2 / (q.1 / q.2 + q.2 / q.1) * (1 / (p.1 ^ 2 + p.2 ^ 2)) := by
  have hw : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → 1 / (p.1 ^ 2 + p.2 ^ 2) = cw p * (p.1 / p.2 + p.2 / p.1) := fun p h1 h2 => by
    unfold cw; field_simp
  have c1 := cw_nonneg h1.le h2.le
  have c2 := cw_nonneg h3.le h4.le
  rw [hw p h1 h2, hw q h3 h4]
  set x := p.1 / p.2 + p.2 / p.1
  set y := q.1 / q.2 + q.2 / q.1
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  rw [show cw p * a * (cw q * b) = cw p * cw q * (a * b) by ring, abs_mul, abs_of_nonneg (mul_nonneg c1 c2), abs_mul]
  have e : cw p * a ^ 2 / x * (cw q * y) + cw q * b ^ 2 / y * (cw p * x) - 2 * (cw p * cw q * (|a| * |b|)) =
      cw p * cw q / (x * y) * (|a| * y - |b| * x) ^ 2 := by
    rw [← sq_abs a, ← sq_abs b]; field_simp; ring
  have : 0 ≤ cw p * cw q / (x * y) * (|a| * y - |b| * x) ^ 2 := by positivity
  linarith

/-- Schur's test for the pairs in `opp`. -/
theorem lintegral_opp_mul_le {S T : ℝ} {D : ℝ × ℝ → ℝ} (hD : AEStronglyMeasurable D (volume.restrict (box S T))) :
    ∫⁻ x, opp.indicator (fun x => ENNReal.ofReal |cw x.1 * D x.1 * (cw x.2 * D x.2)|) x
        ∂(volume.restrict (box S T)).prod (volume.restrict (box S T)) ≤ ∫⁻ p in box S T, ENNReal.ofReal (cw p * D p ^ 2) := by
  set μ := volume.restrict (box S T) with hμ
  set G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := opp.indicator fun x =>
    ENNReal.ofReal (cw x.1 * D x.1 ^ 2 / (x.1.1 / x.1.2 + x.1.2 / x.1.1)) * ENNReal.ofReal (1 / (x.2.1 ^ 2 + x.2.2 ^ 2)) with hG
  have hD' : AEMeasurable D μ := hD.aemeasurable
  have hg : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (cw p * D p ^ 2 / (p.1 / p.2 + p.2 / p.1))) μ := by fun_prop
  have hGm : AEMeasurable G (μ.prod μ) := by
    refine AEMeasurable.indicator ?_ measurableSet_opp
    exact (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul (by fun_prop)
  have hGi : ∫⁻ x, G x ∂μ.prod μ ≤ ∫⁻ p, ENNReal.ofReal (cw p * D p ^ 2) ∂μ := by
    rw [lintegral_prod _ hGm]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_box S T)] with p hp
    have h1 : 0 < p.1 := hp.1.1
    have h2 : 0 < p.2 := hp.2.1
    have e : ∀ q, G (p, q) = ENNReal.ofReal (cw p * D p ^ 2 / (p.1 / p.2 + p.2 / p.1)) *
        {q | (p, q) ∈ opp}.indicator (fun q : ℝ × ℝ => ENNReal.ofReal (1 / (q.1 ^ 2 + q.2 ^ 2))) q := fun q => by
      by_cases h : (p, q) ∈ opp
      · rw [hG, indicator_of_mem h, indicator_of_mem (show q ∈ {q | (p, q) ∈ opp} from h)]
      · rw [hG, indicator_of_notMem h, indicator_of_notMem (show q ∉ {q | (p, q) ∈ opp} from h), mul_zero]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (cw p * D p ^ 2 / (p.1 / p.2 + p.2 / p.1)) * ENNReal.ofReal (p.1 / p.2 + p.2 / p.1) := by
          gcongr; exact lintegral_opp_le h1 h2
      _ = _ := by
          have := cw_nonneg h1.le h2.le
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hGs : ∫⁻ x, G x.swap ∂μ.prod μ = ∫⁻ x, G x ∂μ.prod μ := lintegral_prod_swap G
  have hle : ∀ᵐ x ∂μ.prod μ, 2 * opp.indicator (fun x => ENNReal.ofReal |cw x.1 * D x.1 * (cw x.2 * D x.2)|) x ≤ G x + G x.swap := by
    have hb : ∀ᵐ x ∂μ.prod μ, x ∈ box S T ×ˢ box S T := by
      rw [hμ, Measure.prod_restrict]; exact ae_restrict_mem ((measurableSet_box _ _).prod (measurableSet_box _ _))
    filter_upwards [hb] with x hx
    obtain ⟨⟨⟨h1, -⟩, h2, -⟩, ⟨h3, -⟩, h4, -⟩ := hx
    by_cases h : x ∈ opp
    · have h' : x.swap ∈ opp := h.symm
      have c1 := cw_nonneg h1.le h2.le
      have c2 := cw_nonneg h3.le h4.le
      rw [hG, indicator_of_mem h, indicator_of_mem h, indicator_of_mem h', ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by simp only [Prod.fst_swap]; positivity), ← ENNReal.ofReal_add (by positivity)
        (by simp only [Prod.fst_swap, Prod.snd_swap]; positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (two_mul_abs_le h1 h2 h3 h4 _ _)
    · rw [indicator_of_notMem h, mul_zero]; exact zero_le
  have h2 := lintegral_mono_ae hle
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' hGm, hGs, ← two_mul] at h2
  exact ((ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h2).trans hGi

/-- **Uniqueness at the corner.** -/
theorem eq_zero_of_dprim_model {S T M : ℝ} {D : ℝ × ℝ → ℝ} (hv : IntegrableOn (fun p => cw p * D p) (box S T))
    (hb : ∀ p ∈ box S T, |D p| ≤ M) (hD : ∀ p ∈ box S T, D p = -dprim (fun q => cw q * D q) p) : ∀ p ∈ box S T, D p = 0 := by
  set μ := volume.restrict (box S T) with hμ
  set v : ℝ × ℝ → ℝ := fun p => cw p * D p with hvdef
  have hmem : ∀ᵐ p ∂μ, p ∈ box S T := ae_restrict_mem (measurableSet_box S T)
  have hDm : AEStronglyMeasurable D μ :=
    (aestronglyMeasurable_dprim hv).neg.congr (hmem.mono fun p hp => (hD p hp).symm)
  have hvD : Integrable (fun p => v p * D p) μ := hv.mul_bdd (c := M) hDm (hmem.mono fun p hp => by simpa using hb p hp)
  set P : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | x.2 ∈ box x.1.1 x.1.2} with hP
  set F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x => v x.1 * v x.2 with hF
  have hFi : Integrable F (μ.prod μ) := hv.mul_prod hv
  have hPi : Integrable (P.indicator F) (μ.prod μ) := hFi.indicator measurableSet_past
  have hOi : Integrable (opp.indicator F) (μ.prod μ) := hFi.indicator measurableSet_opp
  have e1 : ∫ x, P.indicator F x ∂μ.prod μ = -∫ p, v p * D p ∂μ := by
    rw [integral_prod _ hPi, ← integral_neg]
    refine integral_congr_ae (hmem.mono fun p hp => ?_)
    have : ∀ q, P.indicator F (p, q) = v p * (box p.1 p.2).indicator v q := fun q => by
      by_cases h : q ∈ box p.1 p.2
      · rw [indicator_of_mem h, indicator_of_mem (show (p, q) ∈ P from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show (p, q) ∉ P from h), mul_zero]
    simp_rw [this]
    rw [integral_const_mul, ← dprim_eq_indicator v hp.1.2 hp.2.2, hD p hp, mul_neg, neg_neg]
  have e2 : ∫ x, P.indicator F x.swap ∂μ.prod μ = ∫ x, P.indicator F x ∂μ.prod μ := integral_prod_swap _
  have e3 : ∫ x, F x ∂μ.prod μ = (∫ p, v p ∂μ) ^ 2 := by rw [hF, integral_prod_mul, sq]
  have hae : ∀ᵐ x ∂μ.prod μ, F x = P.indicator F x + P.indicator F x.swap + opp.indicator F x := by
    have hb : ∀ᵐ x ∂μ.prod μ, x ∈ box S T ×ˢ box S T := by
      rw [hμ, Measure.prod_restrict]; exact ae_restrict_mem ((measurableSet_box _ _).prod (measurableSet_box _ _))
    have hn1 : ∀ᵐ x ∂μ.prod μ, x.1.1 ≠ x.2.1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl).2
        (.of_forall fun p => ae_restrict_of_ae ((ae_fst_ne p.1).mono fun q h => h.symm))
    have hn2 : ∀ᵐ x ∂μ.prod μ, x.1.2 ≠ x.2.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl).2
        (.of_forall fun p => ae_restrict_of_ae ((ae_snd_ne p.2).mono fun q h => h.symm))
    filter_upwards [hb, hn1, hn2] with x hx h1 h2
    obtain ⟨⟨⟨a1, -⟩, a2, -⟩, ⟨a3, -⟩, a4, -⟩ := hx
    have hs : F x.swap = F x := mul_comm _ _
    have m1 : x ∈ P ↔ x.2.1 ≤ x.1.1 ∧ x.2.2 ≤ x.1.2 := ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨a3, h.1⟩, a4, h.2⟩⟩
    have m2 : x.swap ∈ P ↔ x.1.1 ≤ x.2.1 ∧ x.1.2 ≤ x.2.2 := ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨a1, h.1⟩, a2, h.2⟩⟩
    have m3 : x ∈ opp ↔ (x.1.1 < x.2.1 ∧ x.2.2 < x.1.2) ∨ (x.2.1 < x.1.1 ∧ x.1.2 < x.2.2) := Iff.rfl
    classical
    simp only [indicator_apply, m1, m2, m3, hs]
    rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;> simp [h1, h2, h1.le, h2.le, h1.not_ge, h2.not_ge, h1.not_gt, h2.not_gt]
  have hPs : Integrable (fun x => P.indicator F x.swap) (μ.prod μ) := hPi.swap
  have : ∫ x, (P.indicator F x + P.indicator F x.swap + opp.indicator F x) ∂μ.prod μ =
      ∫ x, (P.indicator F x + P.indicator F x.swap) ∂μ.prod μ + ∫ x, opp.indicator F x ∂μ.prod μ := integral_add (hPi.add hPs) hOi
  have e4 : (∫ p, v p ∂μ) ^ 2 = -2 * ∫ p, v p * D p ∂μ + ∫ x, opp.indicator F x ∂μ.prod μ := by
    rw [← e3, integral_congr_ae hae, this, integral_add hPi hPs, e2, e1]; ring
  have hJ0 : ∀ᵐ p ∂μ, 0 ≤ v p * D p := hmem.mono fun p hp => by
    have := cw_nonneg hp.1.1.le hp.2.1.le
    simp only [hvdef, mul_assoc]; exact mul_nonneg this (mul_self_nonneg _)
  have hO : ∫ x, opp.indicator F x ∂μ.prod μ ≤ ∫ p, v p * D p ∂μ := by
    refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
    refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hJ0)).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal hOi.abs (.of_forall fun _ => abs_nonneg _), ofReal_integral_eq_lintegral_ofReal hvD hJ0]
    refine (le_of_eq ?_).trans ((lintegral_opp_mul_le hDm).trans_eq ?_)
    · refine lintegral_congr fun x => ?_
      by_cases h : x ∈ opp
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
    · refine lintegral_congr fun p => ?_
      simp only [hvdef]; ring_nf
  have hJ : ∫ p, v p * D p ∂μ = 0 := le_antisymm (by nlinarith [sq_nonneg (∫ p, v p ∂μ)]) (integral_nonneg_of_ae hJ0)
  have hz : v =ᵐ[μ] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hJ0 hvD).1 hJ] with p hp
    rcases mul_eq_zero.1 (show v p * D p = 0 from hp) with h | h
    · exact h
    · simp [hvdef, h]
  intro p hp
  rw [hD p hp, dprim_congr hz hp.1.2 hp.2.2]
  simp [dprim]

end HalfStrip.Corner
