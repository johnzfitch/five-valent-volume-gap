/-
The corner with two zero traces, part 12: consequences of the main estimate with `N = 8`: `F = O((s t)^{3/8})`, so `W₀ F` is
`O(s^{-7/8} t^{-3/8})` and `O(s^{-3/8} t^{-7/8})`, and the two first derivatives of `F` are square integrable on the box.
-/
import HalfStrip.CornerStar

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem dprim_bound {ρ K : ℝ} (hK : 0 ≤ K) {h : ℝ × ℝ → ℝ} (hi : IntegrableOn h (box ρ ρ))
    (hh : ∫⁻ p in box ρ ρ, ENNReal.ofReal ((p.1 * p.2) ^ (1 / 4 : ℝ) * h p ^ 2) ≤ ENNReal.ofReal K) {p : ℝ × ℝ} (hp : p ∈ box ρ ρ) :
    |dprim h p| ≤ 4 / 3 * √K * (p.1 * p.2) ^ (3 / 8 : ℝ) := by
  have h1 : 0 < p.1 := hp.1.1
  have h2 : 0 < p.2 := hp.2.1
  have h12 := mul_pos h1 h2
  have hm : AEMeasurable h (volume.restrict (box p.1 p.2)) := (hi.mono_set (box_subset hp)).aestronglyMeasurable.aemeasurable
  have key := sq_lintegral_le (ν := volume.restrict (box p.1 p.2)) (f := fun q => ENNReal.ofReal |h q|)
    (w := fun q => ENNReal.ofReal (q.1 ^ (3 / 4 - 1 : ℝ)) * ENNReal.ofReal (q.2 ^ (3 / 4 - 1 : ℝ))) (by fun_prop) (by fun_prop)
    ((ae_restrict_mem (measurableSet_box _ _)).mono fun q hq => by
      have h3 : (0 : ℝ) < q.1 := hq.1.1
      have h4 : (0 : ℝ) < q.2 := hq.2.1
      have h5 : 0 < q.1 ^ (3 / 4 - 1 : ℝ) := by positivity
      have h6 : 0 < q.2 ^ (3 / 4 - 1 : ℝ) := by positivity
      exact ⟨mul_ne_zero (ENNReal.ofReal_pos.2 h5).ne' (ENNReal.ofReal_pos.2 h6).ne', ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)
  have e1 : ∫⁻ q in box p.1 p.2, ENNReal.ofReal (q.1 ^ (3 / 4 - 1 : ℝ)) * ENNReal.ofReal (q.2 ^ (3 / 4 - 1 : ℝ)) =
      ENNReal.ofReal ((4 / 3) ^ 2 * (p.1 * p.2) ^ (3 / 4 : ℝ)) := by
    rw [restrict_box_eq, lintegral_prod_mul (f := fun x => ENNReal.ofReal (x ^ (3 / 4 - 1 : ℝ))) (g := fun x => ENNReal.ofReal (x ^ (3 / 4 - 1 : ℝ)))
      (by fun_prop) (by fun_prop), lintegral_Ioc_rpow (by norm_num) h1.le, lintegral_Ioc_rpow (by norm_num) h2.le, ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow h1.le h2.le]
    congr 1; ring
  have e2 : ∫⁻ q in box p.1 p.2, ENNReal.ofReal |h q| ^ 2 / (ENNReal.ofReal (q.1 ^ (3 / 4 - 1 : ℝ)) * ENNReal.ofReal (q.2 ^ (3 / 4 - 1 : ℝ))) ≤ ENNReal.ofReal K := by
    refine le_trans ?_ ((lintegral_mono_set (box_subset hp)).trans hh)
    refine setLIntegral_mono' (measurableSet_box _ _) fun q hq => ?_
    have h3 : (0 : ℝ) < q.1 := hq.1.1
    have h4 : (0 : ℝ) < q.2 := hq.2.1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← ENNReal.ofReal_div_of_pos (by positivity),
      ← Real.mul_rpow h3.le h4.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show (3 / 4 - 1 : ℝ) = -(1 / 4) by norm_num, Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
  rw [e1] at key
  have h7 : ENNReal.ofReal (|dprim h p| ^ 2) ≤ ENNReal.ofReal ((4 / 3) ^ 2 * (p.1 * p.2) ^ (3 / 4 : ℝ) * K) := by
    rw [ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_mul (p := (4 / 3) ^ 2 * (p.1 * p.2) ^ (3 / 4 : ℝ)) (by positivity)]
    exact (pow_le_pow_left' (ofReal_abs_dprim_le h p) 2).trans (key.trans (by gcongr))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine h7.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hK, ← Real.rpow_natCast ((p.1 * p.2) ^ (3 / 8 : ℝ)), ← Real.rpow_mul h12.le]
  norm_num; ring

theorem cw_mul_bound {C : ℝ} (hC : 0 ≤ C) {p : ℝ × ℝ} (hp : p ∈ quad) {x : ℝ} (hx : |x| ≤ C * (p.1 * p.2) ^ (3 / 8 : ℝ)) :
    |cw p * x| ≤ C * (p.1 ^ (-(7 / 8) : ℝ) * p.2 ^ (-(3 / 8) : ℝ)) ∧ |cw p * x| ≤ C * (p.2 ^ (-(7 / 8) : ℝ) * p.1 ^ (-(3 / 8) : ℝ)) := by
  have h1 : (0 : ℝ) < p.1 := hp.1
  have h2 : (0 : ℝ) < p.2 := hp.2
  have key : ∀ s t : ℝ, 0 < s → 0 < t → s * t / (s ^ 2 + t ^ 2) ^ 2 * (s * t) ^ (3 / 8 : ℝ) ≤ s ^ (-(7 / 8) : ℝ) * t ^ (-(3 / 8) : ℝ) := by
    intro s t hs ht
    set R := s ^ 2 + t ^ 2 with hR
    have hR0 : 0 < R := by positivity
    have a1 : s ^ (9 / 4 : ℝ) ≤ R ^ (9 / 8 : ℝ) := by
      calc s ^ (9 / 4 : ℝ) = (s ^ 2) ^ (9 / 8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by rw [hR]; nlinarith) (by norm_num)
    have a2 : t ^ (7 / 4 : ℝ) ≤ R ^ (7 / 8 : ℝ) := by
      calc t ^ (7 / 4 : ℝ) = (t ^ 2) ^ (7 / 8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by rw [hR]; nlinarith) (by norm_num)
    have a3 : s ^ (9 / 4 : ℝ) * t ^ (7 / 4 : ℝ) ≤ R ^ 2 := by
      calc _ ≤ R ^ (9 / 8 : ℝ) * R ^ (7 / 8 : ℝ) := by gcongr
        _ = _ := by rw [← Real.rpow_add hR0, ← Real.rpow_natCast]; norm_num
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have b1 : s ^ (-(7 / 8) : ℝ) * s ^ (9 / 4 : ℝ) = s * s ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add hs]
      nth_rw 2 [← Real.rpow_one s]
      rw [← Real.rpow_add hs]; norm_num
    have b2 : t ^ (-(3 / 8) : ℝ) * t ^ (7 / 4 : ℝ) = t * t ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add ht]
      nth_rw 2 [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; norm_num
    calc _ = s ^ (-(7 / 8) : ℝ) * t ^ (-(3 / 8) : ℝ) * (s ^ (9 / 4 : ℝ) * t ^ (7 / 4 : ℝ)) := by
          rw [Real.mul_rpow hs.le ht.le]; linear_combination (-(t * t ^ (3 / 8 : ℝ))) * b1 - (s ^ (-(7 / 8) : ℝ) * s ^ (9 / 4 : ℝ)) * b2
      _ ≤ _ := by gcongr
  have hc : |cw p * x| ≤ C * (cw p * (p.1 * p.2) ^ (3 / 8 : ℝ)) := by
    have := cw_nonneg h1.le h2.le
    rw [abs_mul, abs_of_nonneg this]
    calc _ ≤ cw p * (C * (p.1 * p.2) ^ (3 / 8 : ℝ)) := by gcongr
      _ = _ := by ring
  refine ⟨hc.trans (mul_le_mul_of_nonneg_left (key _ _ h1 h2) hC), hc.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  have := key _ _ h2 h1
  rw [cw, mul_comm p.1 p.2, add_comm (p.1 ^ 2)]
  exact this

/-- The primitive in `s` of a function that is square integrable up to a term `O(s^{-7/8} t^{-3/8})`. -/
theorem memLp_sprim_of {ρ C : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C) {h g k : ℝ × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (box ρ ρ)))
    (hk : IntegrableOn k (box ρ ρ)) (he : ∀ᵐ p ∂volume.restrict (box ρ ρ), h p = g p + k p)
    (hb : ∀ p ∈ box ρ ρ, |k p| ≤ C * (p.1 ^ (-(7 / 8) : ℝ) * p.2 ^ (-(3 / 8) : ℝ))) : MemLp (sprim h) 2 (volume.restrict (box ρ ρ)) := by
  have h1 : MemLp (fun p : ℝ × ℝ => 8 * C * p.2 ^ (-(3 / 8) : ℝ)) 2 (volume.restrict (box ρ ρ)) := by
    refine MemLp.const_mul ?_ _
    rw [memLp_two_iff_integrable_sq (by fun_prop : Measurable fun p : ℝ × ℝ => p.2 ^ (-(3 / 8) : ℝ)).aestronglyMeasurable]
    have i1 : IntegrableOn (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) (Ioc 0 ρ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ).1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have i2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 ρ) := integrableOn_const (by simp)
    have i3 : Integrable (fun p : ℝ × ℝ => 1 * p.2 ^ (-(3 / 4) : ℝ)) (volume.restrict (box ρ ρ)) := by
      rw [restrict_box_eq]; exact i2.mul_prod i1
    refine i3.congr ((ae_restrict_mem (measurableSet_box _ _)).mono fun p hp => ?_)
    simp only
    rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hp.2.1.le]; norm_num
  have h2 : MemLp (sprim k) 2 (volume.restrict (box ρ ρ)) := by
    refine h1.mono (aestronglyMeasurable_sprim hk.aestronglyMeasurable) ((ae_restrict_mem (measurableSet_box _ _)).mono fun p hp => ?_)
    have p1 : 0 < p.1 := hp.1.1
    have p2 : 0 < p.2 := hp.2.1
    have i1 : IntegrableOn (fun x : ℝ => x ^ (-(7 / 8) : ℝ)) (Ioc 0 p.1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le p1.le).1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have h3 : ‖sprim k p‖ ≤ ∫ x in Ioc 0 p.1, C * p.2 ^ (-(3 / 8) : ℝ) * x ^ (-(7 / 8) : ℝ) := by
      refine norm_integral_le_of_norm_le (i1.const_mul _) ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_)
      exact (hb (x, p.2) ⟨⟨hx.1, hx.2.trans hp.1.2⟩, hp.2⟩).trans_eq (by ring)
    refine h3.trans ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le p1.le, integral_rpow (.inl (by norm_num)), Real.zero_rpow (by norm_num),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h4 : p.1 ^ (-(7 / 8) + 1 : ℝ) ≤ 1 := Real.rpow_le_one p1.le (hp.1.2.trans hρ1) (by norm_num)
    have h5 : 0 ≤ C * p.2 ^ (-(3 / 8) : ℝ) := by positivity
    calc _ = C * p.2 ^ (-(3 / 8) : ℝ) * (8 * p.1 ^ (-(7 / 8) + 1 : ℝ)) := by
          rw [show (-(7 / 8) + 1 : ℝ) = 1 / 8 by norm_num]; ring
      _ ≤ C * p.2 ^ (-(3 / 8) : ℝ) * (8 * 1) := by gcongr
      _ = _ := by ring
  refine ((memLp_sprim hρ hg).add h2).ae_eq ?_
  filter_upwards [sprim_congr he, sprim_add (hg.integrable one_le_two) hk] with p a1 a2
  rw [a1, a2]; rfl

theorem memLp_tprimC_of {ρ C : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C) {h g k : ℝ × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (box ρ ρ)))
    (hk : IntegrableOn k (box ρ ρ)) (he : ∀ᵐ p ∂volume.restrict (box ρ ρ), h p = g p + k p)
    (hb : ∀ p ∈ box ρ ρ, |k p| ≤ C * (p.2 ^ (-(7 / 8) : ℝ) * p.1 ^ (-(3 / 8) : ℝ))) : MemLp (tprimC h) 2 (volume.restrict (box ρ ρ)) := by
  have hs := mp_swap_box ρ ρ
  have := memLp_sprim_of (h := fun p => h p.swap) hρ hρ1 hC (hg.comp_measurePreserving hs) ((hs.integrable_comp hk.aestronglyMeasurable).2 hk)
    (hs.quasiMeasurePreserving.ae he) fun p hp => hb p.swap ⟨hp.2, hp.1⟩
  exact this.comp_measurePreserving hs

end HalfStrip.Corner
