/-
The lower bound of `form_limit`, part 11: on bounded strips the test functions are `O(s^{1/4})`, their product with `V₀` has an integrable
bound, and they are equicontinuous, all uniformly in `c`.
-/
import FreeEnd.LowerCorner

namespace FreeEnd.Lower.Local

open MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Lower.Calc FreeEnd.Lower.Pot FreeEnd.Lower.Energy FreeEnd.Lower.Corner

variable {m dn : ℕ} {lam : ℤ} {X c : ℝ} {F : ℝ × ℝ → ℝ}

theorem F_sub_sq (h : Good m dn lam X c F) {Z : ℝ} (hZ : ∀ s ∈ Icc 0 (len c + 4), z F s ≤ Z) {s : ℝ} (hs : s ∈ Icc 0 (len c + 4)) {t t' : ℝ}
    (ht : t ∈ Icc 0 Real.pi) (ht' : t' ∈ Icc 0 Real.pi) : |F (s, t') - F (s, t)| ≤ √Z * √|t' - t| := by
  have key : ∀ {t t' : ℝ}, 0 ≤ t → t ≤ t' → t' ≤ Real.pi → |F (s, t') - F (s, t)| ≤ √Z * √|t' - t| := fun {t t'} h1 h2 h3 => by
    have h4 := P_sub_sq h.two s h1 h2 h3
    rw [h.P_eq hs.1, h.P_eq hs.1] at h4
    rw [abs_of_nonneg (sub_nonneg.2 h2), mul_comm, ← Real.sqrt_mul (sub_nonneg.2 h2)]
    exact Real.abs_le_sqrt (h4.trans (mul_le_mul_of_nonneg_left (hZ s hs) (sub_nonneg.2 h2)))
  rcases le_total t t' with h1 | h1
  · exact key ht.1 h1 ht'.2
  · rw [abs_sub_comm, abs_sub_comm t' t]; exact key ht'.1 h1 ht.2

/-- The rectangles used here. -/
def rt (a b t : ℝ) : Set (ℝ × ℝ) := Ioc a b ×ˢ Ioo 0 t

theorem rt_meas (a b t : ℝ) : MeasurableSet (rt a b t) := measurableSet_Ioc.prod measurableSet_Ioo

theorem rt_fin (a b t : ℝ) : IsFiniteMeasure (volume.restrict (rt a b t)) := ⟨by
  rw [Measure.restrict_apply_univ, rt, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
  exact ENNReal.mul_lt_top (by simp) (by simp)⟩

theorem rt_sub {a b t : ℝ} (ha : 0 ≤ a) (ht : t ≤ Real.pi) : rt a b t ⊆ strip :=
  prod_mono (fun x hx => (ha.trans_lt hx.1 : (0 : ℝ) < x)) (Ioo_subset_Ioo_right ht)

/-- The increment in `s` as an integral over a rectangle. -/
theorem rect (h : Good m dn lam X c F) {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : t ∈ Icc 0 Real.pi) :
    IntegrableOn (stripL m (dn / 2) 0 0 F) (rt a b t) ∧ IntegrableOn (fun p => potential m (dn / 2) 0 0 p * F p) (rt a b t) ∧
      2 * (F (b, t) - F (a, t)) = (∫ p in rt a b t, stripL m (dn / 2) 0 0 F p) - ∫ p in rt a b t, potential m (dn / 2) 0 0 p * F p := by
  have hcm := mixed_continuous h.two
  have := rt_fin a b t
  have im : IntegrableOn (mixed F) (rt a b t) :=
    (hcm.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have ig : IntegrableOn (stripL m (dn / 2) 0 0 F) (rt a b t) :=
    ((stripL_memLp h.core _ _ _ _).mono_measure (Measure.restrict_mono (rt_sub ha ht.2) le_rfl)).integrable (by norm_num)
  have iVF : IntegrableOn (fun p => potential m (dn / 2) 0 0 p * F p) (rt a b t) := by
    refine (ig.sub (im.const_mul 2)).congr (.of_forall fun p => ?_)
    simp only [Pi.sub_apply, stripL, mixed]; ring
  refine ⟨ig, iVF, ?_⟩
  have e1 : F (b, t) - F (a, t) = ∫ p in rt a b t, mixed F p := by
    rw [← h.P_eq (ha.trans hab) t, ← h.P_eq ha t]
    have hN : Continuous fun x => N F (x, t) := by have := continuous_N h.two; fun_prop
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_P h.two x t) (hN.intervalIntegrable _ _),
      intervalIntegral.integral_of_le hab]
    unfold rt at im ⊢
    rw [Measure.volume_eq_prod] at im ⊢
    rw [setIntegral_prod _ im]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    simp only [N]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  rw [e1, ← integral_sub ig iVF, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [stripL, mixed]; ring

/-- The image `H F` on a rectangle. -/
theorem abs_img (h : Good m dn lam X c F) {S A : ℝ}
    (hA : ∫ p in Ioo 0 S ×ˢ Ioo 0 Real.pi, stripL m (dn / 2) 0 0 F p ^ 2 ≤ A) {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < S)
    (ht : t ∈ Icc 0 Real.pi) : |∫ p in rt a b t, stripL m (dn / 2) 0 0 F p| ≤ √(Real.pi * A) * √(b - a) := by
  have := rt_fin a b t
  have hsub : rt a b t ⊆ Ioo 0 S ×ˢ Ioo 0 Real.pi := prod_mono (fun x hx => ⟨ha.trans_lt hx.1, hx.2.trans_lt hb⟩) (Ioo_subset_Ioo_right ht.2)
  have g2 : MemLp (stripL m (dn / 2) 0 0 F) 2 (volume.restrict (Ioo 0 S ×ˢ Ioo 0 Real.pi)) :=
    (stripL_memLp h.core _ _ _ _).mono_measure (Measure.restrict_mono (prod_mono (fun x hx => hx.1) subset_rfl) le_rfl)
  have h1 := sq_setIntegral_le (rect h ha hab ht).1 (g2.integrable_sq.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hvr : volume.real (rt a b t) = (b - a) * t := by
    rw [rt, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le hab, Real.volume_real_Ioo_of_le ht.1, sub_zero]
  rw [measureReal_restrict_apply_univ, hvr] at h1
  have h2 := (setIntegral_mono_set g2.integrable_sq (.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE).trans hA
  have h0 : (0 : ℝ) ≤ ∫ p in rt a b t, stripL m (dn / 2) 0 0 F p ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hA0 : 0 ≤ A := h0.trans h2
  rw [← Real.sqrt_mul (mul_nonneg Real.pi_pos.le hA0)]
  refine Real.abs_le_sqrt (h1.trans ?_)
  calc _ ≤ (b - a) * Real.pi * A := mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.2 hab)) h2 h0
          (mul_nonneg (sub_nonneg.2 hab) Real.pi_pos.le)
    _ = _ := by ring

/-- **The corner estimate.** -/
theorem corner (m dn : ℕ) (lam : ℤ) (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, Good m dn lam X c F → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 Real.pi,
    |F (s, t)| ≤ C * s ^ (1 / 4 : ℝ) := by
  obtain ⟨Z, hZ0, hZ⟩ := energy m dn lam X
  set A := 2 * X ^ 2 + 2 * ((|(lam : ℝ)| + Real.exp 4) * Real.exp 2) ^ 2 with hA
  set I := ∫ t in Ioo 0 Real.pi, (t ^ (-(3 / 4) : ℝ) + (Real.pi - t) ^ (-(3 / 4) : ℝ)) with hI
  set B := kS m (dn / 2) 1 with hB
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hB0 : 0 ≤ B := kS_nonneg _ _ _
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioo fun t ht => by
    have := ht.1; have : 0 < Real.pi - t := sub_pos.2 ht.2; positivity
  have hE : 0 ≤ B * (√Z + √(Real.pi * Z)) := by positivity
  refine ⟨√Z + √(Real.pi * A) + B * (√Z + √(Real.pi * Z)) * (4 * I), by positivity, fun c F h s hs t ht => ?_⟩
  have hL := h.len_pos
  have hz := hZ c F h
  obtain ⟨hs0, hs1⟩ := hs
  set δ := √s with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.2 hs0
  have hδ1 : δ ≤ 1 := Real.sqrt_le_one.2 hs1
  have hδe : √δ = s ^ (1 / 4 : ℝ) := by
    rw [hδ, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le]; norm_num
  have hδs : δ ≤ s ^ (1 / 4 : ℝ) := by rw [← hδe]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  set u := min t (Real.pi - δ) with hu
  have hu1 : u ∈ Icc 0 Real.pi := ⟨le_min ht.1 (by linarith), (min_le_left _ _).trans ht.2⟩
  have hu2 : |t - u| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
    rcases min_choice t (Real.pi - δ) with h1 | h1 <;> rw [hu, h1] <;> linarith [ht.2]
  have hsL : s ∈ Icc 0 (len c + 4) := ⟨hs0.le, by linarith⟩
  have a1 : |F (s, t) - F (s, u)| ≤ √Z * s ^ (1 / 4 : ℝ) := by
    rw [← hδe]
    exact (F_sub_sq h hz hsL hu1 ht).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu2) (Real.sqrt_nonneg _))
  obtain ⟨-, iV, e⟩ := rect h le_rfl hs0.le hu1
  rw [h.core.2.2.2.1 u hu1, sub_zero] at e
  have a2 : |∫ p in rt 0 s u, stripL m (dn / 2) 0 0 F p| ≤ √(Real.pi * A) * s ^ (1 / 4 : ℝ) := by
    have h1 := abs_img h (S := 2) ((h.near_img (by linarith)).trans (div_le_self (by positivity) hL.le)) le_rfl hs0.le (by linarith) hu1
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hδs (Real.sqrt_nonneg _))
  have hsub : rt 0 s u ⊆ Ioc 0 s ×ˢ Ioo 0 Real.pi := prod_mono subset_rfl (Ioo_subset_Ioo_right hu1.2)
  have hsub' : Ioc 0 s ×ˢ Ioo 0 Real.pi ⊆ strip := prod_mono (fun x hx => hx.1) subset_rfl
  have iD := dd_int (a := 3 / 4) (by norm_num) hs0.le
  have a3 : |∫ p in rt 0 s u, potential m (dn / 2) 0 0 p * F p| ≤ B * (√Z + √(Real.pi * Z)) * (4 * I) * s ^ (1 / 4 : ℝ) := by
    have h1 : |∫ p in rt 0 s u, potential m (dn / 2) 0 0 p * F p| ≤ ∫ p in rt 0 s u, B * (√Z + √(Real.pi * Z)) * dd (3 / 4) p := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((iD.mono_set hsub).const_mul _) ?_
      filter_upwards [ae_restrict_mem (rt_meas 0 s u)] with p hp
      have hps := hsub' (hsub hp)
      have x0 : 0 < p.1 := hps.1
      have y0 := hps.2.1
      have t0 : 0 < Real.pi - p.2 := sub_pos.2 hps.2.2
      have hp1 : p.1 ≤ 1 := hp.1.2.trans hs1
      have b1 := pot_corner m (dn / 2) hps hp1
      have hp1L : p.1 ∈ Icc 0 (len c + 4) := ⟨x0.le, by linarith⟩
      have b2 : |F p| ≤ √Z * √p.2 := by
        have := F_sub_sq h hz hp1L ⟨le_rfl, hpi.le⟩ ⟨y0.le, hps.2.2.le⟩
        rwa [h.core.2.2.2.2.1 p.1 x0.le, sub_zero, sub_zero, abs_of_pos y0] at this
      have b3 : |F p| ≤ √(Real.pi * Z) := by
        rw [mul_comm Real.pi, Real.sqrt_mul hZ0]
        exact b2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hps.2.2.le) (Real.sqrt_nonneg _))
      have b4 := cn_sqrt x0 y0
      have b5 := cn_far x0 t0 (by
        have h3 : √p.1 ≤ δ := Real.sqrt_le_sqrt hp.1.2
        have h4 : p.2 < Real.pi - δ := hp.2.2.trans_le (min_le_right _ _)
        linarith)
      have c1 := cn_nonneg x0 y0
      have c2 := cn_nonneg x0 t0
      set d₁ := p.1 ^ (-(3 / 4) : ℝ) * p.2 ^ (-(3 / 4) : ℝ)
      set d₂ := p.1 ^ (-(3 / 4) : ℝ) * (Real.pi - p.2) ^ (-(3 / 4) : ℝ)
      have hd : dd (3 / 4) p = d₁ + d₂ := by unfold dd; ring
      have d10 : 0 ≤ d₁ := by positivity
      have d20 : 0 ≤ d₂ := by positivity
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ B * (cn p.1 p.2 + cn p.1 (Real.pi - p.2)) * |F p| := mul_le_mul_of_nonneg_right b1 (abs_nonneg _)
        _ = B * (cn p.1 p.2 * |F p| + cn p.1 (Real.pi - p.2) * |F p|) := by ring
        _ ≤ B * (cn p.1 p.2 * (√Z * √p.2) + cn p.1 (Real.pi - p.2) * √(Real.pi * Z)) := by gcongr
        _ = B * (√Z * (cn p.1 p.2 * √p.2) + √(Real.pi * Z) * cn p.1 (Real.pi - p.2)) := by ring
        _ ≤ B * (√Z * d₁ + √(Real.pi * Z) * d₂) := by gcongr
        _ ≤ B * ((√Z + √(Real.pi * Z)) * (d₁ + d₂)) := by
            refine mul_le_mul_of_nonneg_left ?_ hB0
            nlinarith [mul_nonneg (Real.sqrt_nonneg Z) d20, mul_nonneg (Real.sqrt_nonneg (Real.pi * Z)) d10]
        _ = _ := by rw [hd]; ring
    refine h1.trans ?_
    rw [integral_const_mul]
    have h2 : ∫ p in rt 0 s u, dd (3 / 4) p ≤ ∫ p in Ioc 0 s ×ˢ Ioo 0 Real.pi, dd (3 / 4) p := by
      refine setIntegral_mono_set iD ?_ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp using dd_nonneg _ (hsub' hp)
    rw [dd_value hs0.le] at h2
    exact (mul_le_mul_of_nonneg_left h2 hE).trans (le_of_eq (by ring))
  have a4 : 2 * |F (s, u)| ≤ √(Real.pi * A) * s ^ (1 / 4 : ℝ) + B * (√Z + √(Real.pi * Z)) * (4 * I) * s ^ (1 / 4 : ℝ) := by
    have h1 := congrArg abs e
    rw [abs_mul, abs_two] at h1
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add a2 a3)
  have a5 : |F (s, t)| ≤ |F (s, t) - F (s, u)| + |F (s, u)| := by
    have := abs_add_le (F (s, t) - F (s, u)) (F (s, u)); rwa [sub_add_cancel] at this
  have := abs_nonneg (F (s, u))
  rw [add_mul, add_mul]
  linarith

/-- The bound `O(s^{1/4})` for all `s ≤ L + 4`. -/
theorem corner' (m dn : ℕ) (lam : ℤ) (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, Good m dn lam X c F → ∀ s ∈ Icc (0 : ℝ) (len c + 4), ∀ t ∈ Icc 0 Real.pi,
    |F (s, t)| ≤ C * s ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := corner m dn lam X
  obtain ⟨Z, hZ0, hZ⟩ := energy m dn lam X
  have hpi := Real.pi_pos
  refine ⟨C + √Z * √Real.pi, by positivity, fun c F h s hs t ht => ?_⟩
  have h0 : 0 ≤ s ^ (1 / 4 : ℝ) := Real.rpow_nonneg hs.1 _
  rcases hs.1.eq_or_lt with h1 | h1
  · rw [← h1, h.core.2.2.2.1 t ht, abs_zero]; rw [← h1] at h0; positivity
  rcases le_total s 1 with h2 | h2
  · have := hC c F h s ⟨h1, h2⟩ t ht
    have : 0 ≤ √Z * √Real.pi * s ^ (1 / 4 : ℝ) := by positivity
    rw [add_mul]; linarith
  · have h3 := F_sub_sq h (hZ c F h) hs ⟨le_rfl, hpi.le⟩ ht
    rw [h.core.2.2.2.2.1 s hs.1, sub_zero, sub_zero, abs_of_nonneg ht.1] at h3
    have h4 : √Z * √t ≤ √Z * √Real.pi := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (Real.sqrt_nonneg _)
    have h5 : 1 ≤ s ^ (1 / 4 : ℝ) := Real.one_le_rpow h2 (by norm_num)
    have h6 : 0 ≤ √Z * √Real.pi := by positivity
    nlinarith [mul_nonneg hC0 h0]

/-- A function that is `O(s^{1/4})` has an integrable product with `V₀`. -/
theorem pot_dom (m n : ℝ) {S C : ℝ} (hC : 0 ≤ C) {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ strip) (hS : p.1 ≤ S)
    (hf : |f p| ≤ C * p.1 ^ (1 / 4 : ℝ)) : ‖potential m n 0 0 p * f p‖ ≤ kS m n S * C * dd (7 / 8) p := by
  have x0 : 0 < p.1 := hp.1
  have y0 := hp.2.1
  have t0 : 0 < Real.pi - p.2 := sub_pos.2 hp.2.2
  have b1 := pot_corner m n hp hS
  have b4 := cn_quarter x0 y0
  have b5 := cn_quarter x0 t0
  have c1 := cn_nonneg x0 y0
  have c2 := cn_nonneg x0 t0
  have hB0 := kS_nonneg m n S
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ kS m n S * (cn p.1 p.2 + cn p.1 (Real.pi - p.2)) * (C * p.1 ^ (1 / 4 : ℝ)) := mul_le_mul b1 hf (abs_nonneg _) (by positivity)
    _ = kS m n S * C * (cn p.1 p.2 * p.1 ^ (1 / 4 : ℝ) + cn p.1 (Real.pi - p.2) * p.1 ^ (1 / 4 : ℝ)) := by ring
    _ ≤ kS m n S * C * (p.1 ^ (-(7 / 8) : ℝ) * p.2 ^ (-(7 / 8) : ℝ) + p.1 ^ (-(7 / 8) : ℝ) * (Real.pi - p.2) ^ (-(7 / 8) : ℝ)) := by gcongr
    _ = _ := by unfold dd; ring

end FreeEnd.Lower.Local
