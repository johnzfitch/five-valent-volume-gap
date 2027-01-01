/-
The left end, part 8: for `s ≤ 2` the slices of `F_t` are bounded by `‖H F‖` and by the mass of `F` on `1 < s < 2`. On `s ≥ e` the norms of the
slices of `F` satisfy Gronwall's inequality in both directions; for `s < e` the function is small; the supremum of `|F|` is absorbed.
-/
import FreeEnd.LeftEndNorm

namespace FreeEnd.LeftEnd

open MeasureTheory Set HalfStrip HalfStrip.Corner
open scoped ENNReal ContDiff

/-- Gronwall's inequality for the slices of `F` away from the side `s = 0`. -/
theorem nsq_two (m n : ℝ) {e : ℝ} (he : 0 < e) : ∃ L, 0 ≤ L ∧ ∀ (closed : Prop) (F : ℝ × ℝ → ℝ), IsCore closed F → ∀ s ∈ Icc e 2, ∀ t ∈ Icc e 2,
    nsq F s ≤ L * (nsq F t + ∫ p in Icc 0 2 ×ˢ Icc 0 Real.pi, stripL m n 0 0 F p ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := exists_pot_bound m n he
  have hpi := Real.pi_gt_three
  refine ⟨Real.exp ((1 + Real.pi ^ 2 * K ^ 2) * 2) * (1 + Real.pi ^ 2), by positivity, fun closed F hF s hs t ht => ?_⟩
  have hG := stripL_cont hF m n 0 0
  set G := stripL m n 0 0 F with hGd
  have he2 : e ≤ 2 := hs.1.trans hs.2
  obtain ⟨i1, i2⟩ := nsq_int hG he.le he2
  have hFc := hF.1.continuous
  have hmc := (mx_smooth hF.1).continuous
  have hfc := fs_cont hF.1
  have key : ∀ x ∈ Ioo e 2, |∫ t in (0 : ℝ)..Real.pi, 2 * F (x, t) * fs F (x, t)| ≤ (1 + Real.pi ^ 2 * K ^ 2) * nsq F x + Real.pi ^ 2 * nsq G x := by
    intro x hx
    have hx0 : 0 < x := he.trans hx.1
    have c1 : Continuous fun t => F (x, t) ^ 2 := by fun_prop
    have c2 : Continuous fun t => mx F (x, t) ^ 2 := by fun_prop
    have c3 : Continuous fun t => fs F (x, t) ^ 2 := by fun_prop
    have c4 : Continuous fun t => mx F (x, t) := by fun_prop
    have ig : IntervalIntegrable (fun t => G (x, t) ^ 2) volume 0 Real.pi := slice_ii (k := fun p => G p ^ 2) (hG.pow 2) hx0.le
    have a1 : nsq (mx F) x ≤ 1 / 2 * nsq G x + 1 / 2 * K ^ 2 * nsq F x := by
      rw [nsq, nsq, nsq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (ig.const_mul _) ((c1.intervalIntegrable _ _).const_mul _)]
      refine intervalIntegral.integral_mono_on (by linarith) (c2.intervalIntegrable _ _) ((ig.const_mul _).add ((c1.intervalIntegrable _ _).const_mul _)) fun t ht => ?_
      have h1 := hK (x, t) ⟨⟨hx0.le, hx.2.le⟩, ht⟩ (.inl hx.1.le)
      have h2 : (potential m n 0 0 (x, t) * F (x, t)) ^ 2 ≤ K ^ 2 * F (x, t) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2) (sq_nonneg _)
      have h3 := stripL_eq m n 0 0 F (x, t)
      rw [← hGd] at h3
      have h4 : mx F (x, t) = (G (x, t) - potential m n 0 0 (x, t) * F (x, t)) / 2 := by rw [h3]; ring
      rw [h4]
      nlinarith [sq_nonneg (G (x, t) + potential m n 0 0 (x, t) * F (x, t))]
    have a2 : ∀ t ∈ Icc 0 Real.pi, fs F (x, t) ^ 2 ≤ Real.pi * nsq (mx F) x := fun t ht => by
      have h1 := sq_integral_le ht.1 (c4.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (c2.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      rw [← intervalIntegral.integral_of_le ht.1, ← fs_eq hF.1 hF.2.2.2.2.1 hx0, sub_zero] at h1
      have h2 : ∫ y in Ioc 0 t, mx F (x, y) ^ 2 ≤ nsq (mx F) x := by
        rw [nsq, intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set (c2.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (.of_forall fun _ => sq_nonneg _) (Ioc_subset_Ioc_right ht.2).eventuallyLE
      exact h1.trans (mul_le_mul ht.2 h2 (integral_nonneg fun _ => sq_nonneg _) (by linarith))
    have a3 : ∫ t in (0 : ℝ)..Real.pi, fs F (x, t) ^ 2 ≤ Real.pi * (Real.pi * nsq (mx F) x) := by
      have := intervalIntegral.integral_mono_on (μ := volume) (by linarith) (c3.intervalIntegrable _ _) intervalIntegrable_const a2
      rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    calc _ ≤ ∫ t in (0 : ℝ)..Real.pi, |2 * F (x, t) * fs F (x, t)| := intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ t in (0 : ℝ)..Real.pi, (F (x, t) ^ 2 + fs F (x, t) ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) ((by fun_prop : Continuous fun t => |2 * F (x, t) * fs F (x, t)|).intervalIntegrable _ _)
            ((c1.add c3).intervalIntegrable _ _) fun t _ => ?_
          exact abs_le.2 ⟨by nlinarith [sq_nonneg (F (x, t) + fs F (x, t))], by nlinarith [sq_nonneg (F (x, t) - fs F (x, t))]⟩
      _ = nsq F x + ∫ t in (0 : ℝ)..Real.pi, fs F (x, t) ^ 2 := intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c3.intervalIntegrable _ _)
      _ ≤ _ := by
          have h1 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ Real.pi ^ 2)
          have h2 := nsq_nonneg G x
          have h3 := nsq_nonneg F x
          have h4 : 0 ≤ Real.pi ^ 2 * nsq G x := by positivity
          have h5 : 0 ≤ Real.pi ^ 2 * K ^ 2 * nsq F x := by positivity
          nlinarith
  have h1 := gron_two (a := e) (b := 2) (z := nsq F) (g := fun x => Real.pi ^ 2 * nsq G x) (l := 1 + Real.pi ^ 2 * K ^ 2) (by positivity) (nsq_nonneg F) (hasDerivAt_nsq hF.1)
    (fun x => mul_nonneg (by positivity) (nsq_nonneg G x)) (Integrable.const_mul i1 (Real.pi ^ 2)) key hs ht
  rw [intervalIntegral.integral_const_mul, i2] at h1
  set I := ∫ p in Icc 0 2 ×ˢ Icc 0 Real.pi, G p ^ 2 with hI
  have h2 : ∫ p in Ioc e 2 ×ˢ Ioc 0 Real.pi, G p ^ 2 ≤ I := setIntegral_mono_set (s := Ioc e 2 ×ˢ Ioc 0 Real.pi)
    (integrableOn_strip (hG.pow 2) (subset_refl _) : IntegrableOn (fun p => G p ^ 2) _) (.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall (prod_mono (fun x hx => ⟨he.le.trans hx.1.le, hx.2⟩) Ioc_subset_Icc_self))
  have h3 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have h4 := nsq_nonneg F t
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) ?_
    (add_nonneg h4 (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))) (Real.exp_pos _).le
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.pi ^ 2)
  have h6 : 0 ≤ Real.pi ^ 2 * nsq F t := by positivity
  nlinarith

/-- Values close to the side `s = 0`. -/
theorem small_s (m n : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ K, 0 ≤ K ∧ ∀ (closed : Prop) (F : ℝ × ℝ → ℝ) (M N : ℝ), Bd m n closed F M N →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 Real.pi, F (s, t) ^ 2 ≤ 8 * ε * nsq (ft F) s + 2 * (s * Real.pi) * (N ^ 2 + s * Real.pi * (K * M) ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := exists_pot_bound m n hε
  have hpi := Real.pi_gt_three
  refine ⟨K, hK0, fun closed F M N hB s hs t ht => ?_⟩
  obtain ⟨h1, -, -, h4, h5, -⟩ := hB.core
  set t' := max ε (min t (Real.pi - ε)) with ht'
  have b1 : ε ≤ t' := le_max_left _ _
  have b2 : t' ≤ Real.pi - ε := max_le (by linarith) (min_le_right _ _)
  have b3 : |t - t'| ≤ ε := by
    rw [abs_le, ht']
    rcases max_choice ε (min t (Real.pi - ε)) with h | h <;> rcases min_choice t (Real.pi - ε) with h' | h' <;> rw [h]
    · have := le_max_right ε (min t (Real.pi - ε)); rw [h, h'] at this; constructor <;> linarith [ht.1]
    · have := le_max_right ε (min t (Real.pi - ε)); rw [h, h'] at this; constructor <;> linarith [ht.1, ht.2]
    · rw [h']; constructor <;> linarith
    · rw [h']; have := min_le_left t (Real.pi - ε); rw [h'] at this; constructor <;> linarith [ht.2]
  have hu := nsq_nonneg (ft F) s
  have c1 := (hoelder h1 s (a := t') (b := t) ⟨by linarith, by linarith⟩ ht).trans (mul_le_mul_of_nonneg_right b3 hu)
  have c2 := hoelder h1 s (a := 0) (b := ε) ⟨le_rfl, by linarith⟩ ⟨hε.le, by linarith⟩
  rw [h5 s hs.1, sub_zero, sub_zero, abs_of_pos hε] at c2
  have hmc := (mx_smooth h1).continuous
  have i1 : ∀ k : ℝ × ℝ → ℝ, Continuous k → IntegrableOn k (Ioc 0 s ×ˢ Ioc ε t') := fun k hk =>
    (hk.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have c3 := slice_sq hs.1 (i1 _ hmc) (i1 _ (hmc.pow 2))
  have c4 := mx_sq_le hB.core m n (K := K) (M := M) le_rfl (by linarith [hs.2]) hε.le (by linarith) hs.1 b1 (fun p hp => hK p
    ⟨⟨hp.1.1.le, by linarith [hp.1.2, hs.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩ (.inr ⟨hp.2.1.le, hp.2.2.trans b2⟩)) hB.sup
  have e : ∀ x ∈ Ioc ε t', ∫ a in Ioc 0 s, mx F (a, x) = ft F (s, x) := fun x hx => by
    rw [← intervalIntegral.integral_of_le hs.1, ft_eq h1 h4 ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  rw [setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [e x hx]] at c3
  have hc : Continuous fun t => ft F (s, t) := by have := (ft_smooth h1).continuous; fun_prop
  have c5 := sq_integral_le b1 (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ((hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [← intervalIntegral.integral_of_le b1, f_sub h1] at c5
  have hN := hB.sq
  have hs0 := hs.1
  have c6 : (F (s, t') - F (s, ε)) ^ 2 ≤ s * Real.pi * (N ^ 2 + s * Real.pi * (K * M) ^ 2) := by
    have d1 : ∫ p in Ioc 0 s ×ˢ Ioc ε t', mx F p ^ 2 ≤ N ^ 2 + s * Real.pi * (K * M) ^ 2 := by
      refine c4.trans (add_le_add hN ?_)
      rw [sub_zero]
      gcongr
      linarith
    have d0 : 0 ≤ ∫ p in Ioc 0 s ×ˢ Ioc ε t', mx F p ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [sub_zero] at c3
    calc _ ≤ _ := c5
      _ ≤ (t' - ε) * (s * ∫ p in Ioc 0 s ×ˢ Ioc ε t', mx F p ^ 2) := mul_le_mul_of_nonneg_left c3 (by linarith)
      _ ≤ Real.pi * (s * (N ^ 2 + s * Real.pi * (K * M) ^ 2)) := by
          refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left d1 hs0) (mul_nonneg hs0 d0) (by linarith)
      _ = _ := by ring
  have e2 : F (s, t) = (F (s, t) - F (s, t')) + F (s, ε) + (F (s, t') - F (s, ε)) := by ring
  have h7 : F (s, t) ^ 2 ≤ 4 * (F (s, t) - F (s, t')) ^ 2 + 4 * F (s, ε) ^ 2 + 2 * (F (s, t') - F (s, ε)) ^ 2 := by
    nlinarith [sq_nonneg ((F (s, t) - F (s, t')) - F (s, ε)), sq_nonneg ((F (s, t) - F (s, t')) + F (s, ε) - (F (s, t') - F (s, ε)))]
  linarith

/-- **The estimate for `s ≤ 2`.** -/
theorem near_final (m dn : ℕ) : ∃ C, 0 ≤ C ∧ ∀ F : ℝ × ℝ → ℝ, IsCore (Even dn) F → ∀ s ∈ Icc (0 : ℝ) 2,
    nsq (ft F) s ≤ C * ((∫ p in Icc 0 2 ×ˢ Icc 0 Real.pi, stripL m (dn / 2) 0 0 F p ^ 2) + ∫ x in (1 : ℝ)..2, nsq F x) := by
  have hpi := Real.pi_gt_three
  obtain ⟨C₁, h10, hC₁⟩ := near_sup m dn
  -- the choice of the small numbers
  set ε : ℝ := 1 / (128 * (C₁ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have hεC : 8 * ε * C₁ ≤ 1 / 16 := by
    rw [hε]; rw [show 8 * (1 / (128 * (C₁ + 1))) * C₁ = C₁ / (16 * (C₁ + 1)) by field_simp; ring, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨K, hK0, hK⟩ := small_s m (dn / 2) hε0 hε1
  set e : ℝ := 1 / (6 * (Real.pi * (K + 1))) with he
  have he0 : 0 < e := by positivity
  have hePK : e * (Real.pi * (K + 1)) = 1 / 6 := by rw [he]; field_simp
  have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; nlinarith
  obtain ⟨L, hL0, hL⟩ := nsq_two m (dn / 2) he0
  set c := 2 / ε * L + 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨C₁ * (4 + 8 * c), by positivity, fun F hF s hs => ?_⟩
  set I := ∫ p in Icc 0 2 ×ˢ Icc 0 Real.pi, stripL m (dn / 2) 0 0 F p ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  set B := ∫ x in (1 : ℝ)..2, nsq F x with hB
  have hz : Continuous (nsq F) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_nsq hF.1 x).continuousAt
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg (by norm_num) fun x _ => nsq_nonneg F x
  obtain ⟨p, hp, hpm⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 2 ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ))).exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, by norm_num⟩, le_rfl, by linarith⟩ (f := fun p => |F p|) hF.1.continuous.abs.continuousOn
  have hBd : Bd m (dn / 2) (Even dn) F |F p| √I := ⟨hF, abs_nonneg _, Real.sqrt_nonneg _, fun q hq => hpm hq, by rw [Real.sq_sqrt hI0]⟩
  have hu := hC₁ F _ _ hBd
  have hSq : (√I + |F p|) ^ 2 ≤ 2 * I + 2 * F p ^ 2 := by
    nlinarith [sq_nonneg (√I - |F p|), Real.sq_sqrt hI0, sq_abs (F p)]
  have hu' : nsq (ft F) p.1 ≤ C₁ * (2 * I + 2 * F p ^ 2) := (hu p.1 hp.1).trans (mul_le_mul_of_nonneg_left hSq h10)
  have hM : F p ^ 2 ≤ 1 / 4 * F p ^ 2 + (1 + c) * (I + B) := by
    have g1 : 8 * ε * nsq (ft F) p.1 ≤ 1 / 16 * (2 * I + 2 * F p ^ 2) := by
      calc _ ≤ 8 * ε * (C₁ * (2 * I + 2 * F p ^ 2)) := by gcongr
        _ = 8 * ε * C₁ * (2 * I + 2 * F p ^ 2) := by ring
        _ ≤ _ := by gcongr
    have hcB : 0 ≤ c * (I + B) := by positivity
    rcases le_or_gt e p.1 with h | h
    · obtain ⟨x, hx, hxm⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMinOn ⟨1, by norm_num⟩ hz.continuousOn
      have h1 : nsq F x ≤ B := by
        have := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2) intervalIntegrable_const (hz.intervalIntegrable _ _) fun y hy => hxm hy
        simp only [intervalIntegral.integral_const] at this
        norm_num at this
        exact this
      have h2 := hL (Even dn) F hF p.1 ⟨h, hp.1.2⟩ x ⟨he1.trans hx.1, hx.2⟩
      have h3 := sq_le_avg hF.1 p.1 hp.2 hε0 hε1
      have h4 : 0 ≤ ε * nsq (ft F) p.1 := mul_nonneg hε0.le (nsq_nonneg _ _)
      have h5 : 2 / ε * nsq F p.1 ≤ 2 / ε * (L * (B + I)) := by
        refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left ?_ hL0)) (by positivity)
        linarith
      have h6 : 2 / ε * (L * (B + I)) = c * (I + B) - 2 * (I + B) := by rw [hc]; ring
      rw [Prod.mk.eta] at h3
      nlinarith
    · have h1 := hK (Even dn) F _ _ hBd p.1 ⟨hp.1.1, h.le.trans he1⟩ p.2 hp.2
      rw [Prod.mk.eta, Real.sq_sqrt hI0, mul_pow, sq_abs] at h1
      have q1 : p.1 * Real.pi ≤ e * Real.pi := by gcongr
      have q0 : 0 ≤ p.1 * Real.pi := mul_nonneg hp.1.1 (by linarith)
      have q2 : e * Real.pi ≤ 1 / 6 := by nlinarith [mul_nonneg he0.le (mul_nonneg (by linarith : 0 ≤ Real.pi) hK0)]
      have q3 : p.1 * Real.pi * K ≤ 1 / 6 := by
        calc _ ≤ e * Real.pi * K := by gcongr
          _ ≤ _ := by nlinarith [mul_nonneg he0.le (by linarith : 0 ≤ Real.pi)]
      have q4 : 0 ≤ p.1 * Real.pi * K := by positivity
      have q5 : (p.1 * Real.pi * K) ^ 2 ≤ 1 / 36 := by nlinarith
      have q6 : 2 * (p.1 * Real.pi) * (I + p.1 * Real.pi * (K ^ 2 * F p ^ 2)) = 2 * (p.1 * Real.pi) * I + 2 * (p.1 * Real.pi * K) ^ 2 * F p ^ 2 := by ring
      have q7 : 2 * (p.1 * Real.pi * K) ^ 2 * F p ^ 2 ≤ 2 * (1 / 36) * F p ^ 2 := by gcongr
      have q8 : 2 * (p.1 * Real.pi) * I ≤ 2 * (1 / 6) * I := by gcongr; linarith
      nlinarith [sq_nonneg (F p)]
  refine ((hu s hs).trans (mul_le_mul_of_nonneg_left hSq h10)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h10
  have h2 : 2 * (I + B) ≤ c * (I + B) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hc]; have : 0 ≤ 2 / ε * L := by positivity
    linarith
  linarith

end FreeEnd.LeftEnd
