/-
The outer part of a tail, 17: the bounds of the pairings with the cut-off multipliers, uniform in the cut-off.
-/
import HalfStrip.FreeTailOuterFun

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ} {f k : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ}

/-- The norms of the slices of a test function. -/
noncomputable def T0 (Ψ : ℝ × ℝ → ℝ) (v : ℝ) : ℝ≥0∞ := (∫⁻ U, ‖sl Ψ v U‖ₑ ^ 2) ^ (1 / 2 : ℝ)
noncomputable def T1 (Ψ : ℝ × ℝ → ℝ) (v : ℝ) : ℝ≥0∞ := (∫⁻ U, ENNReal.ofReal (bra U) * ‖sl Ψ v U‖ₑ ^ 2) ^ (1 / 2 : ℝ)

theorem Tst.meas_sl (h : Tst c Ψ) : Measurable fun p : ℝ × ℝ => sl Ψ p.2 p.1 := Complex.measurable_ofReal.comp h.cd.continuous.measurable

theorem Tst.meas_T0 (h : Tst c Ψ) : Measurable (T0 Ψ) := by
  have := h.meas_sl
  exact (Measurable.lintegral_prod_left' (f := fun p : ℝ × ℝ => ‖sl Ψ p.2 p.1‖ₑ ^ 2) (by fun_prop)).pow_const _

theorem Tst.meas_T1 (h : Tst c Ψ) : Measurable (T1 Ψ) := by
  have := h.meas_sl
  have := continuous_bra.measurable
  exact (Measurable.lintegral_prod_left' (f := fun p : ℝ × ℝ => ENNReal.ofReal (bra p.1) * ‖sl Ψ p.2 p.1‖ₑ ^ 2) (by fun_prop)).pow_const _

theorem half_mono {X Y : ℝ≥0∞} (h : X ≤ Y) : X ^ (1 / 2 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)

theorem T0_le_T1 (Ψ : ℝ × ℝ → ℝ) (v : ℝ) : T0 Ψ v ≤ T1 Ψ v := half_mono (lintegral_mono fun U => by
  refine le_mul_of_one_le_left (by simp) ?_
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_bra U))

theorem Ti_le_T0 (u : ℝ → ℂ) : (∫⁻ U, ENNReal.ofReal (bra U)⁻¹ * ‖u U‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ (∫⁻ U, ‖u U‖ₑ ^ 2) ^ (1 / 2 : ℝ) := half_mono (lintegral_mono fun U => by
  refine mul_le_of_le_one_left (by simp) ?_
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_bra U)))

theorem Ti_mulU (Ψ : ℝ × ℝ → ℝ) (v : ℝ) : (∫⁻ U, ENNReal.ofReal (bra U)⁻¹ * ‖sl (fun q => q.1 * Ψ q) v U‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ T1 Ψ v :=
  half_mono (lintegral_mono fun U => by
    have hb := bra_pos U
    have e : sl (fun q => q.1 * Ψ q) v U = (U : ℂ) * sl Ψ v U := by simp only [sl]; push_cast; ring
    rw [e, enorm_mul, mul_pow, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [enorm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hb, ← sq, bra_sq]; linarith)

theorem mult_bdd {b : ℝ} {α : ℝ → ℂ} (hα : Continuous α) {η N : ℝ} (h0 : ∀ z, z ∉ Icc η N → α z = 0) {u : ℝ → ℂ} (hu : Bdd u) : Bdd (multSym b α u) := by
  obtain ⟨C, hC⟩ := (bdd_of_cont hα h0).bdd
  have hw := (continuous_wv hu.integrable).measurable
  have hm := hα.measurable
  refine ⟨Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const, ⟨|C| * ∫ x, ‖u x‖, fun x => ?_⟩, √(N + b), fun x hx => ?_⟩
  · unfold multSym; split_ifs
    · rw [norm_mul]; exact mul_le_mul ((hC _).trans (le_abs_self _)) (norm_wv_le _ _) (norm_nonneg _) (abs_nonneg _)
    · rw [norm_zero]; positivity
  · unfold multSym; split_ifs
    · rw [h0 _ fun hz => ?_, zero_mul]
      exact absurd (Real.abs_le_sqrt (show x ^ 2 ≤ N + b by linarith [hz.2])) (not_le.mpr hx)
    · rfl

theorem mult_sq {b K : ℝ} {α : ℝ → ℂ} (hα : Continuous α) {η N : ℝ} (h0 : ∀ z, z ∉ Icc η N → α z = 0) (hK : ∀ z, 0 < z → ‖α z‖ ≤ K) {u : ℝ → ℂ} (hu : Bdd u) :
    ∫⁻ U, ‖mult b α u U‖ₑ ^ 2 ≤ ENNReal.ofReal ((4 * Real.pi) ^ 2 * K ^ 2) * ∫⁻ U, ‖u U‖ₑ ^ 2 := by
  have B := mult_bdd (b := b) hα h0 hu
  have hpi := Real.pi_pos
  unfold mult
  rw [lintegral_wv B.integrable (B.memLp 2)]
  calc _ ≤ ENNReal.ofReal (4 * Real.pi) * ∫⁻ x : ℝ, ENNReal.ofReal (K ^ 2) * ‖wv u (-x)‖ₑ ^ 2 := by
        refine mul_le_mul_right (lintegral_mono fun x => ?_) _
        unfold multSym; split_ifs with hx
        · have hz : 0 < x ^ 2 - b := by
            have := (Real.sqrt_lt' ((Real.sqrt_nonneg b).trans_lt hx)).mp hx; linarith
          rw [enorm_mul, mul_pow, enorm_sq (α _)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hK _ hz) 2)) _
        · simp
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_neg_eq_self (fun y => ‖wv u y‖ₑ ^ 2), lintegral_wv hu.integrable (hu.memLp 2), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

theorem alp1_le {A n b : ℝ} (hb : 0 ≤ b) (hA : 0 ≤ A)
    (h : ∀ z, 0 < z → ‖muc δ n z‖ ≤ A ∧ ‖muc δ n z‖ * (1 + √(z + c ^ 2)) ≤ A * √z ^ 3 ∧ ‖muc' δ n z‖ * (1 + √(z + c ^ 2)) ≤ A * √z) :
    ∀ z, 0 < z → ‖alp δ n b 1 z‖ ≤ A := by
  intro z hz
  obtain ⟨h1, h2, -⟩ := h z hz
  have t0 := Real.sqrt_pos.mpr hz
  have t1 : √z ≤ √(z + b) := Real.sqrt_le_sqrt (by linarith)
  have n0 := norm_nonneg (muc δ n z)
  have h3 : ‖muc δ n z‖ ≤ A * √z ^ 3 := by nlinarith [Real.sqrt_nonneg (z + c ^ 2)]
  rw [alp_norm, pow_one, div_le_iff₀ (t0.trans_le t1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t1 hA)
  rcases le_total (√z) 1 with ht | ht
  · refine h3.trans (mul_le_mul_of_nonneg_left ?_ hA)
    calc √z ^ 3 = √z * √z ^ 2 := by ring
      _ ≤ √z * 1 := by gcongr; exact pow_le_one₀ t0.le ht
      _ = _ := mul_one _
  · nlinarith

theorem pr_le {g : ℝ × ℝ → ℝ} {H : ℝ × ℝ → ℂ} (h : Integrable (fun p => (g p : ℂ) * H p) (volume.restrict (band c))) :
    ‖pr c g H‖ₑ ≤ ∫⁻ v in Ioo (-c) c, ‖∫ U, (g (U, v) : ℂ) * H (U, v)‖ₑ := by
  rw [pr_iter h]; exact enorm_integral_le_lintegral_enorm _

/-- The uniform bounds. -/
theorem uni_bound (hc : 0 < c) (hU : 1 ≤ U₀) (hδ : 0 < δ) (ht : IsTail c lam U₀ f k) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, 0 < n → ∀ m ρ, Cutoff c δ n m ρ → ∀ Ψ, Tst c Ψ →
    ‖pr c f (W (cs m ρ 0 Ψ))‖ₑ ≤ C * ∫⁻ v in Ioo (-c) c, T0 Ψ v ∧
      ‖pr c f (W (cs m ρ 0 (dV Ψ)))‖ₑ ≤ C * ∫⁻ v in Ioo (-c) c, (1 + Nk k v) * T1 Ψ v := by
  obtain ⟨C₁, hC₁, e1⟩ := est01 hc hU hδ ht
  obtain ⟨C₂, hC₂, e2⟩ := est2 hc hU hδ ht
  obtain ⟨A, hA, hb⟩ := muc_bound c hδ
  set N := ∫⁻ v in Ioo (-c) c, Nk k v with hN
  have hN' : N ≠ ⊤ := (Nk_int hc ht).ne
  set K : ℝ≥0∞ := ENNReal.ofReal ((4 * Real.pi) ^ 2 * A ^ 2) ^ (1 / 2 : ℝ) with hKd
  have hK : K ≠ ⊤ := by simp [hKd]
  have hNv : ∀ v ∈ Ioo (-c) c, ∫⁻ w in Ioo (-c) v, Nk k w ≤ N := fun v hv => lintegral_mono_set (Ioo_subset_Ioo_right hv.2.le)
  have icc : ∀ {v}, v ∈ Ioo (-c) c → v ∈ Icc (-c) c := fun hv => ⟨hv.1.le, hv.2.le⟩
  have cH : ∀ (a : ℂ) (F G : ℝ → ℂ), ∫ U, F U * (a * G U) = a * ∫ U, F U * G U := by
    intro a F G; rw [← integral_const_mul]; congr 1; ext U; ring
  have half : ‖(1 / (2 * Complex.I) : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_div, norm_mul, Complex.norm_I]; norm_num
  have half' : ‖(Complex.I / 2 : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_div, Complex.norm_I]; norm_num
  have cv : ∀ v ∈ Ioo (-c) c, ‖(v : ℂ)‖ₑ ≤ ENNReal.ofReal c := by
    intro v hv; rw [← ofReal_norm, Complex.norm_real]; exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨hv.1.le, hv.2.le⟩)
  set L : ℝ≥0∞ := ‖(lam : ℂ)‖ₑ with hL
  set D : ℝ≥0∞ := C₁ * N + (K + L * (C₁ * N) + ENNReal.ofReal c * (C₁ * N) + ENNReal.ofReal c * (C₂ * N)) with hD
  have hDt : D ≠ ⊤ := by simp [hD, hL, ENNReal.mul_eq_top, hC₁, hC₂, hN', hK]
  refine ⟨D, hDt, fun n hn m ρ h Ψ hΨ => ⟨?_, ?_⟩⟩
  · refine (pr_le (int_f_W hc hU ht (h.cs_sm hΨ 0))).trans ?_
    rw [← lintegral_const_mul _ hΨ.meas_T0]
    refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
    simp only [h.W_cs hn 0 Ψ (icc hv)]
    refine (e1 n hn 0 (by norm_num) v hv _ (hΨ.bdd v)).trans ?_
    calc _ ≤ C₁ * N * T0 Ψ v := mul_le_mul' (mul_le_mul_right (hNv v hv) _) (Ti_le_T0 _)
      _ ≤ _ := mul_le_mul_left (by rw [hD]; exact le_self_add) _
  · have hU1 := hΨ.mulU
    have S1 := h.cs_sm hΨ 1
    have S2 := h.cs_sm hΨ 2
    have S3 := h.cs_sm hU1 1
    have hs3 : Sm fun q : ℝ × ℝ => (q.2 : ℂ) * cs m ρ 1 (fun q => q.1 * Ψ q) q := S3.mul contDiff_snd'
    have hs2 : Sm fun q : ℝ × ℝ => (q.2 : ℂ) * cs m ρ 2 Ψ q := S2.mul contDiff_snd'
    have mT := hΨ.meas_T1
    have mN := measurable_Nk ht.meas'
    -- the four terms
    have b1 : ‖pr c k (W (cs m ρ 1 Ψ))‖ₑ ≤ K * ∫⁻ v in Ioo (-c) c, Nk k v * T1 Ψ v := by
      refine (pr_le (int_k_W hc ht S1)).trans ?_
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
      have hb0 : 0 ≤ c ^ 2 - v ^ 2 := by linarith [sq_le_of_mem hv]
      have hm : AEStronglyMeasurable fun U => W (cs m ρ 1 Ψ) (U, v) := ((continuous_W S1).comp (by fun_prop)).aestronglyMeasurable
      refine (enorm_integral_le_lintegral_enorm _).trans ((cs_bra (ht.meas'.comp (by fun_prop)) hm).trans ?_)
      rw [mul_left_comm]
      refine mul_le_mul' le_rfl ((Ti_le_T0 _).trans ?_)
      simp only [h.W_cs hn 1 Ψ (icc hv)]
      refine le_trans (half_mono (mult_sq (alp_contDiff hδ hn hb0 1).continuous (alp_zero hn 1) (alp1_le hb0 hA (hb n hn)) (hΨ.bdd v))) ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      exact mul_le_mul_right (T0_le_T1 Ψ v) _
    have b2 : ‖pr c f (W (cs m ρ 1 Ψ))‖ₑ ≤ C₁ * N * ∫⁻ v in Ioo (-c) c, T1 Ψ v := by
      refine (pr_le (int_f_W hc hU ht S1)).trans ?_
      rw [← lintegral_const_mul _ mT]
      refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
      simp only [h.W_cs hn 1 Ψ (icc hv)]
      exact (e1 n hn 1 le_rfl v hv _ (hΨ.bdd v)).trans (mul_le_mul' (mul_le_mul_right (hNv v hv) _) ((Ti_le_T0 _).trans (T0_le_T1 Ψ v)))
    have b3 : ‖pr c f (fun p => p.2 * W (cs m ρ 1 (fun q => q.1 * Ψ q)) p)‖ₑ ≤ ENNReal.ofReal c * (C₁ * N) * ∫⁻ v in Ioo (-c) c, T1 Ψ v := by
      refine (pr_le (by simpa only [W_mul_v (fun v => (v : ℂ))] using int_f_W hc hU ht hs3)).trans ?_
      rw [← lintegral_const_mul _ mT]
      refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
      simp only [h.W_cs hn 1 _ (icc hv)]
      rw [cH, enorm_mul, mul_assoc]
      exact mul_le_mul' (cv v hv) ((e1 n hn 1 le_rfl v hv _ (hU1.bdd v)).trans (mul_le_mul' (mul_le_mul_right (hNv v hv) _) (Ti_mulU Ψ v)))
    have b4 : ‖pr c f (fun p => p.2 * W (cs m ρ 2 Ψ) p)‖ₑ ≤ ENNReal.ofReal c * (C₂ * N) * ∫⁻ v in Ioo (-c) c, T1 Ψ v := by
      refine (pr_le (by simpa only [W_mul_v (fun v => (v : ℂ))] using int_f_W hc hU ht hs2)).trans ?_
      rw [← lintegral_const_mul _ mT]
      refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
      simp only [h.W_cs hn 2 Ψ (icc hv)]
      rw [cH, enorm_mul, mul_assoc]
      exact mul_le_mul' (cv v hv) ((e2 n hn v hv _ (hΨ.bdd v)).trans (mul_le_mul' (mul_le_mul_right (hNv v hv) _) (T0_le_T1 Ψ v)))
    set J := ∫⁻ v in Ioo (-c) c, (1 + Nk k v) * T1 Ψ v with hJ
    have j1 : ∫⁻ v in Ioo (-c) c, Nk k v * T1 Ψ v ≤ J := lintegral_mono fun v => mul_le_mul_left le_add_self _
    have j2 : ∫⁻ v in Ioo (-c) c, T1 Ψ v ≤ J := lintegral_mono fun v => le_mul_of_one_le_left (by simp) le_self_add
    rw [h.deriv_id hc hU ht hΨ]
    refine le_trans (b := K * J + L * (C₁ * N * J) + ENNReal.ofReal c * (C₁ * N) * J + ENNReal.ofReal c * (C₂ * N) * J)
      ((enorm_sub_le).trans (add_le_add ((enorm_sub_le).trans (add_le_add ?_ ?_)) (b4.trans (mul_le_mul_right j2 _)))) ?_
    · rw [enorm_mul]
      refine (mul_le_of_le_one_left (by simp) half).trans ((enorm_sub_le).trans (add_le_add (b1.trans (mul_le_mul_right j1 _)) ?_))
      rw [enorm_mul]; exact mul_le_mul_right (b2.trans (mul_le_mul_right j2 _)) _
    · rw [enorm_mul]
      exact (mul_le_of_le_one_left (by simp) half').trans (b3.trans (mul_le_mul_right j2 _))
    · calc _ = (K + L * (C₁ * N) + ENNReal.ofReal c * (C₁ * N) + ENNReal.ofReal c * (C₂ * N)) * J := by ring
        _ ≤ _ := mul_le_mul_left (by rw [hD]; exact le_add_self) _

end HalfStrip.FreeTail.Outer
