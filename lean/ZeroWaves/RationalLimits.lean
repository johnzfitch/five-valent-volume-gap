/-
The behaviour of the angular products at `q = 0` and at `q = 1`, and the bound at `q = -1` for integral `n`.
-/
import ZeroWaves.RationalSource

namespace ZeroWaves

open Polynomial Filter Topology

/-- `π` times the product of two source solutions in the variables `ε`, `y = cos t`. -/
noncomputable def kE (m dn : ℕ) (c d : ℕ → ℚ) (ε y : ℝ) : ℝ := (kap dn : ℝ) * (be dn ε y * (srcE m dn c ε y * srcE m dn d ε y))

lemma avg_lim {l : Filter ℝ} [l.IsCountablyGenerated] {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ} (h1 : ∀ᶠ q in l, Continuous fun t => F q (Real.cos t))
    (h2 : ∀ᶠ q in l, ∀ y, |y| ≤ 1 → |F q y| ≤ M) (h3 : ∀ y, |y| < 1 → Tendsto (fun q => F q y) l (𝓝 (f y))) :
    Tendsto (fun q => avg (F q)) l (𝓝 (avg f)) := by
  refine Tendsto.const_mul _ (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_)
  · filter_upwards [h1] with q hq using hq.aestronglyMeasurable
  · filter_upwards [h2] with q hq
    exact Eventually.of_forall fun t _ => by rw [Real.norm_eq_abs]; exact hq _ (Real.abs_cos_le_one t)
  · exact intervalIntegrable_const
  · have hne : ∀ᵐ t : ℝ, t ≠ Real.pi := by simp [MeasureTheory.ae_iff]
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
    exact h3 _ (cos_abs hmem.1 (lt_of_le_of_ne hmem.2 ht))

lemma avg_congr {f g : ℝ → ℝ} (h : ∀ t, 0 < t → t < Real.pi → f (Real.cos t) = g (Real.cos t)) : avg f = avg g := by
  unfold avg
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ, t ≠ Real.pi := by simp [MeasureTheory.ae_iff]
  filter_upwards [hne] with t ht hmem
  rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
  exact h t hmem.1 (lt_of_le_of_ne hmem.2 ht)

lemma avg_const (a : ℝ) : avg (fun _ => a) = a := by
  have := Real.pi_ne_zero; simp [avg]

lemma avg_mul (a : ℝ) (f : ℝ → ℝ) : avg (fun y => a * f y) = a * avg f := by
  unfold avg; rw [intervalIntegral.integral_const_mul]; ring

/-! ### Bounds -/

lemma poly_bound (p : ℚ[X]) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |u| ≤ 1 → |aeval u p| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn p.continuous_aeval.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u hu => (hM u (abs_le.mp hu)).trans (le_max_left _ _)⟩

lemma ue_abs {ε y : ℝ} (hε : |ε| < 1) (hy : |y| ≤ 1) : |ue ε y| ≤ 1 := by
  obtain ⟨h1, _⟩ := one_sub_pos hε hy
  have h2 := abs_lt.mp hε
  have h3 := abs_le.mp hy
  rw [ue, abs_div, abs_of_pos h1, div_le_one h1, abs_le]
  constructor <;> nlinarith

lemma we_abs {ε y : ℝ} (hε : |ε| < 1) (hy : |y| ≤ 1) : |we ε y| ≤ 1 := by
  have h := ue_abs hε (y := -y) (by rwa [abs_neg])
  have e : we ε y = ue ε (-y) := by unfold we ue; ring_nf
  rwa [e]

lemma b1_nonneg (dn : ℕ) {ε y : ℝ} (hε : |ε| < 1) (hy : |y| ≤ 1) : 0 ≤ b1 dn ε y := by
  obtain ⟨h1, h1'⟩ := one_sub_pos hε hy
  have h2 := abs_lt.mp hε
  have h3 := abs_le.mp hy
  unfold b1; split_ifs
  · exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos h1 h1').le
  · exact div_nonneg (by linarith) h1.le

lemma b1_le (dn : ℕ) {ε y : ℝ} (hε : |ε| < 1) (hy : |y| ≤ 1) (h : Even dn ∨ 0 ≤ ε) : b1 dn ε y ≤ 2 := by
  obtain ⟨h1, h1'⟩ := one_sub_pos hε hy
  have h2 := abs_lt.mp hε
  have h3 := abs_le.mp hy
  unfold b1; split_ifs with he
  · rw [div_le_iff₀ (mul_pos h1 h1')]
    have a1 : 0 ≤ 1 - y ^ 2 := by nlinarith
    have a2 : 0 ≤ 1 - ε ^ 2 := by nlinarith
    have a3 : 0 ≤ y ^ 2 * (1 - ε ^ 2) := by positivity
    nlinarith
  · have h := h.resolve_left he
    rw [div_le_iff₀ h1]
    rcases le_total 0 y with hy0 | hy0 <;> nlinarith

lemma be_le_even {dn : ℕ} (he : Even dn) {ε y : ℝ} (hε : |ε| < 1) (hy : |y| ≤ 1) : be dn ε y ≤ 1 := by
  obtain ⟨h1, h1'⟩ := one_sub_pos hε hy
  have h2 := abs_lt.mp hε
  have h3 := abs_le.mp hy
  rw [be, b1, ite_eq_left he, ← mul_div_assoc, div_le_one (mul_pos h1 h1')]
  have a1 : 0 ≤ 1 - y ^ 2 := by nlinarith
  have a2 : 0 ≤ ε ^ 2 := by positivity
  have a3 : 0 ≤ 1 - ε ^ 2 := by nlinarith
  nlinarith [mul_nonneg a2 a1, mul_nonneg (sq_nonneg y) a3]

lemma srcE_bound (m dn : ℕ) (c : ℕ → ℚ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ε y : ℝ, |ε| < 1 → |y| ≤ 1 → |be dn ε y| ≤ 2 → |srcE m dn c ε y| ≤ M := by
  choose A hA0 hA using fun j => poly_bound (aP m j)
  choose B hB0 hB using fun j => poly_bound (cP dn j)
  refine ⟨∑ j ∈ Finset.range m, |(c j : ℝ)| * (2 ^ j * (A j * B j)), Finset.sum_nonneg fun j _ => ?_, fun ε y hε hy hb => ?_⟩
  · have := hA0 j; have := hB0 j; positivity
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_pow]
    have := hA0 j
    have h1 := hA j _ (ue_abs hε hy)
    have h2 := hB j _ (we_abs hε hy)
    gcongr

lemma vars_cont (dn : ℕ) {ε : ℝ} (hε : |ε| < 1) : Continuous (fun t => ue ε (Real.cos t)) ∧ Continuous (fun t => we ε (Real.cos t)) ∧
    Continuous fun t => b1 dn ε (Real.cos t) := by
  have h1 : ∀ t, 1 - ε * Real.cos t ≠ 0 := fun t => (one_sub_pos hε (Real.abs_cos_le_one t)).1.ne'
  have h2 : ∀ t, 1 + ε * Real.cos t ≠ 0 := fun t => (one_sub_pos hε (Real.abs_cos_le_one t)).2.ne'
  refine ⟨Continuous.div (by fun_prop) (by fun_prop) h1, Continuous.div (by fun_prop) (by fun_prop) h2, ?_⟩
  unfold b1; split_ifs
  · exact Continuous.div (by fun_prop) (by fun_prop) fun t => mul_ne_zero (h1 t) (h2 t)
  · exact Continuous.div (by fun_prop) (by fun_prop) h1

lemma srcE_cont (m dn : ℕ) (c : ℕ → ℚ) {ε : ℝ} (hε : |ε| < 1) : Continuous fun t => srcE m dn c ε (Real.cos t) := by
  obtain ⟨h1, h2, h3⟩ := vars_cont dn hε
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (((continuous_const.mul h3).pow j).mul
    (((aP m j).continuous_aeval.comp h1).mul ((cP dn j).continuous_aeval.comp h2)))

lemma srcE_contAt (m dn : ℕ) (c : ℕ → ℚ) {ε y : ℝ} (h1 : 1 - ε * y ≠ 0) (h2 : 1 + ε * y ≠ 0) : ContinuousAt (fun ε => srcE m dn c ε y) ε :=
  tendsto_finsetSum _ fun j _ => continuousAt_const.mul (term_cont m dn j h1 h2)

lemma eps_cont (q : ℝ) : ContinuousAt eq' q := by
  unfold eq'; exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)

/-! ### At `q = 0` -/

lemma avg_cos {k : ℤ} (hk : k ≠ 0) : ∫ t in (0 : ℝ)..Real.pi, Real.cos (k * t) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk', integral_cos]
  simp [Real.sin_int_mul_pi]

lemma sin_orth {R L : ℕ} (hR : 0 < R) (hL : 0 < L) (h : Even ((R : ℤ) - L)) :
    (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, 2 * (Real.sin (R / 2 * t) * Real.sin (L / 2 * t)) = if R = L then 1 else 0 := by
  obtain ⟨k, hk⟩ := h
  have hk1 : (R : ℝ) - L = k + k := by exact_mod_cast hk
  have e : ∀ t : ℝ, 2 * (Real.sin (R / 2 * t) * Real.sin (L / 2 * t)) = Real.cos (k * t) - Real.cos (((k + L : ℤ) : ℝ) * t) := by
    intro t
    rw [show (k : ℝ) * t = R / 2 * t - L / 2 * t by linear_combination (-t / 2) * hk1,
      show ((k + L : ℤ) : ℝ) * t = R / 2 * t + L / 2 * t by push_cast; linear_combination (-t / 2) * hk1, Real.cos_sub, Real.cos_add]
    ring
  simp only [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    avg_cos (show k + (L : ℤ) ≠ 0 by omega)]
  split_ifs with he
  · obtain rfl : k = 0 := by omega
    have := Real.pi_ne_zero
    simp [this]
  · rw [avg_cos (show k ≠ 0 by omega)]; simp

lemma mean_zero {m dn R L : ℕ} (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) (hL : L ∈ freeFreq m dn) {c d : ℕ → ℚ}
    (hc : ∑ j ∈ Finset.range m, C (c j) * tP m dn j = thP dn R) (hd : ∑ j ∈ Finset.range m, C (d j) * tP m dn j = thP dn L) :
    Tendsto (mean (kerF m dn c d)) (𝓝[>] 0) (𝓝 (if R = L then 1 else 0)) := by
  obtain ⟨M1, hM1, h1⟩ := srcE_bound m dn c
  obtain ⟨M2, hM2, h2⟩ := srcE_bound m dn d
  have hev : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < q ∧ q < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with q a b using ⟨a, b⟩
  have h0 : eq' 0 = 0 := by simp [eq']
  have hq1 : ∀ q : ℝ, 0 < q → q < 1 → |eq' q| < 1 ∧ 0 ≤ eq' q := fun q a b =>
    ⟨eps_abs (abs_lt.mpr ⟨by linarith, b⟩), by unfold eq'; positivity⟩
  have key := avg_lim (l := 𝓝[>] (0 : ℝ)) (F := fun q => kE m dn c d (eq' q)) (f := kE m dn c d 0) (M := 2 * (2 * (M1 * M2))) (by
      filter_upwards [hev] with q hq
      have hε := (hq1 q hq.1 hq.2).1
      exact continuous_const.mul ((continuous_const.mul (vars_cont dn hε).2.2).mul ((srcE_cont m dn c hε).mul (srcE_cont m dn d hε)))) (by
      filter_upwards [hev] with q hq y hy
      obtain ⟨hε, hε0⟩ := hq1 q hq.1 hq.2
      have hb0 := b1_nonneg dn hε hy
      have hb1 := b1_le dn hε hy (Or.inr hε0)
      have hb : |be dn (eq' q) y| ≤ 2 := by
        have := abs_lt.mp hε
        rw [be, abs_of_nonneg (mul_nonneg (by linarith) hb0)]; nlinarith
      have hk : |(kap dn : ℝ)| ≤ 2 := by unfold kap; split_ifs <;> norm_num
      rw [kE, abs_mul, abs_mul, abs_mul]
      have a1 := h1 _ y hε hy hb
      have a2 := h2 _ y hε hy hb
      gcongr) (by
      intro y _
      have a1 : 1 - eq' 0 * y ≠ 0 := by simp [h0]
      have a2 : 1 + eq' 0 * y ≠ 0 := by simp [h0]
      have hcA : ContinuousAt (fun ε => kE m dn c d ε y) (eq' 0) :=
        continuousAt_const.mul ((cont_vars dn a1 a2).2.2.2.mul ((srcE_contAt m dn c a1 a2).mul (srcE_contAt m dn d a1 a2)))
      have := (hcA.tendsto.comp (eps_cont 0).tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [h0] at this; exact this)
  have hv : avg (kE m dn c d 0) = if R = L then 1 else 0 := by
    have hpar : Even ((R : ℤ) - L) := by
      have := (freeFreq_even hR).sub (freeFreq_even hL); rwa [sub_sub_sub_cancel_right] at this
    rw [← sin_orth (thP_one hn hi hR).1 (thP_one hn hi hL).1 hpar, avg]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ, t ≠ Real.pi := by simp [MeasureTheory.ae_iff]
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
    have ht1 : t < Real.pi := lt_of_le_of_ne hmem.2 ht
    have hpi := Real.pi_pos
    have e1 := mode_eq (freeFreq_even hR) hmem.1 ht1
    have e2 := mode_eq (freeFreq_even hL) hmem.1 ht1
    rw [Int.cast_natCast] at e1 e2
    have hs : ∀ {T : ℕ} {f : ℕ → ℚ}, ∑ j ∈ Finset.range m, C (f j) * tP m dn j = thP dn T →
        srcE m dn f 0 (Real.cos t) = (-1) ^ (m - 1) * aeval (Real.cos t) (thP dn T) := by
      intro T f hf
      rw [← coeff_real hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := term_zero (dn := dn) (Finset.mem_range.mp hj) (Real.cos t)
      rw [term] at this; rw [this]; ring
    have hb := (be_pos dn (ε := 0) (by simp) (cos_abs hmem.1 ht1)).le
    have hk : (0 : ℝ) ≤ (kap dn : ℝ) / Real.pi := by
      have : (0 : ℝ) ≤ (kap dn : ℝ) := by unfold kap; split_ifs <;> norm_num
      positivity
    have q1 := Real.mul_self_sqrt hb
    have q2 := Real.mul_self_sqrt hk
    have q3 := Real.mul_self_sqrt (show 0 ≤ 2 / Real.pi by positivity)
    have e3 := congrArg₂ (· * ·) e1 e2
    rw [kE, hs hc, hs hd]
    generalize aeval (Real.cos t) (thP dn R) = x at *
    generalize aeval (Real.cos t) (thP dn L) = y at *
    generalize be dn 0 (Real.cos t) = b at *
    have e4 : (2 / Real.pi) * (Real.sin (R / 2 * t) * Real.sin (L / 2 * t)) = b * ((kap dn : ℝ) / Real.pi) * (x * y) := by
      rw [← q3, ← q1, ← q2]
      generalize √(2 / Real.pi) = r at *
      linear_combination e3
    have e5 : 2 * (Real.sin (R / 2 * t) * Real.sin (L / 2 * t)) = b * (kap dn : ℝ) * (x * y) := by
      generalize Real.sin (R / 2 * t) * Real.sin (L / 2 * t) = w at e4 ⊢
      field_simp at e4; linear_combination e4
    rw [e5]
    linear_combination ((kap dn : ℝ) * b * x * y) * neg_one_sq_pow (m - 1)
  rw [hv] at key
  refine key.congr' ?_
  filter_upwards [hev] with q hq
  exact (mean_ker m dn c d hq.1.ne' (abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩)).symm

/-! ### At `q = 1` -/

lemma srcE_one {m dn : ℕ} (hm : 1 ≤ m) (c : ℕ → ℚ) {y : ℝ} (hy : |y| < 1) :
    srcE m dn c 1 y = (c 0 : ℝ) * (((aP m 0).eval 1 : ℚ) * ((cP dn 0).eval 1 : ℚ) : ℝ) := by
  have h := abs_lt.mp hy
  have h1 : ue 1 y = 1 := by rw [ue, one_mul, div_self (by linarith)]
  have h2 : we 1 y = 1 := by rw [we, one_mul, div_self (by linarith)]
  have hv : ∀ p : ℚ[X], aeval (1 : ℝ) p = ((p.eval 1 : ℚ) : ℝ) := fun p => by
    have := aeval_algebraMap_apply ℝ (1 : ℚ) p; simpa using this
  rw [srcE, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)]
  · rw [h1, h2, hv, hv, pow_zero, one_mul]
  · intro j _ hj; simp [be, hj]

lemma mean_one {m dn : ℕ} (hm : 1 ≤ m) {c d : ℕ → ℚ} (hc : c 0 ≠ 0) (hd : d 0 ≠ 0) :
    ∃ K : ℝ, K ≠ 0 ∧ Tendsto (fun q => mean (kerF m dn c d) q / (1 - q) ^ 2) (𝓝[<] 1) (𝓝 K) := by
  obtain ⟨M1, hM1, h1⟩ := srcE_bound m dn c
  obtain ⟨M2, hM2, h2⟩ := srcE_bound m dn d
  have hev : ∀ᶠ q in 𝓝[<] (1 : ℝ), 0 < q ∧ q < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with q a b using ⟨b, a⟩
  have h0 : eq' 1 = 1 := by norm_num [eq']
  have hq1 : ∀ q : ℝ, 0 < q → q < 1 → |eq' q| < 1 ∧ 0 ≤ eq' q := fun q a b =>
    ⟨eps_abs (abs_lt.mpr ⟨by linarith, b⟩), by unfold eq'; positivity⟩
  set G : ℝ → ℝ → ℝ := fun ε y => (kap dn : ℝ) * (b1 dn ε y * (srcE m dn c ε y * srcE m dn d ε y)) with hG
  set v : ℝ := (kap dn : ℝ) * ((if Even dn then 2 else 1) * ((c 0 : ℝ) * (((aP m 0).eval 1 : ℚ) * ((cP dn 0).eval 1 : ℚ) : ℝ) *
    ((d 0 : ℝ) * (((aP m 0).eval 1 : ℚ) * ((cP dn 0).eval 1 : ℚ) : ℝ)))) with hv
  have key := avg_lim (l := 𝓝[<] (1 : ℝ)) (F := fun q => G (eq' q)) (f := fun _ => v) (M := 2 * (2 * (M1 * M2))) (by
      filter_upwards [hev] with q hq
      have hε := (hq1 q hq.1 hq.2).1
      exact continuous_const.mul ((vars_cont dn hε).2.2.mul ((srcE_cont m dn c hε).mul (srcE_cont m dn d hε)))) (by
      filter_upwards [hev] with q hq y hy
      obtain ⟨hε, hε0⟩ := hq1 q hq.1 hq.2
      have hb0 := b1_nonneg dn hε hy
      have hb1 := b1_le dn hε hy (Or.inr hε0)
      have hb : |be dn (eq' q) y| ≤ 2 := by
        have := abs_lt.mp hε
        rw [be, abs_of_nonneg (mul_nonneg (by linarith) hb0)]; nlinarith
      have hb' : |b1 dn (eq' q) y| ≤ 2 := by rwa [abs_of_nonneg hb0]
      have hk : |(kap dn : ℝ)| ≤ 2 := by unfold kap; split_ifs <;> norm_num
      rw [hG]; simp only
      rw [abs_mul, abs_mul, abs_mul]
      have a1 := h1 _ y hε hy hb
      have a2 := h2 _ y hε hy hb
      gcongr) (by
      intro y hy
      have hy' := abs_lt.mp hy
      have a1 : 1 - eq' 1 * y ≠ 0 := by rw [h0, one_mul]; linarith
      have a2 : 1 + eq' 1 * y ≠ 0 := by rw [h0, one_mul]; linarith
      have hcA : ContinuousAt (fun ε => G ε y) (eq' 1) :=
        continuousAt_const.mul ((cont_vars dn a1 a2).2.2.1.mul ((srcE_contAt m dn c a1 a2).mul (srcE_contAt m dn d a1 a2)))
      have := (hcA.tendsto.comp (eps_cont 1).tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      rw [h0] at this
      suffices hGv : G 1 y = v by rw [hGv] at this; exact this
      rw [hG, hv]; simp only
      rw [srcE_one hm c hy, srcE_one hm d hy]
      congr 2
      rw [h0, one_mul] at a1 a2
      unfold b1; split_ifs
      · rw [one_mul, show 1 - y ^ 2 = (1 - y) * (1 + y) by ring, mul_div_assoc, div_self (mul_ne_zero a1 a2)]; norm_num
      · rw [one_mul, div_self a1])
  rw [avg_const] at key
  have hv0 : v ≠ 0 := by
    have b1 : (((aP m 0).eval 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast aP_one m 0
    have b2 : (((cP dn 0).eval 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast cP_one dn 0
    have b3 : (c 0 : ℝ) ≠ 0 := by exact_mod_cast hc
    have b4 : (d 0 : ℝ) ≠ 0 := by exact_mod_cast hd
    have b5 : (kap dn : ℝ) ≠ 0 := by unfold kap; split_ifs <;> norm_num
    have b6 : (if Even dn then (2 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
    rw [hv]; positivity
  have hl : Tendsto (fun q : ℝ => 1 / (1 + q ^ 2)) (𝓝[<] 1) (𝓝 (1 / (1 + 1 ^ 2))) :=
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num) : ContinuousAt (fun q : ℝ => 1 / (1 + q ^ 2)) 1).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨1 / (1 + 1 ^ 2) * v, mul_ne_zero (by norm_num) hv0, (hl.mul key).congr' ?_⟩
  filter_upwards [hev] with q hq
  rw [mean_ker m dn c d hq.1.ne' (abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩)]
  have e1 : 1 - eq' q = (1 - q) ^ 2 / (1 + q ^ 2) := by unfold eq'; field_simp; ring
  have e2 : (fun y => (kap dn : ℝ) * (be dn (eq' q) y * (srcE m dn c (eq' q) y * srcE m dn d (eq' q) y))) = fun y => (1 - eq' q) * G (eq' q) y := by
    ext y; rw [hG]; simp only [be]; ring
  have hq' : (1 - q) ≠ 0 := by linarith [hq.2]
  rw [e2, avg_mul (1 - eq' q) (G (eq' q)), e1]
  change 1 / (1 + q ^ 2) * avg (G (eq' q)) = _
  generalize avg (G (eq' q)) = z
  field_simp

/-! ### At `q = -1`, integral case -/

lemma mean_neg_one_even {m dn : ℕ} (he : Even dn) (c d : ℕ → ℚ) : ∃ M : ℝ, ∀ q : ℝ, q ≠ 0 → |q| < 1 → |mean (kerF m dn c d) q| ≤ M := by
  obtain ⟨M1, hM1, h1⟩ := srcE_bound m dn c
  obtain ⟨M2, hM2, h2⟩ := srcE_bound m dn d
  refine ⟨2 * (2 * (M1 * M2)), fun q hq hq1 => ?_⟩
  have hε := eps_abs hq1
  have hpi := Real.pi_pos
  rw [mean_ker m dn c d hq hq1, avg, abs_mul, abs_of_pos (by positivity)]
  have hb : ∀ y, |y| ≤ 1 → ‖(kap dn : ℝ) * (be dn (eq' q) y * (srcE m dn c (eq' q) y * srcE m dn d (eq' q) y))‖ ≤ 2 * (2 * (M1 * M2)) := by
    intro y hy
    have hb : |be dn (eq' q) y| ≤ 2 := by
      have h3 := abs_lt.mp hε
      have h4 := be_le_even he hε hy
      have h5 : 0 ≤ be dn (eq' q) y := mul_nonneg (by linarith) (b1_nonneg dn hε hy)
      rw [abs_of_nonneg h5]; linarith
    have hk : |(kap dn : ℝ)| ≤ 2 := by unfold kap; split_ifs; norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have a1 := h1 _ y hε hy hb
    have a2 := h2 _ y hε hy hb
    gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) fun t _ => hb (Real.cos t) (Real.abs_cos_le_one t)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hpi] at this
  calc _ ≤ 1 / Real.pi * (2 * (2 * (M1 * M2)) * Real.pi) := by gcongr
    _ = _ := by field_simp

end ZeroWaves
