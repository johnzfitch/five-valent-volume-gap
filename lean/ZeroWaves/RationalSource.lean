/-
Source solutions: existence, uniqueness, and the integral of a product of two of them as a mean over `t`.
-/
import ZeroWaves.RationalEquation

namespace ZeroWaves

open Polynomial Filter Topology

lemma cont_vars (dn : ℕ) {ε y : ℝ} (h1 : 1 - ε * y ≠ 0) (h2 : 1 + ε * y ≠ 0) : ContinuousAt (fun ε => ue ε y) ε ∧ ContinuousAt (fun ε => we ε y) ε ∧
    ContinuousAt (fun ε => b1 dn ε y) ε ∧ ContinuousAt (fun ε => be dn ε y) ε := by
  have h3 : ContinuousAt (fun ε => b1 dn ε y) ε := by
    unfold b1; split_ifs
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero h1 h2)
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) h1
  exact ⟨ContinuousAt.div (by fun_prop) (by fun_prop) h1, ContinuousAt.div (by fun_prop) (by fun_prop) h2, h3,
    ContinuousAt.mul (by fun_prop) h3⟩

/-- One term of a source solution without the factor `√B`. -/
noncomputable def term (m dn j : ℕ) (ε y : ℝ) : ℝ := be dn ε y ^ j * (aeval (ue ε y) (aP m j) * aeval (we ε y) (cP dn j))

lemma term_cont (m dn j : ℕ) {ε y : ℝ} (h1 : 1 - ε * y ≠ 0) (h2 : 1 + ε * y ≠ 0) : ContinuousAt (fun ε => term m dn j ε y) ε := by
  obtain ⟨a, b, _, d⟩ := cont_vars dn h1 h2
  exact (d.pow j).mul (((aP m j).continuous_aeval.continuousAt.comp a).mul ((cP dn j).continuous_aeval.continuousAt.comp b))

lemma be_zero (dn : ℕ) (y : ℝ) : be dn 0 y = -aeval y (bP dn) := by
  unfold be b1 bP; split_ifs <;> simp

lemma term_zero {m dn j : ℕ} (hj : j < m) (y : ℝ) : term m dn j 0 y = (-1) ^ (m - 1) * aeval y (tP m dn j) := by
  have h := congrArg (aeval y) (gA_comp_neg j (m - 1 - j))
  rw [aeval_comp] at h
  simp only [map_neg, aeval_X, map_mul, map_pow, map_one] at h
  have e : ((-1 : ℝ)) ^ (m - 1) = (-1) ^ j * (-1) ^ (m - 1 - j) := by rw [← pow_add]; congr 1; omega
  rw [term, be_zero, show ue 0 y = -y by simp [ue], show we 0 y = y by simp [we], tP, map_mul, map_pow, map_mul, e, neg_pow]
  unfold aP
  rw [h]; ring

lemma mode_eq {dn : ℕ} {R : ℤ} (hR : Even (R - dn)) {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) :
    √(2 / Real.pi) * Real.sin (R / 2 * t) = √(be dn 0 (Real.cos t)) * (√((kap dn : ℝ) / Real.pi) * aeval (Real.cos t) (thP dn R)) := by
  have hpi := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  rw [be_zero]
  by_cases he : Even dn
  · obtain ⟨r, rfl⟩ : ∃ r, R = 2 * r := by
      obtain ⟨n, rfl⟩ := he; obtain ⟨r, hr⟩ := hR; exact ⟨r + n, by push_cast at hr; linarith⟩
    have h := Chebyshev.U_real_cos t (r - 1)
    simp only [thP, bP, kap, he, ite_true, Chebyshev.aeval_U, map_sub, map_pow, aeval_X, map_one]
    rw [show 2 * r / 2 = r by omega, show -(Real.cos t ^ 2 - 1) = Real.sin t ^ 2 by rw [Real.sin_sq]; ring, Real.sqrt_sq hs.le]
    push_cast at h ⊢
    rw [show 2 * (r : ℝ) / 2 * t = (r - 1 + 1) * t by ring, ← h]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, R = 2 * k + 1 := by
      obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.mp he; obtain ⟨r, hr⟩ := hR; exact ⟨r + n, by push_cast at hr; linarith⟩
    have h2 := Chebyshev.U_real_cos t k
    have h3 := Chebyshev.U_real_cos t (k - 1)
    have hs2 : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hc2 : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simp only [thP, bP, kap, he, ite_false, Chebyshev.aeval_U, map_sub, map_add, aeval_X, map_one]
    rw [show (2 * k + 1) / 2 = k by omega]
    have e1 : -(Real.cos t - 1) = 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul (t / 2); have h' := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h; linarith
    have e2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
    have key : Real.sin (((2 * k + 1 : ℤ) : ℝ) / 2 * t) = Real.sin (t / 2) * ((Chebyshev.U ℝ k).eval (Real.cos t) + (Chebyshev.U ℝ (k - 1)).eval (Real.cos t)) := by
      apply mul_right_cancel₀ (show 2 * Real.cos (t / 2) ≠ 0 by positivity)
      have a1 : Real.sin ((k + 1) * t) = Real.sin (((2 * k + 1 : ℤ) : ℝ) / 2 * t) * Real.cos (t / 2) + Real.cos (((2 * k + 1 : ℤ) : ℝ) / 2 * t) * Real.sin (t / 2) := by
        rw [← Real.sin_add]; congr 1; push_cast; ring
      have a2 : Real.sin (k * t) = Real.sin (((2 * k + 1 : ℤ) : ℝ) / 2 * t) * Real.cos (t / 2) - Real.cos (((2 * k + 1 : ℤ) : ℝ) / 2 * t) * Real.sin (t / 2) := by
        rw [← Real.sin_sub]; congr 1; push_cast; ring
      push_cast at h3
      rw [show (k : ℝ) - 1 + 1 = k by ring] at h3
      rw [e2] at h2 h3
      linear_combination -a1 - a2 - h2 - h3
    rw [key, e1, Real.sqrt_mul (by norm_num), Real.sqrt_sq hs2.le, Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num)]
    simp; ring

lemma inv_cosh_lim : Tendsto (fun s => 1 / Real.cosh s) atTop (𝓝 0) := by
  simp only [one_div]
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun s => ?_) (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  have h1 := Real.add_one_le_exp s
  have h2 := Real.exp_pos (-s)
  rw [Real.cosh_eq]; simp only [id]; linarith

lemma inv_cosh_abs {s : ℝ} (hs : 0 < s) : |1 / Real.cosh s| < 1 := by
  have := Real.one_lt_cosh.mpr hs.ne'
  rw [abs_of_pos (by positivity), div_lt_one (by positivity)]; exact this

lemma cos_abs {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : |Real.cos t| < 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [Real.sin_sq_add_cos_sq t]

/-- The combination with coefficients `c`. -/
noncomputable def comb (m dn : ℕ) (c : ℕ → ℝ) (s t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, c j * (uFactor m j (alpha s + beta t) * vFactor dn j (alpha s - beta t))

lemma comb_eq (m dn : ℕ) (c : ℕ → ℝ) {s t : ℝ} (hs : 0 < s) (h0 : 0 < t) (h1 : t < Real.pi) :
    comb m dn c s t = √(be dn (1 / Real.cosh s) (Real.cos t)) * ∑ j ∈ Finset.range m, c j * term m dn j (1 / Real.cosh s) (Real.cos t) := by
  rw [comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [product_eq m dn j hs h0 h1 (inv_cosh_abs hs) (cos_abs h0 h1), term]; ring

lemma comb_lim (m dn : ℕ) (c : ℕ → ℝ) {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : Tendsto (fun s => comb m dn c s t) atTop
    (𝓝 (√(be dn 0 (Real.cos t)) * ((-1) ^ (m - 1) * ∑ j ∈ Finset.range m, c j * aeval (Real.cos t) (tP m dn j)))) := by
  have a1 : 1 - 0 * Real.cos t ≠ 0 := by simp
  have a2 : 1 + 0 * Real.cos t ≠ 0 := by simp
  have hc : ContinuousAt (fun ε => √(be dn ε (Real.cos t)) * ∑ j ∈ Finset.range m, c j * term m dn j ε (Real.cos t)) 0 :=
    (Real.continuous_sqrt.continuousAt.comp (cont_vars dn a1 a2).2.2.2).mul
      (tendsto_finsetSum _ fun j _ => continuousAt_const.mul (term_cont m dn j a1 a2))
  have h := hc.tendsto.comp inv_cosh_lim
  have e : ∑ j ∈ Finset.range m, c j * term m dn j 0 (Real.cos t) = (-1) ^ (m - 1) * ∑ j ∈ Finset.range m, c j * aeval (Real.cos t) (tP m dn j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [term_zero (Finset.mem_range.mp hj)]; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (comb_eq m dn c hs h0 h1).symm

/-- The normalisation. -/
noncomputable def nrm (m dn : ℕ) : ℝ := (-1) ^ (m - 1) * √((kap dn : ℝ) / Real.pi)

lemma coeff_real {m dn : ℕ} {R : ℤ} {d : ℕ → ℚ} (hd : ∑ j ∈ Finset.range m, C (d j) * tP m dn j = thP dn R) (y : ℝ) :
    ∑ j ∈ Finset.range m, (d j : ℝ) * aeval y (tP m dn j) = aeval y (thP dn R) := by
  rw [← hd, map_sum]; exact Finset.sum_congr rfl fun j _ => by simp

lemma neg_one_sq_pow (k : ℕ) : ((-1 : ℝ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp

/-- The coefficients of a source solution. -/
lemma source_coeff {m dn R : ℕ} (hR : R ∈ freeFreq m dn) {d : ℕ → ℚ} (hd : ∑ j ∈ Finset.range m, C (d j) * tP m dn j = thP dn R) {c : ℕ → ℝ}
    (hc : ∀ t ∈ Set.Ioo 0 Real.pi, Tendsto (fun s => comb m dn c s t) atTop (𝓝 (√(2 / Real.pi) * Real.sin (R / 2 * t)))) :
    ∀ j < m, c j = nrm m dn * d j := by
  have h1 : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∑ j ∈ Finset.range m, (c j - nrm m dn * d j) * aeval y (tP m dn j) = 0 := by
    intro y hy
    have h0 : 0 < Real.arccos y := Real.arccos_pos.mpr hy.2
    have hp : Real.arccos y < Real.pi := by
      refine lt_of_le_of_ne (Real.arccos_le_pi y) fun h => ?_
      have := Real.arccos_eq_pi.mp h; linarith [hy.1]
    have e := tendsto_nhds_unique (comb_lim m dn c h0 hp) (hc _ ⟨h0, hp⟩)
    have hm := mode_eq (freeFreq_even hR) h0 hp
    rw [Int.cast_natCast] at hm
    rw [hm, Real.cos_arccos hy.1.le hy.2.le] at e
    have hb : 0 < be dn 0 y := be_pos dn (by simp) (abs_lt.mpr ⟨hy.1, hy.2⟩)
    have e := mul_left_cancel₀ (Real.sqrt_pos.mpr hb).ne' e
    have e2 := coeff_real hd y
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [e2, nrm]
    linear_combination (-1) ^ (m - 1) * e - (∑ j ∈ Finset.range m, c j * aeval y (tP m dn j)) * neg_one_sq_pow (m - 1)
  have h2 : ∑ j ∈ Finset.range m, C (c j - nrm m dn * d j) * (tP m dn j).map (algebraMap ℚ ℝ) = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).mono fun y hy => ?_)
    simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, eval_zero]
    exact h1 y hy
  intro j hj
  exact sub_eq_zero.mp (tP_indep (K := ℝ) m dn _ h2 j hj)

/-- The form of a source solution on the strip. -/
lemma source_form {m dn R : ℕ} (hR : R ∈ freeFreq m dn) {d : ℕ → ℚ} (hd : ∑ j ∈ Finset.range m, C (d j) * tP m dn j = thP dn R)
    {P : ℝ → ℝ → ℝ} (hP : IsSource m dn R P) {s t : ℝ} (hs : 0 < s) (h0 : 0 < t) (h1 : t < Real.pi) :
    P s t = nrm m dn * (√(be dn (1 / Real.cosh s) (Real.cos t)) * srcE m dn d (1 / Real.cosh s) (Real.cos t)) := by
  obtain ⟨⟨c, hc⟩, hl⟩ := hP
  have hPc : ∀ s t, P s t = comb m dn c s t := hc
  simp only [hPc] at hl
  have h := source_coeff hR hd hl
  have e : ∑ j ∈ Finset.range m, c j * term m dn j (1 / Real.cosh s) (Real.cos t) = nrm m dn * srcE m dn d (1 / Real.cosh s) (Real.cos t) := by
    rw [srcE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj), term]; ring
  rw [hPc, comb_eq m dn c hs h0 h1, e]; ring

theorem source_exists {m dn R : ℕ} (hm : 1 ≤ m) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) :
    ∃ P, IsSource m dn R P ∧ ∀ Q, IsSource m dn R Q → ∀ s t, 0 < s → 0 < t → t < Real.pi → Q s t = P s t := by
  obtain ⟨d, hd⟩ := exists_coeff hm hi hR
  have hP : IsSource m dn R (comb m dn fun j => nrm m dn * d j) := by
    refine ⟨⟨_, fun s t => rfl⟩, fun t ht => ?_⟩
    have h := comb_lim m dn (fun j => nrm m dn * d j) ht.1 ht.2
    have hm := mode_eq (freeFreq_even hR) ht.1 ht.2
    rw [Int.cast_natCast] at hm
    rw [hm]
    convert h using 3
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [coeff_real hd, nrm]
    linear_combination (-(√((kap dn : ℝ) / Real.pi) * aeval (Real.cos t) (thP dn R))) * neg_one_sq_pow (m - 1)
  refine ⟨_, hP, fun Q hQ s t hs h0 h1 => ?_⟩
  rw [source_form hR hd hQ hs h0 h1, source_form hR hd hP hs h0 h1]

/-- The angular product as a mean at `q = e^{-s}`. -/
lemma integral_eq {m dn R L : ℕ} (hR : R ∈ freeFreq m dn) (hL : L ∈ freeFreq m dn) {c d : ℕ → ℚ}
    (hc : ∑ j ∈ Finset.range m, C (c j) * tP m dn j = thP dn R) (hd : ∑ j ∈ Finset.range m, C (d j) * tP m dn j = thP dn L)
    {P Q : ℝ → ℝ → ℝ} (hP : IsSource m dn R P) (hQ : IsSource m dn L Q) {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..Real.pi, P s t * Q s t = mean (kerF m dn c d) (Real.exp (-s)) := by
  have hq := Real.exp_pos (-s)
  have hq1 : |Real.exp (-s)| < 1 := by rw [abs_of_pos hq]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have he : eq' (Real.exp (-s)) = 1 / Real.cosh s := by
    rw [eq', Real.cosh_eq, Real.exp_neg]
    have := Real.exp_pos s
    field_simp
  rw [mean_ker m dn c d hq.ne' hq1, avg, he, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ, t ≠ Real.pi := by simp [MeasureTheory.ae_iff]
  filter_upwards [hne] with t ht hmem
  rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
  have h1 : t < Real.pi := lt_of_le_of_ne hmem.2 ht
  rw [source_form hR hc hP hs hmem.1 h1, source_form hL hd hQ hs hmem.1 h1]
  have hb := (be_pos dn (inv_cosh_abs hs) (cos_abs hmem.1 h1)).le
  have hk : (0 : ℝ) ≤ (kap dn : ℝ) / Real.pi := by
    have : (0 : ℝ) ≤ (kap dn : ℝ) := by unfold kap; split_ifs <;> norm_num
    positivity
  have h2 := Real.mul_self_sqrt hb
  have h3 : nrm m dn * nrm m dn = (kap dn : ℝ) / Real.pi := by
    have := Real.mul_self_sqrt hk
    rw [nrm]; linear_combination (√((kap dn : ℝ) / Real.pi) * √((kap dn : ℝ) / Real.pi)) * neg_one_sq_pow (m - 1) + this
  generalize srcE m dn c (1 / Real.cosh s) (Real.cos t) = x
  generalize srcE m dn d (1 / Real.cosh s) (Real.cos t) = y
  generalize √(be dn (1 / Real.cosh s) (Real.cos t)) = r at h2 ⊢
  rw [← h2]
  linear_combination (r * x * (r * y)) * h3

end ZeroWaves
