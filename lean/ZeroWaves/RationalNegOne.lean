/-
The order of the pole of the angular products at `q = -1` for half-odd `n`: only the largest power of `B` counts.
-/
import ZeroWaves.RationalLimits

namespace ZeroWaves

open Polynomial Filter Topology

lemma near_neg_one : ∀ᶠ q in 𝓝[>] (-1 : ℝ), -1 < q ∧ q < 0 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with q a b using ⟨a, b⟩

lemma lim_neg_one {f : ℝ → ℝ} (h : ContinuousAt f (-1)) : Tendsto f (𝓝[>] (-1)) (𝓝 (f (-1))) := h.tendsto.mono_left nhdsWithin_le_nhds

lemma lim_pow_zero {k : ℕ} (hk : k ≠ 0) : Tendsto (fun q : ℝ => (1 + q) ^ k) (𝓝[>] (-1)) (𝓝 0) := by
  have := lim_neg_one (f := fun q : ℝ => (1 + q) ^ k) (by fun_prop)
  simpa [hk] using this

/-- The leading behaviour of the means of the powers of `1 / (X - c)`. -/
lemma jm_lim (i : ℕ) : (∃ l : ℝ, l ≠ 0 ∧ Tendsto (fun q => (1 + q) ^ (2 * i + 1) * jm (i + 1) 0 q) (𝓝[>] (-1)) (𝓝 l)) ∧
    Tendsto (fun q => (1 + q) ^ (2 * i + 1) * (i * jm i 0 q)) (𝓝[>] (-1)) (𝓝 0) := by
  have hS : ∀ q : ℝ, q ≠ 0 → sq q = (1 + q) * ((1 - q) / (2 * q)) := fun q hq => by unfold sq; field_simp; ring
  have hx : Tendsto xq (𝓝[>] (-1)) (𝓝 (-1)) := by
    have := lim_neg_one (f := xq) (by unfold xq; exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    convert this using 2; norm_num [xq]
  induction i with
  | zero =>
    refine ⟨⟨-1, by norm_num, ?_⟩, by simp⟩
    have := lim_neg_one (f := fun q : ℝ => 2 * q / (1 - q)) (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    rw [show 2 * (-1 : ℝ) / (1 - -1) = -1 by norm_num] at this
    refine this.congr' ?_
    filter_upwards [near_neg_one] with q hq
    have h1 : 1 + q ≠ 0 := by linarith [hq.1]
    have h2 : 1 - q ≠ 0 := by linarith [hq.2]
    rw [jm_one hq.2.ne (abs_lt.mpr ⟨hq.1, by linarith [hq.2]⟩), hS q hq.2.ne]
    have := hq.2.ne
    rw [mul_zero, zero_add, pow_one]
    field_simp
  | succ i ih =>
    obtain ⟨⟨l, hl, h1⟩, h2⟩ := ih
    constructor
    · have h3 : Tendsto (fun q : ℝ => 1 / (((i : ℝ) + 1) * ((1 - q) / (2 * q)) ^ 2)) (𝓝[>] (-1)) (𝓝 (1 / ((i : ℝ) + 1))) := by
        have := lim_neg_one (f := fun q : ℝ => 1 / (((i : ℝ) + 1) * ((1 - q) / (2 * q)) ^ 2))
          (ContinuousAt.div (by fun_prop) (ContinuousAt.mul (by fun_prop) ((ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).pow 2))
            (by norm_num; positivity))
        convert this using 2; norm_num
      refine ⟨1 / ((i : ℝ) + 1) * ((2 * (i : ℝ) + 1) * -1 * l - 0), ?_, (h3.mul (((hx.const_mul (2 * (i : ℝ) + 1)).mul h1).sub h2)).congr' ?_⟩
      · have : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
        have : ((i : ℝ) + 1) ≠ 0 := by positivity
        rw [sub_zero]; exact mul_ne_zero (by positivity) (mul_ne_zero (mul_ne_zero ‹_› (by norm_num)) hl)
      · filter_upwards [near_neg_one] with q hq
        have h4 := jm_rec hq.2.ne (abs_lt.mpr ⟨hq.1, by linarith [hq.2]⟩) i
        rw [hS q hq.2.ne] at h4
        have a1 : (1 - q) / (2 * q) ≠ 0 := div_ne_zero (by linarith [hq.2]) (by linarith [hq.2])
        generalize (1 - q) / (2 * q) = z at *
        have a2 : ((i : ℝ) + 1) ≠ 0 := by positivity
        rw [one_div, inv_mul_eq_div, div_eq_iff (by positivity)]
        rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, pow_add]
        linear_combination (-(1 + q) ^ (2 * i + 1)) * h4
    · have := ((lim_pow_zero two_ne_zero).mul (h1.const_mul ((i : ℝ) + 1)))
      rw [zero_mul] at this
      refine this.congr fun q => ?_
      rw [show 2 * (i + 1) + 1 = 2 + (2 * i + 1) by ring, pow_add _ 2]; push_cast; ring

lemma jm_lim_zero {k N : ℕ} (h : k ≤ N) : Tendsto (fun q => (1 + q) ^ (2 * N + 1) * jm k 0 q) (𝓝[>] (-1)) (𝓝 0) := by
  rcases k with _ | k
  · simp only [jm_zero, mul_one]; exact lim_pow_zero (by omega)
  · obtain ⟨⟨l, _, h1⟩, _⟩ := jm_lim k
    have := (lim_pow_zero (show 2 * (N - k) ≠ 0 by omega)).mul h1
    rw [zero_mul] at this
    refine this.congr fun q => ?_
    rw [← mul_assoc, ← pow_add]; congr 2; omega

/-- The mean of a power of `B`. -/
noncomputable def bm (dn i : ℕ) (q : ℝ) : ℝ := avg fun y => be dn (eq' q) y ^ i

lemma bm_eq {dn : ℕ} (he : ¬Even dn) (i : ℕ) {q : ℝ} (hq : q ≠ 0) (h1 : |q| < 1) :
    bm dn i q = ∑ k ∈ Finset.range (i + 1), ((-(xq q - 1) ^ 2) ^ k * (xq q - 1) ^ (i - k) * (i.choose k)) * jm k 0 q := by
  have e : ∀ y, |y| ≤ 1 → be dn (eq' q) y ^ i =
      ∑ k ∈ Finset.range (i + 1), ((-(xq q - 1) ^ 2) ^ k * (xq q - 1) ^ (i - k) * (i.choose k)) * ((1 / (xq q - y)) ^ k * (1 / (xq q + y)) ^ 0) := by
    intro y hy
    have hb : be dn (eq' q) y = -(xq q - 1) ^ 2 * (1 / (xq q - y)) + (xq q - 1) := by
      have h2 := xq_sub_ne hq h1 hy
      have hx := xq_ne hq
      have e1 : 1 - 1 / xq q * y = (xq q - y) / xq q := by field_simp
      rw [be, b1, ite_eq_right he, eps_eq hq, e1]; field_simp; ring
    rw [hb, add_pow]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
  unfold bm avg jm avg
  rw [intervalIntegral.integral_congr fun t _ => e _ (Real.abs_cos_le_one t),
    intervalIntegral.integral_finsetSum fun k _ => ((cont_term hq h1 k 0).const_mul _).intervalIntegrable _ _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [intervalIntegral.integral_const_mul]; ring

lemma coeff_lim (i k : ℕ) : Tendsto (fun q => (-(xq q - 1) ^ 2) ^ k * (xq q - 1) ^ (i - k) * (i.choose k : ℝ)) (𝓝[>] (-1))
    (𝓝 ((-4) ^ k * (-2) ^ (i - k) * (i.choose k : ℝ))) := by
  have hx : ContinuousAt xq (-1) := by unfold xq; exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have := lim_neg_one (f := fun q => (-(xq q - 1) ^ 2) ^ k * (xq q - 1) ^ (i - k) * (i.choose k : ℝ)) (by fun_prop)
  convert this using 2; norm_num [xq]

lemma near_abs {q : ℝ} (hq : -1 < q ∧ q < 0) : q ≠ 0 ∧ |q| < 1 := ⟨hq.2.ne, abs_lt.mpr ⟨hq.1, by linarith [hq.2]⟩⟩

lemma bm_lim {dn : ℕ} (he : ¬Even dn) (i : ℕ) : ∃ l : ℝ, l ≠ 0 ∧ Tendsto (fun q => (1 + q) ^ (2 * i + 1) * bm dn (i + 1) q) (𝓝[>] (-1)) (𝓝 l) := by
  obtain ⟨⟨l, hl, h1⟩, _⟩ := jm_lim i
  have h2 := tendsto_finsetSum (Finset.range (i + 1)) fun k hk =>
    (coeff_lim (i + 1) k).mul (jm_lim_zero (show k ≤ i by have := Finset.mem_range.mp hk; omega))
  have h3 := h2.add ((coeff_lim (i + 1) (i + 1)).mul h1)
  refine ⟨_, ?_, h3.congr' ?_⟩
  · simp only [mul_zero, Finset.sum_const_zero, zero_add, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    exact mul_ne_zero (by positivity) hl
  · filter_upwards [near_neg_one] with q hq
    obtain ⟨a, b⟩ := near_abs hq
    rw [bm_eq he _ a b, Finset.sum_range_succ _ (i + 1), mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring

lemma bm_lim_zero {dn : ℕ} (he : ¬Even dn) (i : ℕ) : Tendsto (fun q => (1 + q) ^ (2 * i + 1) * bm dn i q) (𝓝[>] (-1)) (𝓝 0) := by
  have h2 := tendsto_finsetSum (Finset.range (i + 1)) fun k hk =>
    (coeff_lim i k).mul (jm_lim_zero (show k ≤ i by have := Finset.mem_range.mp hk; omega))
  simp only [mul_zero, Finset.sum_const_zero] at h2
  refine h2.congr' ?_
  filter_upwards [near_neg_one] with q hq
  obtain ⟨a, b⟩ := near_abs hq
  rw [bm_eq he _ a b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### The remainder -/

lemma root_bound (p : ℚ[X]) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |u| ≤ 1 → |aeval u p - ((p.eval (-1) : ℚ) : ℝ)| ≤ M * (1 + u) := by
  obtain ⟨r, hr⟩ : (X - C (-1)) ∣ p - C (p.eval (-1)) := dvd_iff_isRoot.mpr (by simp)
  obtain ⟨M, hM, h⟩ := poly_bound r
  refine ⟨M, hM, fun u hu => ?_⟩
  have e := congrArg (aeval u) hr
  simp only [map_sub, map_mul, aeval_X, aeval_C, eq_ratCast] at e
  have h1 : 0 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  rw [e, abs_mul, show u - ((-1 : ℚ) : ℝ) = 1 + u by push_cast; ring, abs_of_nonneg h1, mul_comm]
  exact mul_le_mul_of_nonneg_right (h u hu) h1

lemma be_mul_we {dn : ℕ} (he : ¬Even dn) {ε y : ℝ} (hε : |ε| < 1) (hy : |y| ≤ 1) : be dn ε y * (1 + we ε y) ≤ 1 := by
  obtain ⟨h1, h2⟩ := one_sub_pos hε hy
  have h := be_le_even (dn := 0) Even.zero hε hy
  convert h using 1
  rw [be, be, b1, b1, ite_eq_right he, ite_eq_left Even.zero, we]
  field_simp; ring

lemma pow_le_add {b : ℝ} (hb : 0 ≤ b) {i k : ℕ} (h : i ≤ k) : b ^ i ≤ 1 + b ^ k := by
  rcases le_total b 1 with h1 | h1
  · have := pow_le_one₀ hb h1 (n := i); have := pow_nonneg hb k; linarith
  · have := pow_le_pow_right₀ h1 h; linarith

/-- The leading term of a source solution. -/
noncomputable def top (m dn : ℕ) (c : ℕ → ℚ) : ℝ := (c (m - 1) : ℝ) * (((cP dn (m - 1)).eval (-1) : ℚ) : ℝ)

lemma src_top {m dn : ℕ} (hm : 1 ≤ m) (he : ¬Even dn) (c : ℕ → ℚ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ε y : ℝ, |ε| < 1 → |y| ≤ 1 →
    |be dn ε y * (srcE m dn c ε y - top m dn c * be dn ε y ^ (m - 1))| ≤ M * (1 + be dn ε y ^ (m - 1)) ∧
      |srcE m dn c ε y| ≤ M * (1 + be dn ε y ^ (m - 1)) := by
  choose A hA0 hA using fun j => poly_bound (aP m j)
  choose B hB0 hB using fun j => poly_bound (cP dn j)
  obtain ⟨M1, hM1, h1⟩ := root_bound (cP dn (m - 1))
  set S : ℝ := ∑ j ∈ Finset.range m, |(c j : ℝ)| * (A j * B j) with hS
  have hterm : ∀ j, 0 ≤ |(c j : ℝ)| * (A j * B j) := fun j => mul_nonneg (abs_nonneg _) (mul_nonneg (hA0 j) (hB0 j))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hterm j
  have hsub : ∑ j ∈ Finset.range (m - 1), |(c j : ℝ)| * (A j * B j) ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => hterm j
  refine ⟨S + |(c (m - 1) : ℝ)| * M1, by positivity, fun ε y hε hy => ?_⟩
  have hb : 0 ≤ be dn ε y := mul_nonneg (by linarith [(abs_lt.mp hε).2]) (b1_nonneg dn hε hy)
  have hbw := be_mul_we he hε hy
  have hw := we_abs hε hy
  have hb1 : 0 ≤ 1 + be dn ε y ^ (m - 1) := by positivity
  have hAB : ∀ j, |aeval (ue ε y) (aP m j) * aeval (we ε y) (cP dn j)| ≤ A j * B j := fun j => by
    rw [abs_mul]; exact mul_le_mul (hA j _ (ue_abs hε hy)) (hB j _ hw) (abs_nonneg _) (hA0 j)
  constructor
  · have hlast : aP m (m - 1) = 1 := by simp [aP, gA]
    have e : be dn ε y * (srcE m dn c ε y - top m dn c * be dn ε y ^ (m - 1)) =
        (∑ j ∈ Finset.range (m - 1), (c j : ℝ) * (be dn ε y ^ (j + 1) * (aeval (ue ε y) (aP m j) * aeval (we ε y) (cP dn j)))) +
          (c (m - 1) : ℝ) * (be dn ε y ^ (m - 1) * (be dn ε y * (aeval (we ε y) (cP dn (m - 1)) - (((cP dn (m - 1)).eval (-1) : ℚ) : ℝ)))) := by
      have : srcE m dn c ε y = (∑ j ∈ Finset.range (m - 1), (c j : ℝ) * (be dn ε y ^ j * (aeval (ue ε y) (aP m j) * aeval (we ε y) (cP dn j)))) +
          (c (m - 1) : ℝ) * (be dn ε y ^ (m - 1) * aeval (we ε y) (cP dn (m - 1))) := by
        rw [srcE]
        conv_lhs => rw [show m = m - 1 + 1 by omega, Finset.sum_range_succ]
        rw [show m - 1 + 1 = m by omega, hlast, map_one, one_mul]
      rw [this, top, sub_eq_add_neg, mul_add, mul_add, Finset.mul_sum, add_assoc]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · ring
    rw [e, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum (g := fun j => |(c j : ℝ)| * (A j * B j) * (1 + be dn ε y ^ (m - 1)))
        fun j hj => ?_) ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hb _)]
        have a1 := pow_le_add hb (show j + 1 ≤ m - 1 by have := Finset.mem_range.mp hj; omega)
        calc _ ≤ |(c j : ℝ)| * ((1 + be dn ε y ^ (m - 1)) * (A j * B j)) := by gcongr; exact hAB j
          _ = _ := by ring
      · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsub hb1
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg (pow_nonneg hb _), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have a1 : be dn ε y * |aeval (we ε y) (cP dn (m - 1)) - (((cP dn (m - 1)).eval (-1) : ℚ) : ℝ)| ≤ M1 := by
        calc _ ≤ be dn ε y * (M1 * (1 + we ε y)) := mul_le_mul_of_nonneg_left (h1 _ hw) hb
          _ = M1 * (be dn ε y * (1 + we ε y)) := by ring
          _ ≤ M1 * 1 := mul_le_mul_of_nonneg_left hbw hM1
          _ = M1 := mul_one _
      have a2 := pow_nonneg hb (m - 1)
      nlinarith [mul_le_mul_of_nonneg_left a1 a2]
  · have a3 : |srcE m dn c ε y| ≤ S * (1 + be dn ε y ^ (m - 1)) := by
      rw [hS, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hb _)]
      have a1 := pow_le_add hb (show j ≤ m - 1 by have := Finset.mem_range.mp hj; omega)
      calc _ ≤ |(c j : ℝ)| * ((1 + be dn ε y ^ (m - 1)) * (A j * B j)) := by gcongr; exact hAB j
        _ = _ := by ring
    refine a3.trans (mul_le_mul_of_nonneg_right ?_ hb1)
    have := mul_nonneg (abs_nonneg (c (m - 1) : ℝ)) hM1; linarith

lemma mean_neg_one_odd {m dn : ℕ} (hm : 1 ≤ m) (he : ¬Even dn) {c d : ℕ → ℚ} (hc : top m dn c ≠ 0) (hd : top m dn d ≠ 0) :
    ∃ K : ℝ, K ≠ 0 ∧ Tendsto (fun q => (1 + q) ^ (4 * m - 3) * mean (kerF m dn c d) q) (𝓝[>] (-1)) (𝓝 K) := by
  obtain ⟨M1, hM1, h1⟩ := src_top hm he c
  obtain ⟨M2, hM2, h2⟩ := src_top hm he d
  obtain ⟨l, hl, hl'⟩ := bm_lim he (2 * m - 2)
  have hz := bm_lim_zero he (2 * m - 2)
  have hz0 : Tendsto (fun q : ℝ => (1 + q) ^ (2 * (2 * m - 2) + 1)) (𝓝[>] (-1)) (𝓝 0) := lim_pow_zero (by omega)
  set T : ℝ := top m dn c * top m dn d with hT
  set M : ℝ := 2 * (M1 * M2 + |top m dn c| * M2) with hM
  have hM0 : 0 ≤ M := by positivity
  -- the pointwise estimate
  have hpt : ∀ ε y : ℝ, |ε| < 1 → |y| ≤ 1 → |kE m dn c d ε y - T * be dn ε y ^ (2 * m - 2 + 1)| ≤ M * (1 + be dn ε y ^ (2 * m - 2)) := by
    intro ε y hε hy
    obtain ⟨a1, _⟩ := h1 ε y hε hy
    obtain ⟨b1', b2⟩ := h2 ε y hε hy
    have hb : 0 ≤ be dn ε y := mul_nonneg (by linarith [(abs_lt.mp hε).2]) (b1_nonneg dn hε hy)
    have hk : (kap dn : ℝ) = 1 := by simp [kap, he]
    have hp : be dn ε y ^ (2 * m - 2 + 1) = be dn ε y * (be dn ε y ^ (m - 1) * be dn ε y ^ (m - 1)) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hp2 : be dn ε y ^ (2 * m - 2) = be dn ε y ^ (m - 1) * be dn ε y ^ (m - 1) := by rw [← pow_add]; congr 1; omega
    rw [kE, hk, one_mul, hp, hp2, hT]
    have hz1 : 0 ≤ be dn ε y ^ (m - 1) := pow_nonneg hb _
    generalize be dn ε y ^ (m - 1) = z at *
    generalize be dn ε y = b at *
    generalize srcE m dn c ε y = u at *
    generalize srcE m dn d ε y = v at *
    generalize top m dn c = p at *
    generalize top m dn d = r at *
    have e : b * (u * v) - p * r * (b * (z * z)) = (b * (u - p * z)) * v + (p * z) * (b * (v - r * z)) := by ring
    rw [e]
    calc _ ≤ |b * (u - p * z)| * |v| + |p| * z * |b * (v - r * z)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul (p * z), abs_mul p z, abs_of_nonneg hz1]
      _ ≤ (M1 * (1 + z)) * (M2 * (1 + z)) + |p| * z * (M2 * (1 + z)) := by gcongr
      _ ≤ (M1 * (1 + z)) * (M2 * (1 + z)) + |p| * (1 + z) * (M2 * (1 + z)) := by gcongr; linarith
      _ = (M1 * M2 + |p| * M2) * (1 + z) ^ 2 := by ring
      _ ≤ (M1 * M2 + |p| * M2) * (2 * (1 + z * z)) := by gcongr; nlinarith [sq_nonneg (1 - z)]
      _ = _ := by rw [hM]; ring
  -- the estimate for the means
  have hme : ∀ q : ℝ, q ≠ 0 → |q| < 1 → |mean (kerF m dn c d) q - T * bm dn (2 * m - 2 + 1) q| ≤ M * (1 + bm dn (2 * m - 2) q) := by
    intro q hq hq1
    have hε := eps_abs hq1
    have hbc : ∀ i : ℕ, Continuous fun t => be dn (eq' q) (Real.cos t) ^ i := fun i => (continuous_const.mul (vars_cont dn hε).2.2).pow i
    have hkc : Continuous fun t => kE m dn c d (eq' q) (Real.cos t) :=
      continuous_const.mul ((continuous_const.mul (vars_cont dn hε).2.2).mul ((srcE_cont m dn c hε).mul (srcE_cont m dn d hε)))
    have e1 : mean (kerF m dn c d) q = avg (kE m dn c d (eq' q)) := mean_ker m dn c d hq hq1
    have e2 : mean (kerF m dn c d) q - T * bm dn (2 * m - 2 + 1) q = avg fun y => kE m dn c d (eq' q) y - T * be dn (eq' q) y ^ (2 * m - 2 + 1) := by
      rw [e1, bm, ← avg_mul]
      unfold avg
      rw [← mul_sub, ← intervalIntegral.integral_sub (hkc.intervalIntegrable _ _) (((hbc _).const_mul T).intervalIntegrable _ _)]
    have e3 : M * (1 + bm dn (2 * m - 2) q) = avg fun y => M * (1 + be dn (eq' q) y ^ (2 * m - 2)) := by
      rw [avg_mul]; congr 1
      unfold bm avg
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) ((hbc _).intervalIntegrable _ _), mul_add]
      have := Real.pi_ne_zero
      congr 1; simp [this]
    rw [e2, e3]
    unfold avg
    have hpi := Real.pi_pos
    rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (intervalIntegral.abs_integral_le_integral_abs hpi.le).trans ?_
    refine intervalIntegral.integral_mono_on hpi.le ((hkc.sub ((hbc _).const_mul T)).abs.intervalIntegrable _ _)
      (((continuous_const.add (hbc _)).const_mul M).intervalIntegrable _ _) fun t _ => hpt _ _ hε (Real.abs_cos_le_one t)
  have h4 : Tendsto (fun q => (1 + q) ^ (2 * (2 * m - 2) + 1) * (mean (kerF m dn c d) q - T * bm dn (2 * m - 2 + 1) q)) (𝓝[>] (-1)) (𝓝 0) := by
    have hup := (hz0.add hz).const_mul M
    rw [add_zero, mul_zero] at hup
    refine squeeze_zero_norm' ?_ hup
    filter_upwards [near_neg_one] with q hq
    obtain ⟨a, b⟩ := near_abs hq
    have hr : 0 ≤ (1 + q) ^ (2 * (2 * m - 2) + 1) := pow_nonneg (by linarith [hq.1]) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
    calc _ ≤ (1 + q) ^ (2 * (2 * m - 2) + 1) * (M * (1 + bm dn (2 * m - 2) q)) := mul_le_mul_of_nonneg_left (hme q a b) hr
      _ = _ := by ring
  refine ⟨T * l, mul_ne_zero (mul_ne_zero hc hd) hl, ?_⟩
  have h5 := h4.add (hl'.const_mul T)
  rw [zero_add] at h5
  refine h5.congr fun q => ?_
  rw [show 4 * m - 3 = 2 * (2 * m - 2) + 1 by omega]; ring

end ZeroWaves
