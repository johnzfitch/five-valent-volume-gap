/-
The reduced form of a function `C(X) + g(X) / (X^d (X² - 1)^E S)` of `q` whose orders at `q = 0`, `1`, `-1` are known.
-/
import ZeroWaves.RationalNegOne

namespace ZeroWaves

open Polynomial Filter Topology Asymptotics

/-- A polynomial in `X = (1 + q²) / (2q)` as a polynomial in `q` over a power of `2q`. -/
lemma homog (p : ℚ[X]) : ∃ (γ : ℕ) (ph w : ℚ[X]), (∀ q : ℝ, q ≠ 0 → aeval q ph = aeval (xq q) p * (2 * q) ^ γ) ∧
    ph = C (p.eval 0) * (2 * X) ^ γ + (1 + X ^ 2) * w := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨g1, p1, w1, h1, e1⟩ := hp
    obtain ⟨g2, p2, w2, h2, e2⟩ := hr
    refine ⟨g1 + g2, p1 * (2 * X) ^ g2 + p2 * (2 * X) ^ g1, w1 * (2 * X) ^ g2 + w2 * (2 * X) ^ g1, fun q hq => ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat, h1 q hq, h2 q hq]; ring
    · rw [e1, e2, eval_add, C_add]; ring
  | monomial n a =>
    refine ⟨n, C a * (1 + X ^ 2) ^ n, if n = 0 then 0 else C a * (1 + X ^ 2) ^ (n - 1), fun q hq => ?_, ?_⟩
    · have : xq q * (2 * q) = 1 + q ^ 2 := by unfold xq; field_simp
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_add, map_mul, map_pow, aeval_X, map_one, aeval_C]
      rw [← this, mul_pow]; ring
    · rcases n with _ | n
      · simp
      · simp; ring

lemma dvd_of_isBigO {l : Filter ℝ} [l.NeBot] {x : ℚ} (hl : l ≤ 𝓝[≠] (x : ℝ)) (k : ℕ) : ∀ p : ℚ[X],
    (fun q => aeval q p) =O[l] (fun q => (q - (x : ℝ)) ^ k) → (X - C x) ^ k ∣ p := by
  have hne : ∀ᶠ q in l, q ≠ (x : ℝ) := hl self_mem_nhdsWithin
  have hx : Tendsto (fun q : ℝ => q) l (𝓝 (x : ℝ)) := hl.trans nhdsWithin_le_nhds
  induction k with
  | zero => intro p _; simp
  | succ k ih =>
    intro p h
    have h0 : Tendsto (fun q : ℝ => (q - (x : ℝ)) ^ (k + 1)) l (𝓝 0) := by
      have := (hx.sub_const (x : ℝ)).pow (k + 1); simpa using this
    have h1 := tendsto_nhds_unique (h.trans_tendsto h0) ((p.continuous_aeval.tendsto (x : ℝ)).comp hx)
    have h2 : p.eval x = 0 := by
      have := aeval_algebraMap_apply ℝ x p
      simp only [eq_ratCast, coe_aeval_eq_eval] at this
      rw [this] at h1; exact_mod_cast h1.symm
    obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr h2
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih r ?_)
    refine ((isBigO_refl (fun q : ℝ => (q - (x : ℝ))⁻¹) l).mul h).congr' ?_ ?_
    · filter_upwards [hne] with q hq
      have := sub_ne_zero.mpr hq
      simp only [map_mul, map_sub, aeval_X, aeval_C, eq_ratCast]; field_simp
    · filter_upwards [hne] with q hq
      have := sub_ne_zero.mpr hq
      rw [pow_succ']; field_simp

lemma isCoprime_of_eval {p : ℚ[X]} {a : ℚ} (h : p.eval a ≠ 0) : IsCoprime p (X - C a) := by
  obtain ⟨r, hr⟩ : (X - C a) ∣ p - C (p.eval a) := dvd_iff_isRoot.mpr (by simp)
  refine ⟨C (p.eval a)⁻¹, -(C (p.eval a)⁻¹ * r), ?_⟩
  have e : C (p.eval a)⁻¹ * C (p.eval a) = 1 := by rw [← C_mul, inv_mul_cancel₀ h, C_1]
  linear_combination C (p.eval a)⁻¹ * hr + e

lemma aeval_rat (p : ℚ[X]) (x : ℚ) : aeval (x : ℝ) p = ((p.eval x : ℚ) : ℝ) := by
  have := aeval_algebraMap_apply ℝ x p
  simpa only [eq_ratCast, coe_aeval_eq_eval] using this

/-- The function of `q`. -/
noncomputable def rf (d E : ℕ) (c g : ℚ[X]) (q : ℝ) : ℝ := aeval (xq q) c + aeval (xq q) g / (xq q ^ d * (xq q ^ 2 - 1) ^ E * sq q)

/-- The common denominator before the reduction. -/
lemma common (d E : ℕ) (c g : ℚ[X]) : ∃ (γ : ℕ) (N₁ : ℚ[X]),
    (∀ q : ℝ, q ≠ 0 → q ^ 2 ≠ 1 → aeval q N₁ = rf d E c g q * ((2 * q) ^ γ * (1 + q ^ 2) ^ d * (1 - q ^ 2) ^ (2 * E + 1))) ∧
      (d ≠ 0 → g.eval 0 ≠ 0 → IsCoprime N₁ (1 + X ^ 2)) := by
  obtain ⟨g1, p1, w1, h1, e1⟩ := homog c
  obtain ⟨g2, p2, w2, h2, e2⟩ := homog g
  refine ⟨g1 + g2, p1 * (2 * X) ^ g2 * (1 + X ^ 2) ^ d * (1 - X ^ 2) ^ (2 * E + 1) + p2 * (2 * X) ^ (g1 + d + (2 * E + 1)), fun q hq hq1 => ?_,
    fun hd hg => ?_⟩
  · simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one, h1 q hq, h2 q hq]
    have hb : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    have ha : 1 + q ^ 2 ≠ 0 := by positivity
    have hu : 2 * q ≠ 0 := by positivity
    have e : xq q ^ d * (xq q ^ 2 - 1) ^ E * sq q = (1 + q ^ 2) ^ d * (1 - q ^ 2) ^ (2 * E + 1) / (2 * q) ^ (d + (2 * E + 1)) := by
      rw [xq_sq hq]
      unfold xq sq
      rw [← pow_mul, mul_assoc, ← pow_succ, div_pow, div_pow, div_mul_div_comm, ← pow_add]
    rw [rf, e]
    generalize aeval (xq q) c = c'
    generalize aeval (xq q) g = g'
    generalize 2 * q = u at *
    generalize 1 + q ^ 2 = a at *
    generalize 1 - q ^ 2 = b at *
    generalize 2 * E + 1 = M at *
    rw [pow_add, pow_add, pow_add, pow_add]
    field_simp
  · have hX : IsCoprime (X : ℚ[X]) (1 + X ^ 2) := ⟨-X, 1, by ring⟩
    have hC : IsCoprime (C (g.eval 0) * (2 * X) ^ (g2 + (g1 + d + (2 * E + 1)))) (1 + X ^ 2) := by
      refine IsCoprime.mul_left ⟨C (g.eval 0)⁻¹, 0, by rw [← C_mul, inv_mul_cancel₀ hg]; simp⟩ (IsCoprime.pow_left (IsCoprime.mul_left ?_ hX))
      exact ⟨C (1 / 2), 0, by rw [C_half]; ring⟩
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    have e : p1 * (2 * X) ^ g2 * (1 + X ^ 2) ^ (d' + 1) * (1 - X ^ 2) ^ (2 * E + 1) + p2 * (2 * X) ^ (g1 + (d' + 1) + (2 * E + 1)) =
        C (g.eval 0) * (2 * X) ^ (g2 + (g1 + (d' + 1) + (2 * E + 1))) +
          (1 + X ^ 2) * (p1 * (2 * X) ^ g2 * (1 + X ^ 2) ^ d' * (1 - X ^ 2) ^ (2 * E + 1) + w2 * (2 * X) ^ (g1 + (d' + 1) + (2 * E + 1))) := by
      rw [e2, pow_add _ g2]; ring
    rw [Nat.succ_eq_add_one, e]
    exact IsCoprime.add_mul_left_left hC _

lemma poly_O (p : ℚ[X]) {l : Filter ℝ} {x : ℝ} (hl : l ≤ 𝓝 x) : (fun q => aeval q p) =O[l] (fun _ => (1 : ℝ)) :=
  ((p.continuous_aeval.tendsto x).mono_left hl).isBigO_one ℝ

lemma near_one : ∀ᶠ q in 𝓝[<] (1 : ℝ), 0 < q ∧ q < 1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with q a b using ⟨b, a⟩

lemma near_zero : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < q ∧ q < 1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with q a b using ⟨a, b⟩

lemma sq_ne_one {q : ℝ} (h : |q| < 1) : q ^ 2 ≠ 1 := ((sq_lt_one_iff_abs_lt_one q).mpr h).ne

/-- The three divisibilities. -/
lemma three_dvd {d E e γ : ℕ} {c g N₁ : ℚ[X]}
    (hN : ∀ q : ℝ, q ≠ 0 → q ^ 2 ≠ 1 → aeval q N₁ = rf d E c g q * ((2 * q) ^ γ * (1 + q ^ 2) ^ d * (1 - q ^ 2) ^ (2 * E + 1)))
    (heE : e ≤ 2 * E + 1) (h0 : rf d E c g =O[𝓝[>] 0] fun _ => (1 : ℝ))
    (h1 : (fun q => rf d E c g q / (1 - q) ^ 2) =O[𝓝[<] 1] fun _ => (1 : ℝ))
    (h2 : (fun q => (1 + q) ^ e * rf d E c g q) =O[𝓝[>] (-1)] fun _ => (1 : ℝ)) :
    ∃ W, N₁ = X ^ γ * (X - C 1) ^ (2 * E + 1 + 2) * (X - C (-1)) ^ (2 * E + 1 - e) * W := by
  have d0 : (X - C 0) ^ γ ∣ N₁ := by
    refine dvd_of_isBigO (l := 𝓝[>] (0 : ℝ)) (by rw [Rat.cast_zero]; exact nhdsWithin_mono _ fun q hq => ne_of_gt hq) γ N₁ ?_
    have := (h0.mul (poly_O (2 ^ γ * (1 + X ^ 2) ^ d * (1 - X ^ 2) ^ (2 * E + 1)) nhdsWithin_le_nhds)).mul (isBigO_refl (fun q : ℝ => (q - ((0 : ℚ) : ℝ)) ^ γ) (𝓝[>] 0))
    refine this.congr' ?_ (Eventually.of_forall fun q => by simp)
    filter_upwards [near_zero] with q hq
    rw [hN q hq.1.ne' (sq_ne_one (abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩))]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one, Rat.cast_zero, sub_zero, mul_pow]; ring
  have d1 : (X - C 1) ^ (2 * E + 1 + 2) ∣ N₁ := by
    refine dvd_of_isBigO (l := 𝓝[<] (1 : ℝ)) (by rw [Rat.cast_one]; exact nhdsWithin_mono _ fun q hq => ne_of_lt hq) _ N₁ ?_
    have := (h1.mul (poly_O ((-1) ^ (2 * E + 1) * (2 * X) ^ γ * (1 + X ^ 2) ^ d * (1 + X) ^ (2 * E + 1)) nhdsWithin_le_nhds)).mul
      (isBigO_refl (fun q : ℝ => (q - ((1 : ℚ) : ℝ)) ^ (2 * E + 1 + 2)) (𝓝[<] 1))
    refine this.congr' ?_ (Eventually.of_forall fun q => by simp)
    filter_upwards [near_one] with q hq
    rw [hN q hq.1.ne' (sq_ne_one (abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩))]
    simp only [map_add, map_neg, map_mul, map_pow, aeval_X, map_ofNat, map_one, Rat.cast_one]
    have a : 1 - q ≠ 0 := by linarith [hq.2]
    rw [show 1 - q ^ 2 = -1 * (1 + q) * (q - 1) by ring, mul_pow (-1 * (1 + q)), mul_pow (-1 : ℝ), pow_add (q - 1), show (q - 1) ^ 2 = (1 - q) ^ 2 by ring]
    field_simp
  have d2 : (X - C (-1)) ^ (2 * E + 1 - e) ∣ N₁ := by
    refine dvd_of_isBigO (l := 𝓝[>] (-1 : ℝ)) (by rw [Rat.cast_neg, Rat.cast_one]; exact nhdsWithin_mono _ fun q hq => ne_of_gt hq) _ N₁ ?_
    have := (h2.mul (poly_O ((2 * X) ^ γ * (1 + X ^ 2) ^ d * (1 - X) ^ (2 * E + 1)) nhdsWithin_le_nhds)).mul
      (isBigO_refl (fun q : ℝ => (q - ((-1 : ℚ) : ℝ)) ^ (2 * E + 1 - e)) (𝓝[>] (-1)))
    refine this.congr' ?_ (Eventually.of_forall fun q => by simp)
    filter_upwards [near_neg_one] with q hq
    rw [hN q hq.2.ne (sq_ne_one (near_abs hq).2)]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one, Rat.cast_one, Rat.cast_neg, sub_neg_eq_add]
    have a : (1 + q) ^ (2 * E + 1) = (1 + q) ^ e * (q + 1) ^ (2 * E + 1 - e) := by rw [add_comm q 1, ← pow_add]; congr 1; omega
    rw [show 1 - q ^ 2 = (1 + q) * (1 - q) by ring, mul_pow (1 + q), a]; ring
  have c1 := isCoprime_lin (show (0 : ℚ) ≠ 1 by norm_num) γ (2 * E + 1 + 2)
  have c2 := (isCoprime_lin (show (0 : ℚ) ≠ -1 by norm_num) γ (2 * E + 1 - e)).mul_left (isCoprime_lin (show (1 : ℚ) ≠ -1 by norm_num) (2 * E + 1 + 2) (2 * E + 1 - e))
  obtain ⟨W, hW⟩ := c2.mul_dvd (c1.mul_dvd d0 d1) d2
  exact ⟨W, by rw [hW, C_0, sub_zero]⟩

/-- The reduced form. -/
theorem reduce {d E e : ℕ} {c g : ℚ[X]} (hg : d ≠ 0 → g.eval 0 ≠ 0) (heE : e ≤ 2 * E + 1) {δ : ℚ} {K₁ : ℝ} (hK₁ : K₁ ≠ 0)
    (h0 : Tendsto (rf d E c g) (𝓝[>] 0) (𝓝 (δ : ℝ))) (h1 : Tendsto (fun q => rf d E c g q / (1 - q) ^ 2) (𝓝[<] 1) (𝓝 K₁))
    (h2 : (fun q => (1 + q) ^ e * rf d E c g q) =O[𝓝[>] (-1)] fun _ => (1 : ℝ))
    (h3 : e ≠ 0 → ∃ K : ℝ, K ≠ 0 ∧ Tendsto (fun q => (1 + q) ^ e * rf d E c g q) (𝓝[>] (-1)) (𝓝 K)) :
    ∃ N : ℚ[X], N.coeff 0 = δ ∧ N.rootMultiplicity 1 = 2 ∧ IsCoprime N ((1 + X ^ 2) ^ d * (1 + X) ^ e) ∧
      ∀ q : ℝ, q ≠ 0 → q ^ 2 ≠ 1 → rf d E c g q * ((1 + q ^ 2) ^ d * (1 + q) ^ e) = aeval q N := by
  obtain ⟨γ, N₁, hN, hcop⟩ := common d E c g
  obtain ⟨W, hW⟩ := three_dvd hN heE (h0.isBigO_one ℝ) (h1.isBigO_one ℝ) h2
  set k : ℚ := (-1) ^ (2 * E + 1) * 2 ^ γ with hk
  have hk0 : k ≠ 0 := by rw [hk]; positivity
  have hval : ∀ q : ℝ, q ≠ 0 → q ^ 2 ≠ 1 → rf d E c g q * ((1 + q ^ 2) ^ d * (1 + q) ^ e) = (q - 1) ^ 2 * aeval q (C k⁻¹ * W) := by
    intro q hq hq1
    have h := hN q hq hq1
    rw [hW] at h
    simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_one, Rat.cast_neg, sub_neg_eq_add] at h
    have a1 : q - 1 ≠ 0 := fun h => hq1 (by rw [sub_eq_zero.mp h, one_pow])
    have a2 : 1 + q ≠ 0 := fun h => hq1 (by rw [show q = -1 by linarith]; norm_num)
    have a3 : (1 + q) ^ (2 * E + 1) = (1 + q) ^ e * (1 + q) ^ (2 * E + 1 - e) := by rw [← pow_add]; congr 1; omega
    rw [show 1 - q ^ 2 = -1 * (1 + q) * (q - 1) by ring, mul_pow (-1 * (1 + q)), mul_pow (-1 : ℝ), a3, add_comm q 1, pow_add (q - 1), mul_pow (2 : ℝ)] at h
    have a4 : (k : ℝ) = (-1) ^ (2 * E + 1) * 2 ^ γ := by rw [hk]; push_cast; ring
    have a5 : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    have a6 : q ^ γ * (q - 1) ^ (2 * E + 1) * (1 + q) ^ (2 * E + 1 - e) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ a1)) (pow_ne_zero _ a2)
    simp only [map_mul, aeval_C, eq_ratCast, Rat.cast_inv]
    apply mul_left_cancel₀ a5
    apply mul_left_cancel₀ a6
    rw [show (k : ℝ) * ((q - 1) ^ 2 * ((k : ℝ)⁻¹ * aeval q W)) = (q - 1) ^ 2 * aeval q W by field_simp, a4]
    linear_combination -h
  set V := C k⁻¹ * W with hV
  have hval' : ∀ q : ℝ, q ≠ 0 → q ^ 2 ≠ 1 → rf d E c g q * ((1 + q ^ 2) ^ d * (1 + q) ^ e) = aeval q ((X - C 1) ^ 2 * V) := fun q hq hq1 => by
    rw [hval q hq hq1]; simp
  have hV1 : V.eval 1 ≠ 0 := by
    have a1 := h1.mul (((((1 : ℚ[X]) + X ^ 2) ^ d * (1 + X) ^ e).continuous_aeval.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
    have a2 := (V.continuous_aeval.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    have a3 := tendsto_nhds_unique (a1.congr' (by
      filter_upwards [near_one] with q hq
      have b1 := hval q hq.1.ne' (sq_ne_one (abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩))
      have b2 : 1 - q ≠ 0 := by linarith [hq.2]
      simp only [map_add, map_mul, map_pow, aeval_X, map_one]
      rw [div_mul_eq_mul_div, b1, div_eq_iff (pow_ne_zero _ b2)]; ring)) a2
    have a4 := aeval_rat V 1
    rw [Rat.cast_one] at a4
    rw [a4] at a3
    intro h
    rw [h, Rat.cast_zero] at a3
    refine mul_ne_zero hK₁ ?_ a3
    simp only [map_add, map_mul, map_pow, aeval_X, map_one]; positivity
  have hV0 : V ≠ 0 := by rintro h; rw [h] at hV1; simp at hV1
  refine ⟨(X - C 1) ^ 2 * V, ?_, ?_, ?_, hval'⟩
  · have a1 := h0.mul (((((1 : ℚ[X]) + X ^ 2) ^ d * (1 + X) ^ e).continuous_aeval.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    have a2 := (((X - C 1) ^ 2 * V).continuous_aeval.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have a3 := tendsto_nhds_unique (a1.congr' (by
      filter_upwards [near_zero] with q hq
      rw [← hval' q hq.1.ne' (sq_ne_one (abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩))]; simp)) a2
    have a4 := aeval_rat ((X - C 1) ^ 2 * V) 0
    rw [Rat.cast_zero] at a4
    rw [a4] at a3
    rw [coeff_zero_eq_eval_zero]
    simp only [map_add, map_mul, map_pow, aeval_X, map_one] at a3
    norm_num at a3
    rw [show eval 0 ((X - C 1) ^ 2 * V) = eval 0 V by simp]
    exact_mod_cast a3.symm
  · rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1)) hV0), rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hV1]
  · refine IsCoprime.mul_right ?_ ?_
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [pow_zero]; exact isCoprime_one_right
      · refine IsCoprime.pow_right ?_
        have b1 := hcop hd.ne' (hg hd.ne')
        have b2 : IsCoprime ((X - C 1) ^ 2 * W) (1 + X ^ 2) :=
          b1.of_isCoprime_of_dvd_left ⟨X ^ γ * (X - C 1) ^ (2 * E + 1) * (X - C (-1)) ^ (2 * E + 1 - e), by rw [hW, pow_add (X - C 1)]; ring⟩
        rw [hV, mul_left_comm]
        exact IsCoprime.mul_left ⟨C k, 0, by rw [← C_mul, mul_inv_cancel₀ hk0]; simp⟩ b2
    · rcases Nat.eq_zero_or_pos e with rfl | he
      · rw [pow_zero]; exact isCoprime_one_right
      · refine IsCoprime.pow_right ?_
        rw [show (1 : ℚ[X]) + X = X - C (-1) by simp; ring]
        apply isCoprime_of_eval
        obtain ⟨K, hK, hl⟩ := h3 he.ne'
        have a1 := hl.mul ((((1 : ℚ[X]) + X ^ 2) ^ d).continuous_aeval.tendsto (-1 : ℝ) |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-1))))
        have a2 := (((X - C 1) ^ 2 * V).continuous_aeval.tendsto (-1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-1)))
        have a3 := tendsto_nhds_unique (a1.congr' (by
          filter_upwards [near_neg_one] with q hq
          rw [← hval' q hq.2.ne (sq_ne_one (near_abs hq).2)]
          simp only [map_add, map_pow, aeval_X, map_one]; ring)) a2
        have a4 := aeval_rat ((X - C 1) ^ 2 * V) (-1)
        rw [Rat.cast_neg, Rat.cast_one] at a4
        rw [a4] at a3
        intro h
        rw [h, Rat.cast_zero] at a3
        refine mul_ne_zero hK ?_ a3
        simp only [map_add, map_pow, aeval_X, map_one]; positivity

end ZeroWaves
