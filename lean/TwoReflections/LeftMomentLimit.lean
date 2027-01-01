/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the moments see one wave each.

If the values have the expansion of `sol_expand`, the moment with the sign `s` grows like `N^(1 - κ - s x)`, and its coefficient is the one of the wave
`N^(-s x)`, because the alternating sum of the binomial coefficients is zero.
-/
import TwoReflections.LeftSolWave

namespace TwoReflections.Left

open Finset Complex Filter Topology

variable {S : ℕ} {m dn κ : ℤ} {g : Fun}

/-- The moment as a sum over the diagonals. -/
lemma moment_diag (s : ℂ) (k : ℤ) (h : ∀ i, ¬|2 * i - (2 * k + S % 2)| ≤ S → g i k = 0) :
    moment s g k = ∑ j ∈ range (S + 1), s ^ (2 * k + j - (S / 2 : ℕ)) * (2 * ((k + j - (S / 2 : ℕ) : ℤ) : ℂ) + 1) * g (k + j - (S / 2 : ℕ)) k := by
  have inj : Function.Injective fun j : ℕ => k + j - (S / 2 : ℕ) := fun a b hab => by simp only at hab; omega
  rw [moment, finsum_eq_sum_of_support_subset (s := (range (S + 1)).image fun j : ℕ => k + j - (S / 2 : ℕ)), sum_image fun a _ b _ hab => inj hab]
  · refine sum_congr rfl fun j _ => ?_
    rw [show k + j - (S / 2 : ℕ) + k = 2 * k + j - (S / 2 : ℕ) by ring]
  · intro i hi
    rw [Function.mem_support] at hi
    have h1 : |2 * i - (2 * k + S % 2)| ≤ S := by
      by_contra h2
      exact right_ne_zero_of_mul hi (h i h2)
    have h2 := abs_le.1 h1
    rw [coe_image, Set.mem_image]
    refine ⟨(i - k + (S / 2 : ℕ)).toNat, ?_, ?_⟩
    · rw [mem_coe, mem_range]; push_cast at h2 ⊢; omega
    · push_cast at h2 ⊢; omega

/-- Two sequences with the ratio one have powers with the ratio one. -/
lemma pow_ratio {a b : ℕ → ℝ} (ha : ∀ᶠ k in atTop, 0 < a k) (hb : ∀ᶠ k in atTop, 0 < b k) (h : Tendsto (fun k => a k / b k) atTop (𝓝 1)) (c : ℂ) :
    Tendsto (fun k => (a k : ℂ) ^ c * (b k : ℂ) ^ (-c)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => ((a k / b k : ℝ) : ℂ) ^ c) atTop (𝓝 1) := by
    have h2 : ContinuousAt (fun z : ℂ => z ^ c) 1 := continuousAt_cpow_const (by simp)
    have h3 : Tendsto (fun k => ((a k / b k : ℝ) : ℂ)) atTop (𝓝 1) := by
      have := (Complex.continuous_ofReal.tendsto 1).comp h
      rw [ofReal_one] at this
      exact this
    have := h2.tendsto.comp h3
    rw [one_cpow] at this
    exact this
  refine h1.congr' ?_
  filter_upwards [ha, hb] with k p q
  rw [ofReal_div, div_eq_mul_inv, ← ofReal_inv, mul_cpow_ofReal_nonneg p.le (inv_nonneg.2 q.le), ofReal_inv, inv_cpow, cpow_neg]
  rw [arg_ofReal_of_nonneg q.le]; exact Real.pi_pos.ne

/-- A shifted sequence. -/
lemma shift_ratio (a : ℝ) : Tendsto (fun k : ℕ => ((k : ℝ) + a) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => 1 + (a - 1) * (1 / ((k : ℝ) + 1))) atTop (𝓝 (1 + (a - 1) * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_add _
  rw [mul_zero, add_zero] at h
  refine h.congr fun k => ?_
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

lemma shift_pos (a : ℝ) : ∀ᶠ k : ℕ in atTop, 0 < (k : ℝ) + a := by
  filter_upwards [eventually_gt_atTop ⌈-a⌉₊] with k hk
  have := (Nat.le_ceil (-a)).trans_lt (by exact_mod_cast hk : ((⌈-a⌉₊ : ℕ) : ℝ) < k)
  linarith

/-- The coefficients of the two waves, by the sign. -/
noncomputable def pick (v v' s : ℂ) : ℂ := (1 + s) / 2 * v + (1 - s) / 2 * v'

lemma pick_eq {s x v v' : ℂ} (hs : s = 1 ∨ s = -1) (j : ℕ) (N : ℂ) :
    s ^ j * (v * N ^ (-x) + (-1) ^ j * v' * N ^ x) = pick v v' s * N ^ (-(s * x)) + (-1) ^ j * pick v v' (-s) * N ^ (s * x) := by
  have e : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  rcases hs with rfl | rfl
  · simp only [pick, one_mul, one_pow]; ring
  · simp only [pick, neg_mul, one_mul, neg_neg]
    linear_combination v' * N ^ x * e

variable {x : ℂ}

/-- One term of the moment. -/
lemma term_limit {s v v' : ℂ} {p B : ℝ} {t₀ : ℕ} (hs : s = 1 ∨ s = -1) (hE : ∀ t, t₀ ≤ t → ∀ j ≤ S,
      ‖qv S κ g t j - (v * (nu S t : ℂ) ^ (-(p * I)) + (-1) ^ j * v' * (nu S t : ℂ) ^ (p * I))‖ ≤ B / ((nu S t) ^ (3 / 4 : ℝ))) (j : ℕ) (hj : j ≤ S) :
    Tendsto (fun k : ℕ => s ^ j * (2 * (((k : ℤ) + j - (S / 2 : ℕ) : ℤ) : ℂ) + 1) * g ((k : ℤ) + j - (S / 2 : ℕ)) k * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (κ - 1 + s * (p * I)) -
      2 * S.choose j * (pick v v' s + (-1) ^ j * pick v v' (-s) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (2 * (s * (p * I))))) atTop (𝓝 0) := by
  set h : ℕ := S / 2 with hh
  set x : ℂ := p * I with hx
  have sx : ∃ q : ℝ, s * x = q * I := by
    rcases hs with rfl | rfl
    · exact ⟨p, by rw [one_mul]⟩
    · exact ⟨-p, by push_cast; ring⟩
  obtain ⟨q, hq⟩ := sx
  -- the time of the site
  let T : ℕ → ℕ := fun k => k - h + j / 2
  let ν : ℕ → ℝ := fun k => (k : ℝ) + (-(h : ℝ) + (j / 2 : ℕ) + S + 2)
  let n : ℕ → ℝ := fun k => (k : ℝ) + ((j : ℝ) - h + ((S % 2 : ℕ) : ℝ) / 2 + 1) / 2
  have hν : ∀ k, h ≤ k → nu S (T k) = ν k := fun k hk => by
    simp only [nu, T, ν]; push_cast [Nat.cast_sub hk]; ring
  have site : ∀ k, h ≤ k → si (T k) j = (k : ℤ) + j - (h : ℕ) ∧ sk S (T k) j = k := fun k hk => by
    simp only [si, sk, T]; push_cast [Nat.cast_sub hk]; omega
  have hn : ∀ k : ℕ, rowN S ((k : ℤ) + j - (h : ℕ)) k = n k := fun k => by simp only [rowN, n]; push_cast; ring
  have v1 := shift_ratio (-(h : ℝ) + (j / 2 : ℕ) + S + 2)
  have v2 := shift_pos (-(h : ℝ) + (j / 2 : ℕ) + S + 2)
  have v3 := shift_pos 1
  have a1 : Tendsto (fun k : ℕ => (n k : ℂ) ^ (-κ : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-(-κ : ℂ))) atTop (𝓝 1) := pow_ratio (shift_pos _) v3 (shift_ratio _) _
  have a2 : Tendsto (fun k : ℕ => (2 * (((k : ℤ) + j - (h : ℕ) : ℤ) : ℂ) + 1) / (((k : ℝ) + 1 : ℝ) : ℂ)) atTop (𝓝 2) := by
    have := (Complex.continuous_ofReal.tendsto _).comp ((shift_ratio ((j : ℝ) - h + 1 / 2)).const_mul 2)
    rw [mul_one] at this
    refine this.congr fun k => ?_
    simp only [Function.comp]
    push_cast; ring
  have A := a2.mul a1
  rw [mul_one] at A
  -- the value
  have b1 := pow_ratio v2 v3 v1 (-(s * x))
  have b2 := pow_ratio v2 v3 v1 (s * x)
  have M1 : ∀ (c : ℝ) (k : ℕ), ‖(((k : ℝ) + 1 : ℝ) : ℂ) ^ (c * I)‖ = 1 := fun c k => Waves.norm_wave (by positivity) c
  have small : Tendsto (fun k => s ^ j * qv S κ g (T k) j * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (s * x) -
      (pick v v' s + (-1) ^ j * pick v v' (-s) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (2 * (s * x)))) atTop (𝓝 0) := by
    have e1 : Tendsto (fun k => s ^ j * (qv S κ g (T k) j - (v * (nu S (T k) : ℂ) ^ (-x) + (-1) ^ j * v' * (nu S (T k) : ℂ) ^ x)) *
        (((k : ℝ) + 1 : ℝ) : ℂ) ^ (s * x)) atTop (𝓝 0) := by
      have hr : Tendsto (fun k => B / ((ν k) ^ (3 / 4 : ℝ))) atTop (𝓝 0) := by
        have : Tendsto ν atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        exact (Waves.root_tendsto.comp this).const_div_atTop _
      refine squeeze_zero_norm' ?_ hr
      filter_upwards [eventually_ge_atTop (h + t₀)] with k hk
      have := hE (T k) (by simp only [T]; omega) j hj
      have ns : ‖s ^ j‖ = 1 := by rcases hs with rfl | rfl <;> simp
      rw [norm_mul, norm_mul, ns, one_mul, hq, M1, mul_one, ← hν k (by omega)]
      exact this
    have e2 : Tendsto (fun k => pick v v' s * ((ν k : ℂ) ^ (-(s * x)) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-(-(s * x))) - 1)) atTop (𝓝 0) := by
      have := (b1.sub_const 1).const_mul (pick v v' s)
      rwa [sub_self, mul_zero] at this
    have e3 : Tendsto (fun k => (-1) ^ j * pick v v' (-s) * (((ν k : ℂ) ^ (s * x) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-(s * x)) - 1) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (2 * (s * x))))
        atTop (𝓝 0) := by
      have h1 := b2.sub_const 1
      rw [sub_self] at h1
      have h2 : Tendsto (fun k : ℕ => ((ν k : ℂ) ^ (s * x) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-(s * x)) - 1) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (2 * (s * x))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h1)
        rw [norm_mul, hq, show 2 * (q * I) = ((2 * q : ℝ) : ℂ) * I by push_cast; ring, M1, mul_one]
      have := h2.const_mul ((-1) ^ j * pick v v' (-s))
      rwa [mul_zero] at this
    have := (e1.add e2).add e3
    rw [add_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop h] with k hk
    rw [hν k hk]
    have hne : (((k : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (k : ℝ) + 1 ≠ 0)
    have P := pick_eq (x := x) (v := v) (v' := v') hs j (ν k : ℂ)
    have q1 : (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-(s * x)) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (2 * (s * x)) = (((k : ℝ) + 1 : ℝ) : ℂ) ^ (s * x) := by
      rw [← cpow_add _ _ hne]; congr 1; ring
    rw [neg_neg]
    linear_combination -(((k : ℝ) + 1 : ℝ) : ℂ) ^ (s * x) * P + (-1) ^ j * pick v v' (-s) * (ν k : ℂ) ^ (s * x) * q1
  -- the bounded part
  have bd : Tendsto (fun k : ℕ => ((2 * (((k : ℤ) + j - (h : ℕ) : ℤ) : ℂ) + 1) / (((k : ℝ) + 1 : ℝ) : ℂ) * ((n k : ℂ) ^ (-κ : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-(-κ : ℂ))) - 2) *
      (pick v v' s + (-1) ^ j * pick v v' (-s) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (2 * (s * x)))) atTop (𝓝 0) := by
    have h1 := A.sub_const 2
    rw [sub_self] at h1
    have h2 := (tendsto_zero_iff_norm_tendsto_zero.1 h1).mul_const (‖pick v v' s‖ + ‖pick v v' (-s)‖)
    rw [zero_mul] at h2
    refine squeeze_zero_norm (fun k => ?_) h2
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hq, show 2 * (q * I) = ((2 * q : ℝ) : ℂ) * I by push_cast; ring, M1, mul_one]
  have F := ((A.mul small).add bd).const_mul (S.choose j : ℂ)
  rw [mul_zero, add_zero, mul_zero] at F
  refine F.congr' ?_
  filter_upwards [eventually_ge_atTop h, shift_pos (((j : ℝ) - h + ((S % 2 : ℕ) : ℝ) / 2 + 1) / 2)] with k hk hnk
  obtain ⟨s1, s2⟩ := site k hk
  have hne : (((k : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (k : ℝ) + 1 ≠ 0)
  have hn0 : (n k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (show n k ≠ 0 from hnk.ne')
  have hc : ((S.choose j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have eq : (S.choose j : ℂ) * qv S κ g (T k) j = (n k : ℂ) ^ κ * g ((k : ℤ) + j - (h : ℕ)) k := by
    rw [qv, s1, s2, hn, ofReal_natCast]; field_simp
  have en : (n k : ℂ) ^ (-κ : ℂ) * (n k : ℂ) ^ κ = 1 := by
    rw [cpow_neg, cpow_intCast]; exact inv_mul_cancel₀ (zpow_ne_zero _ hn0)
  have em : (((k : ℝ) + 1 : ℝ) : ℂ) ^ (κ - 1 + s * x) = (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-(-κ : ℂ)) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (s * x) / (((k : ℝ) + 1 : ℝ) : ℂ) := by
    have := cpow_add (κ - 1 + s * x) 1 hne
    rw [cpow_one] at this
    rw [← cpow_add _ _ hne, eq_div_iff hne, ← this]
    congr 1; ring
  rw [em]
  linear_combination (2 * (((k : ℤ) + j - (h : ℕ) : ℤ) : ℂ) + 1) / (((k : ℝ) + 1 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-(-κ : ℂ)) * s ^ j *
    (((k : ℝ) + 1 : ℝ) : ℂ) ^ (s * x) * ((n k : ℂ) ^ (-κ : ℂ) * eq + g ((k : ℤ) + j - (h : ℕ)) k * en)

/-- **The moment with the sign `s` sees the wave `N^(-s x)`.** -/
theorem moment_limit (hS : 0 < S) {s v v' : ℂ} {p B : ℝ} {t₀ : ℕ} (hs : s = 1 ∨ s = -1) (hg : ∀ (i : ℤ) (k : ℤ), ¬|2 * i - (2 * k + S % 2)| ≤ S → g i k = 0)
    (hE : ∀ t, t₀ ≤ t → ∀ j ≤ S,
      ‖qv S κ g t j - (v * (nu S t : ℂ) ^ (-(p * I)) + (-1) ^ j * v' * (nu S t : ℂ) ^ (p * I))‖ ≤ B / ((nu S t) ^ (3 / 4 : ℝ))) :
    Tendsto (fun k : ℕ => moment s g k * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (κ - 1 + s * (p * I))) atTop (𝓝 (s ^ (S / 2) * 2 ^ (S + 1) * pick v v' s)) := by
  have h := tendsto_finset_sum (range (S + 1)) fun j hj => term_limit hs hE j (Nat.lt_succ_iff.1 (mem_range.1 hj))
  rw [sum_const_zero] at h
  have h2 := (h.const_mul (s ^ (S / 2))).add_const (s ^ (S / 2) * 2 ^ (S + 1) * pick v v' s)
  rw [mul_zero, zero_add] at h2
  refine h2.congr fun k => ?_
  have s1 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have s0 : s ≠ 0 := fun h => by simp [h] at s1
  have c1 : ∑ j ∈ range (S + 1), (S.choose j : ℂ) = 2 ^ S := by exact_mod_cast Nat.sum_range_choose S
  have c2 : ∑ j ∈ range (S + 1), (-1 : ℂ) ^ j * S.choose j = 0 := by
    have := Int.alternating_sum_range_choose_of_ne hS.ne'
    exact_mod_cast this
  rw [moment_diag s k (fun i => hg i k), sum_mul, sum_sub_distrib, mul_sub]
  have e1 : ∑ j ∈ range (S + 1), 2 * (S.choose j : ℂ) * (pick v v' s + (-1) ^ j * pick v v' (-s) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (2 * (s * (p * I)))) =
      2 * pick v v' s * 2 ^ S := by
    have : ∀ j ∈ range (S + 1), 2 * (S.choose j : ℂ) * (pick v v' s + (-1) ^ j * pick v v' (-s) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (2 * (s * (p * I)))) =
      2 * pick v v' s * S.choose j + 2 * pick v v' (-s) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (2 * (s * (p * I))) * ((-1) ^ j * S.choose j) := fun j _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, c1, c2]; ring
  rw [e1, mul_sum]
  have e2 : ∀ j : ℕ, s ^ (2 * (k : ℤ) + j - (S / 2 : ℕ)) = s ^ (S / 2) * s ^ j := fun j => by
    rw [zpow_sub₀ s0, zpow_add₀ s0, zpow_mul, show s ^ (2 : ℤ) = 1 by rw [zpow_two]; exact s1, one_zpow, one_mul, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm,
      ← inv_pow, inv_eq_of_mul_eq_one_left s1]
  have e3 : ∀ j ∈ range (S + 1), s ^ (2 * (k : ℤ) + j - (S / 2 : ℕ)) * (2 * (((k : ℤ) + j - (S / 2 : ℕ) : ℤ) : ℂ) + 1) * g ((k : ℤ) + j - (S / 2 : ℕ)) k * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (κ - 1 + s * (p * I)) =
    s ^ (S / 2) * (s ^ j * (2 * (((k : ℤ) + j - (S / 2 : ℕ) : ℤ) : ℂ) + 1) * g ((k : ℤ) + j - (S / 2 : ℕ)) k * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (κ - 1 + s * (p * I))) := fun j _ => by rw [e2 j]; ring
  rw [sum_congr rfl e3]
  ring

end TwoReflections.Left
