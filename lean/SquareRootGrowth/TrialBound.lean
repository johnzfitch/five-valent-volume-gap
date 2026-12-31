/-
"Square-root growth on the half-step family", Section 3: bounds for a cell up to the walls. With
`b = s_{i+1}` and `m = min(t_{l+1}, π - t_l)` the diagonal is at most of order `b m`, and the corners of the cell are
small enough for the inverse square in the horizontal links.
-/
import SquareRootGrowth.TrialArray

namespace SquareRootGrowth.Trial

open UniformGap

/-- The distance of a cell from the two angular walls. -/
noncomputable def mm (K l : ℕ) : ℝ := min (mt K (l + 1)) (Real.pi - mt K l)

lemma one_sub_cos_le (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

lemma sinh_le_mul_exp (b : ℝ) : Real.sinh b ≤ b * Real.exp b := by
  have h1 : Real.exp (-b) = Real.exp b * Real.exp (-(2 * b)) := by rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (-(2 * b))
  have h3 := Real.exp_pos b
  rw [Real.sinh_eq, h1]
  nlinarith

section
variable {K i l : ℕ} {s₀ X : ℝ} (hK : 1 ≤ K) (hl : l < K) (hi : ms K i < s₀) (hX : X = Real.cosh s₀ + 2)
include hK

include hl in
lemma mm_pos : 0 < mm K l := by
  have h1 := mt_lt hK hl
  exact lt_min (lt_of_le_of_lt (mt_mem K l).1 h1) (by linarith [(mt_mem K (l + 1)).2])

omit hK in
lemma mm_le : mm K l ≤ mt K (l + 1) := min_le_left _ _

lemma b_pos : 0 < ms K (i + 1) := lt_of_le_of_lt (ms_nonneg K i) (ms_lt hK i)

omit hK in
include hX in
lemma X3 : 3 ≤ X := by rw [hX]; linarith [Real.one_le_cosh s₀]

include hi hX

lemma cosh_b : Real.cosh (ms K (i + 1)) ≤ X := by
  have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 := cosh_step K i
  have h3 : Real.cosh (ms K i) ≤ Real.cosh s₀ := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (ms_nonneg K i)]; exact hi.le.trans (le_abs_self _)
  have h4 : 2 / (K : ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  linarith

lemma b_le : ms K (i + 1) ≤ X := by
  have h1 := Real.self_le_sinh_iff.2 (ms_nonneg K (i + 1))
  linarith [cosh_b hK hi hX, Real.sinh_lt_cosh (ms K (i + 1))]

lemma i_le : ((i : ℝ) + 1) ≤ K * X / 2 := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h := cosh_b hK hi hX
  rw [cosh_ms] at h
  have h2 : 2 * ((i : ℝ) + 1) / K ≤ X := by push_cast at h; linarith
  rw [div_le_iff₀ h1] at h2; linarith

lemma sinh_b : Real.sinh (ms K (i + 1)) ≤ 2 * X * ms K (i + 1) := by
  have h1 := sinh_le_mul_exp (ms K (i + 1))
  have h2 : Real.exp (ms K (i + 1)) ≤ 2 * X := by
    have := cosh_b hK hi hX
    rw [Real.cosh_eq] at this
    linarith [Real.exp_pos (-ms K (i + 1))]
  have h3 := b_pos hK (i := i)
  nlinarith

include hl

/-- The product that controls the diagonal and the density of the area. -/
lemma prod_le : Real.sinh (ms K (i + 1)) ^ 2 * ((1 + Real.cos (mt K l)) * (1 - Real.cos (mt K (l + 1)))) ≤
    (X * Real.pi * (ms K (i + 1) * mm K l)) ^ 2 := by
  have h1 := sinh_b hK hi hX
  have h0 : 0 ≤ Real.sinh (ms K (i + 1)) := Real.sinh_nonneg_iff.2 (ms_nonneg K _)
  have h2 := one_sub_cos_le (mt K (l + 1))
  have h3 := one_sub_cos_le (Real.pi - mt K l)
  rw [Real.cos_pi_sub, sub_neg_eq_add] at h3
  have hm := mm_pos hK hl
  obtain ⟨a1, a2⟩ := mt_mem K l
  obtain ⟨b1, b2⟩ := mt_mem K (l + 1)
  have hpq : mt K (l + 1) * (Real.pi - mt K l) ≤ mm K l * Real.pi := by
    unfold mm
    rcases le_total (mt K (l + 1)) (Real.pi - mt K l) with h | h
    · rw [min_eq_left h]; gcongr; linarith
    · rw [min_eq_right h, mul_comm]; gcongr
  have h4 : 0 ≤ mt K (l + 1) * (Real.pi - mt K l) := mul_nonneg b1 (by linarith)
  have h5 : (1 + Real.cos (mt K l)) * (1 - Real.cos (mt K (l + 1))) ≤ (mm K l * Real.pi) ^ 2 / 4 := by
    calc _ ≤ (Real.pi - mt K l) ^ 2 / 2 * (mt K (l + 1) ^ 2 / 2) :=
          mul_le_mul h3 h2 (by linarith [Real.cos_le_one (mt K (l + 1))]) (by positivity)
      _ = (mt K (l + 1) * (Real.pi - mt K l)) ^ 2 / 4 := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ (2 * X * ms K (i + 1)) ^ 2 * ((mm K l * Real.pi) ^ 2 / 4) := by
        refine mul_le_mul (pow_le_pow_left₀ h0 h1 2) h5 ?_ (sq_nonneg _)
        exact mul_nonneg (by linarith [Real.neg_one_le_cos (mt K l)]) (by linarith [Real.cos_le_one (mt K (l + 1))])
    _ = _ := by ring

omit hi in
lemma bm_nonneg : 0 ≤ X * Real.pi * (ms K (i + 1) * mm K l) := by
  have := X3 hX; have := Real.pi_pos; have := (mm_pos hK hl).le; have := ms_nonneg K (i + 1)
  positivity

lemma Dc_up : Dc K i l / (K : ℝ) ^ 2 ≤ X * Real.pi * (ms K (i + 1) * mm K l) := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  rw [div_le_iff₀ (by positivity)]
  refine (Dc_bounds hl).2.trans (Real.sqrt_le_iff.2 ⟨mul_nonneg (bm_nonneg hK hl hX) (by positivity), ?_⟩)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prod_le hK hl hi hX) (by positivity))
  rw [Real.sinh_sq, cosh_ms, cos_mt hK hl.le, cos_mt hK hl]
  have e : ((1 + 2 * ((i + 1 : ℕ) : ℝ) / K) ^ 2 - 1) *
      ((1 + (1 - 2 * (l : ℝ) / K)) * (1 - (1 - 2 * ((l + 1 : ℕ) : ℝ) / K))) * ((K : ℝ) ^ 2) ^ 2 =
      (2 * i + 2) * (2 * i + 2 * K + 2) * (2 * K - 2 * l) * (2 * l + 2) := by
    push_cast; field_simp; ring
  rw [e]
  have h3 : (0 : ℝ) ≤ 2 * K - 2 * l := by linarith
  gcongr <;> norm_num

variable {s t : ℝ} (hs : 0 < s) (hsb : s ≤ ms K (i + 1)) (h0 : 0 < t) (hpi : t < Real.pi) (ht : mt K l ≤ t)
  (htb : t ≤ mt K (l + 1))
include hs hsb h0 hpi ht htb

omit hi hX hK hl in
lemma dens_sq : (Real.sinh s * Real.sin t) ^ 2 ≤
    Real.sinh (ms K (i + 1)) ^ 2 * ((1 + Real.cos (mt K l)) * (1 - Real.cos (mt K (l + 1)))) := by
  have h1 : Real.cos t ≤ Real.cos (mt K l) := Real.cos_le_cos_of_nonneg_of_le_pi (mt_mem K l).1 hpi.le ht
  have h2 : Real.cos (mt K (l + 1)) ≤ Real.cos t := Real.cos_le_cos_of_nonneg_of_le_pi h0.le (mt_mem K (l + 1)).2 htb
  have h3 := Real.sinh_le_sinh.2 hsb
  have h4 := Real.sinh_nonneg_iff.2 hs.le
  rw [mul_pow, Real.sin_sq, show 1 - Real.cos t ^ 2 = (1 + Real.cos t) * (1 - Real.cos t) by ring]
  have h5 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  have h6 : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  gcongr
  linarith

lemma dens_up : Real.sinh s * Real.sin t ≤ X * Real.pi * (ms K (i + 1) * mm K l) :=
  le_of_sq_le_sq ((dens_sq hs hsb h0 hpi ht htb).trans (prod_le hK hl hi hX)) (bm_nonneg hK hl hX)

omit hi hX in
lemma dens_le_Dn : Real.sinh s * Real.sin t ≤ 3 * (Dn K (i + 1) (l + 1) / (K : ℝ) ^ 2) := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hr : 0 ≤ rn K (i + 1) (l + 1) := Real.sqrt_nonneg _
  have hD := (Dn_bounds (K := K) (i := i + 1) (l := l + 1) (by omega) (by omega) hl).1
  have h3 : Real.sinh s * Real.sin t ≤ 3 / 2 * rn K (i + 1) (l + 1) / (K : ℝ) ^ 2 := by
    refine le_of_sq_le_sq ((dens_sq hs hsb h0 hpi ht htb).trans ?_) (by positivity)
    rw [Real.sinh_sq, cosh_ms, cos_mt hK hl.le, cos_mt hK hl, div_pow, le_div_iff₀ (by positivity), mul_pow]
    unfold rn
    have h4 : (0 : ℝ) ≤ 2 * K - 2 * l - 1 := by linarith
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    push_cast
    rw [show (2 * K - 2 * ((l : ℝ) + 1) + 1) = 2 * K - 2 * l - 1 by ring, Real.sq_sqrt (by positivity)]
    have e : ((1 + 2 * ((i : ℝ) + 1) / K) ^ 2 - 1) *
        ((1 + (1 - 2 * (l : ℝ) / K)) * (1 - (1 - 2 * ((l : ℝ) + 1) / K))) * ((K : ℝ) ^ 2) ^ 2 =
        (2 * i + 2) * (2 * i + 2 + 2 * K) * (2 * l + 2) * (2 * K - 2 * l) := by
      field_simp; ring
    rw [e]
    have h5 : (2 * K - 2 * (l : ℝ)) ≤ 2 * (2 * K - 2 * l - 1) := by linarith
    calc _ ≤ (2 * i + 2 : ℝ) * (2 * i + 2 + 2 * K) * (2 * l + 2) * (2 * (2 * K - 2 * l - 1)) := by gcongr
      _ ≤ 9 / 4 * ((2 * i + 2 : ℝ) * (2 * i + 2 + 2 * K) * (2 * l + 2) * (2 * K - 2 * l - 1)) := by
        have : 0 ≤ (2 * i + 2 : ℝ) * (2 * i + 2 + 2 * K) * (2 * l + 2) * (2 * K - 2 * l - 1) := by positivity
        linarith
      _ = _ := by ring
  refine h3.trans ?_
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end

/-! ### The corners -/

section
variable {K i l : ℕ} (hK : 1 ≤ K) (hl : l < K)

lemma b_sq (K i : ℕ) : ms K i ^ 2 ≤ 4 * i / K := by
  have h1 : 1 + ms K i ^ 2 / 2 ≤ Real.cosh (ms K i) := by
    have h2 := Real.cosh_sq (ms K i / 2)
    have h3 := Real.cosh_two_mul (ms K i / 2)
    rw [show 2 * (ms K i / 2) = ms K i by ring] at h3
    have h4 := Real.self_le_sinh_iff.2 (show 0 ≤ ms K i / 2 by linarith [ms_nonneg K i])
    have h5 := pow_le_pow_left₀ (show 0 ≤ ms K i / 2 by linarith [ms_nonneg K i]) h4 2
    nlinarith
  rw [cosh_ms] at h1
  have e : 4 * (i : ℝ) / K = 2 * (2 * i / K) := by ring
  rw [e]; linarith

include hK

lemma p_sq {l : ℕ} (hl : l ≤ K) : mt K l ^ 2 ≤ Real.pi ^ 2 * l / K := by
  have hp := Real.pi_pos
  obtain ⟨a1, a2⟩ := mt_mem K l
  have h2 : Real.cos (mt K l) = 1 - 2 * Real.sin (mt K l / 2) ^ 2 := by
    have h3 := Real.cos_two_mul (mt K l / 2)
    rw [show 2 * (mt K l / 2) = mt K l by ring] at h3
    rw [h3, Real.cos_sq']; ring
  have h4 := Real.mul_le_sin (show 0 ≤ mt K l / 2 by linarith) (by linarith)
  have h5 := pow_le_pow_left₀ (by positivity) h4 2
  rw [cos_mt hK hl] at h2
  have h6 : Real.sin (mt K l / 2) ^ 2 = l / K := by
    have : 2 * (l : ℝ) / K = 2 * (l / K) := by ring
    linarith
  rw [h6] at h5
  have e : mt K l ^ 2 = Real.pi ^ 2 * (2 / Real.pi * (mt K l / 2)) ^ 2 := by field_simp
  rw [e, mul_div_assoc]
  gcongr

include hl

lemma corner_sq : (K : ℝ) ^ 2 * ((ms K (i + 1) * mt K (l + 1)) * (ms K (i + 1) * mt K (l + 1))) ≤
    4 * Real.pi ^ 2 * ((i + 1) * (l + 1)) := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have hb := b_sq K (i + 1)
  have hp := p_sq hK hl
  calc _ = (K : ℝ) ^ 2 * (ms K (i + 1) ^ 2 * mt K (l + 1) ^ 2) := by ring
    _ ≤ (K : ℝ) ^ 2 * (4 * (i + 1 : ℕ) / K * (Real.pi ^ 2 * (l + 1 : ℕ) / K)) := by gcongr
    _ = 4 * Real.pi ^ 2 * ((i + 1) * (l + 1)) := by push_cast; field_simp

/-- The size at the far corner against the inverse square. -/
lemma corner_far : (K : ℝ) ^ 2 * ((ms K (i + 1) * mt K (l + 1)) * (ms K (i + 1) * mm K l)) ≤
    16 * Real.pi ^ 2 * ((i + l + 1 : ℕ) : ℝ) ^ 2 := by
  have hm := mm_le (K := K) (l := l)
  have h0 := (mt_mem K (l + 1)).1
  have := ms_nonneg K (i + 1)
  calc _ ≤ (K : ℝ) ^ 2 * ((ms K (i + 1) * mt K (l + 1)) * (ms K (i + 1) * mt K (l + 1))) := by gcongr
    _ ≤ 4 * Real.pi ^ 2 * ((i + 1) * (l + 1)) := corner_sq hK hl
    _ ≤ 16 * Real.pi ^ 2 * ((i + l + 1 : ℕ) : ℝ) ^ 2 := by
        have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have h3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        have : ((i : ℝ) + 1) * (l + 1) ≤ ((i + l + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
        have h4 : 0 ≤ Real.pi ^ 2 * ((i + l + 1 : ℕ) : ℝ) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg Real.pi)]

/-- The size at the near corner. -/
lemma corner_near (hi1 : 1 ≤ i) (hl1 : 1 ≤ l) :
    (K : ℝ) ^ 2 * ((ms K i * mt K l) * (ms K (i + 1) * mm K l)) ≤ 16 * Real.pi ^ 2 * ((i + l : ℕ) : ℝ) ^ 2 := by
  have hm := mm_le (K := K) (l := l)
  have h2 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have h3 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hm0 := (mm_pos hK hl).le
  have := ms_nonneg K i; have := ms_nonneg K (i + 1); have := (ms_lt hK i).le; have := (mt_lt hK hl).le
  have := (mt_mem K (l + 1)).1; have := (mt_mem K l).1
  calc _ ≤ (K : ℝ) ^ 2 * ((ms K (i + 1) * mt K (l + 1)) * (ms K (i + 1) * mt K (l + 1))) := by gcongr
    _ ≤ 4 * Real.pi ^ 2 * ((i + 1) * (l + 1)) := corner_sq hK hl
    _ ≤ 4 * Real.pi ^ 2 * ((2 * i) * (2 * l)) := by gcongr <;> linarith
    _ ≤ 16 * Real.pi ^ 2 * ((i + l : ℕ) : ℝ) ^ 2 := by
        have : (i : ℝ) * l ≤ ((i + l : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg Real.pi)]

end

end SquareRootGrowth.Trial
