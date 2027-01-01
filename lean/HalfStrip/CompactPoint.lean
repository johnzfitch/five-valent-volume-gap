/-
Compactness of the finite operators in the half-strip, part 6: the bounds of part 5 at the points of the strip, and the integrable
function that dominates the error of the links.
-/
import HalfStrip.CompactBound

namespace HalfStrip

open MeasureTheory Set VolumeGap UniformGap SquareRootGrowth SquareRootGrowth.Diam

/-- The bound of the multiplier of the input. -/
noncomputable def rh (p : ℝ × ℝ) : ℝ := 1 + 4 / (Real.cosh p.1 - Real.cos p.2) + 4 / (Real.cosh p.1 + Real.cos p.2)
/-- The dominating function. -/
noncomputable def gg (p : ℝ × ℝ) : ℝ :=
  1 + (4 / (Real.cosh p.1 - Real.cos p.2)) ^ (7 / 8 : ℝ) + (4 / (Real.cosh p.1 + Real.cos p.2)) ^ (7 / 8 : ℝ)

lemma corner_pos {p : ℝ × ℝ} (hp : p ∈ strip) :
    0 < Real.cosh p.1 - Real.cos p.2 ∧ 0 < Real.cosh p.1 + Real.cos p.2 := by
  have h1 : 1 < Real.cosh p.1 := Real.one_lt_cosh.2 hp.1.ne'
  have := Real.cos_le_one p.2; have := Real.neg_one_le_cos p.2
  constructor <;> linarith

lemma iS_lt_add (S : ℕ) (s : ℝ) : kp S * (Real.cosh s - 1) / 2 < iS S s + 1 := Nat.lt_floor_add_one _
lemma iS_le (S : ℕ) (s : ℝ) : (iS S s : ℝ) ≤ kp S * (Real.cosh s - 1) / 2 := Nat.floor_le (by
  have := kp_pos S; have := Real.one_le_cosh s
  have : 0 ≤ Real.cosh s - 1 := by linarith
  positivity)
lemma iT_lt_add (S : ℕ) (t : ℝ) : MM S * (1 - Real.cos t) / 2 < iT S t + 1 := Nat.lt_floor_add_one _
lemma iT_le (S : ℕ) (t : ℝ) : (iT S t : ℝ) ≤ MM S * (1 - Real.cos t) / 2 := Nat.floor_le (by
  have := Real.cos_le_one t
  have : 0 ≤ 1 - Real.cos t := by linarith
  positivity)

/-- The two labels at a point. -/
lemma label_point (S : ℕ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    kp S / (1 + ((iS S p.1 + iT S p.2 : ℕ) : ℝ)) ≤ 4 / (Real.cosh p.1 - Real.cos p.2) ∧
      kp S / (1 + ((iS S p.1 + (MM S - 1 - iT S p.2) : ℕ) : ℝ)) ≤ 4 / (Real.cosh p.1 + Real.cos p.2) := by
  obtain ⟨h1, h2⟩ := corner_pos hp
  have hl := iT_lt S hp.2.1 hp.2.2
  have hκ := kp_pos S
  have hM := kp_le_MM S
  have a1 := iS_lt_add S p.1
  have a2 := iT_lt_add S p.2
  have a3 := iT_le S p.2
  have c1 := Real.cos_le_one p.2
  have c2 := Real.neg_one_le_cos p.2
  have j0 : (0 : ℝ) ≤ iS S p.1 := Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ iT S p.2 := Nat.cast_nonneg _
  have b1 := mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ 1 - Real.cos p.2)
  have b2 := mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ 1 + Real.cos p.2)
  have hl' : (iT S p.2 : ℝ) + 1 ≤ MM S := by exact_mod_cast hl
  have eQ : 1 + ((iS S p.1 + (MM S - 1 - iT S p.2) : ℕ) : ℝ) = iS S p.1 + (MM S - iT S p.2) := by
    have : 1 + (iS S p.1 + (MM S - 1 - iT S p.2)) + iT S p.2 = iS S p.1 + MM S := by omega
    have : 1 + ((iS S p.1 + (MM S - 1 - iT S p.2) : ℕ) : ℝ) + iT S p.2 = iS S p.1 + MM S := by exact_mod_cast this
    linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) h1]; push_cast; linarith
  · rw [eQ, div_le_div_iff₀ (by linarith) h2]; linarith

/-- The multiplier of the input at a point. -/
lemma ps_point {C : ℝ} (hC : 0 ≤ C) {c : Spins} {I N : ℕ}
    (h : ∀ j m, |ps c I N j m| ≤
      C * (1 + kp c.S / (1 + ((j + m : ℕ) : ℝ)) + kp c.S / (1 + ((j + (MM c.S - 1 - m) : ℕ) : ℝ))))
    {p : ℝ × ℝ} (hp : p ∈ strip) : |ps c I N (iS c.S p.1) (iT c.S p.2)| ≤ C * rh p := by
  obtain ⟨h1, h2⟩ := label_point c.S hp
  exact (h _ _).trans (mul_le_mul_of_nonneg_left (by unfold rh; linarith) hC)

lemma pow_trade {x y κ P : ℝ} (hx : 0 < x) (hκ : 0 < κ) (hP : 0 < P) (hxP : x ≤ P) (h : κ / P ≤ y) :
    (x / κ) ^ (1 / 8 : ℝ) * (κ / P) ≤ y ^ (7 / 8 : ℝ) := by
  have h1 : 0 < κ / P := by positivity
  have h2 : (x / κ) ^ (1 / 8 : ℝ) ≤ (P / κ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
  calc _ ≤ (P / κ) ^ (1 / 8 : ℝ) * (κ / P) := mul_le_mul_of_nonneg_right h2 h1.le
    _ = (κ / P) ^ (7 / 8 : ℝ) := by
        rw [show P / κ = (κ / P)⁻¹ by rw [inv_div], Real.inv_rpow h1.le, ← Real.rpow_neg h1.le]
        nth_rewrite 2 [← Real.rpow_one (κ / P)]
        rw [← Real.rpow_add h1]; norm_num
    _ ≤ _ := Real.rpow_le_rpow h1.le h (by norm_num)

/-- **The dominated product** of the input and its multiplier. -/
theorem prod_point {C E R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) {c : Spins} (hc : Fit c) {w : ℕ → ℕ → ℝ} (hb : BandB c w R E) {I N : ℕ}
    (hI : (I : ℝ) ≤ R * kp c.S) (hE : 0 ≤ E)
    (h : ∀ j m, |ps c I N j m| ≤
      C * (1 + kp c.S / (1 + ((j + m : ℕ) : ℝ)) + kp c.S / (1 + ((j + (MM c.S - 1 - m) : ℕ) : ℝ))))
    {p : ℝ × ℝ} (hp : p ∈ strip) :
    |inF c.S w (iS c.S p.1) (iT c.S p.2) * ps c I N (iS c.S p.1) (iT c.S p.2)| ≤ E * C * (1 + R) * gg p := by
  obtain ⟨h1, h2⟩ := label_point c.S hp
  obtain ⟨q1, q2⟩ := corner_pos hp
  have hκ := kp_pos c.S
  have hg : 0 ≤ E * C * (1 + R) * gg p := by unfold gg; positivity
  have hl := iT_lt c.S hp.2.1 hp.2.2
  generalize iS c.S p.1 = j at *
  generalize iT c.S p.2 = m at *
  by_cases hn : (j + 1, m + 1) ∈ nds c ∧ j < I ∧ m < N
  swap
  · unfold ps; rw [ite_eq_right hn, mul_zero, abs_zero]; exact hg
  have hm1 : 2 * m + 1 ≤ c.S := by have := (mem_nds hc).1 hn.1; omega
  have hD := (Ds_ar c.S j hm1).1
  have i1 : |inF c.S w j m| ≤ |w (j + 1) (m + 1)| := by
    unfold inF
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 hD)
  have jI : ((j + 1 : ℕ) : ℝ) ≤ R * kp c.S := le_trans (by exact_mod_cast hn.2.1) hI
  have i2 := hb (j + 1) (m + 1) jI
  rw [show kap c = kp c.S from rfl] at i2
  set u := (((j + 1 : ℕ) : ℝ) / kp c.S) ^ (1 / 8 : ℝ) with hu
  have hj0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hu0 : 0 ≤ u := by positivity
  have u1 : u ≤ 1 + R := by
    have a1 : ((j + 1 : ℕ) : ℝ) / kp c.S ≤ 1 + R := by rw [div_le_iff₀ hκ]; linarith
    calc u ≤ (1 + R) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) a1 (by norm_num)
      _ ≤ (1 + R) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := Real.rpow_one _
  have u2 := pow_trade hj0 hκ (P := 1 + ((j + m : ℕ) : ℝ)) (by positivity) (by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) h1
  have u3 := pow_trade hj0 hκ (P := 1 + ((j + (MM c.S - 1 - m) : ℕ) : ℝ)) (by positivity)
    (by rw [Nat.cast_add, Nat.cast_add]; push_cast; linarith [(Nat.cast_nonneg (MM c.S - 1 - m) : (0 : ℝ) ≤ _)]) h2
  rw [← hu] at u2 u3
  set A := (4 / (Real.cosh p.1 - Real.cos p.2)) ^ (7 / 8 : ℝ) with hA
  set B := (4 / (Real.cosh p.1 + Real.cos p.2)) ^ (7 / 8 : ℝ) with hB
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  rw [abs_mul]
  calc _ ≤ (E * u) * (C * (1 + kp c.S / (1 + ((j + m : ℕ) : ℝ)) + kp c.S / (1 + ((j + (MM c.S - 1 - m) : ℕ) : ℝ)))) :=
        mul_le_mul (i1.trans i2) (h j m) (abs_nonneg _) (by positivity)
    _ = E * C * (u + u * (kp c.S / (1 + ((j + m : ℕ) : ℝ))) + u * (kp c.S / (1 + ((j + (MM c.S - 1 - m) : ℕ) : ℝ)))) := by ring
    _ ≤ E * C * ((1 + R) + A + B) := by gcongr
    _ ≤ E * C * ((1 + R) * (1 + A + B)) := by gcongr; nlinarith
    _ = _ := by unfold gg; ring

/-! ### Integrability -/

lemma cosh_ge {x : ℝ} (hx : 0 < x) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h1 : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h2 := Real.cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, Real.cosh_sq] at h2
  nlinarith

lemma pole_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyp : y ≤ Real.pi) :
    (4 / (Real.cosh x - Real.cos y)) ^ (7 / 8 : ℝ) ≤ (2 * Real.pi) ^ (7 / 8 : ℝ) * (x ^ (-(7 / 8) : ℝ) * y ^ (-(7 / 8) : ℝ)) := by
  have hp := Real.pi_pos
  have h1 : 1 + x ^ 2 / 2 ≤ Real.cosh x := cosh_ge hx
  have h2 : Real.cos y ≤ 1 - 2 / Real.pi ^ 2 * y ^ 2 := Real.cos_le_one_sub_mul_cos_sq (by rw [abs_of_pos hy]; exact hyp)
  have h3 : 2 / Real.pi * (x * y) ≤ Real.cosh x - Real.cos y := by
    have : 0 ≤ (x - 2 * y / Real.pi) ^ 2 / 2 := by positivity
    have e : (x - 2 * y / Real.pi) ^ 2 / 2 = x ^ 2 / 2 + 2 / Real.pi ^ 2 * y ^ 2 - 2 / Real.pi * (x * y) := by field_simp; ring
    linarith
  have h4 : 0 < 2 / Real.pi * (x * y) := by positivity
  have h5 : 4 / (Real.cosh x - Real.cos y) ≤ 2 * Real.pi * (x⁻¹ * y⁻¹) := by
    calc _ ≤ 4 / (2 / Real.pi * (x * y)) := by gcongr
      _ = _ := by field_simp; norm_num
  refine (Real.rpow_le_rpow (div_nonneg (by norm_num) (h4.le.trans h3)) h5 (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (x := x⁻¹) (by positivity) (by positivity), Real.inv_rpow hx.le,
    Real.inv_rpow hy.le, Real.rpow_neg hx.le, Real.rpow_neg hy.le]

/-- A bounded part of the strip. -/
def bs (T : ℝ) : Set (ℝ × ℝ) := Ioo 0 T ×ˢ Ioo 0 Real.pi

lemma meas_bs (T : ℝ) : MeasurableSet (bs T) := measurableSet_Ioo.prod measurableSet_Ioo
lemma bs_sub (T : ℝ) : bs T ⊆ strip := fun _ h => ⟨h.1.1, h.2⟩
lemma bs_vol (T : ℝ) : volume (bs T) ≠ ⊤ := by
  unfold bs; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma gg_meas : Measurable gg := by unfold gg; fun_prop
lemma rh_meas : Measurable rh := by unfold rh; fun_prop

/-- **The dominating function is integrable** on bounded strips. -/
theorem gg_int {T : ℝ} (hT : 0 ≤ T) : IntegrableOn gg (bs T) := by
  have hp := Real.pi_pos
  have r1 : ∀ {b : ℝ}, 0 ≤ b → IntegrableOn (fun x : ℝ => x ^ (-(7 / 8) : ℝ)) (Ioo 0 b) := fun {b} hb =>
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).mono_set
      Ioo_subset_Ioc_self
  have r2 : IntegrableOn (fun y : ℝ => (Real.pi - y) ^ (-(7 / 8) : ℝ)) (Ioo 0 Real.pi) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Real.pi) (r := -(7 / 8)) (by norm_num)).comp_sub_left Real.pi
    rw [sub_zero, sub_self] at h
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).1 h.symm).mono_set Ioo_subset_Ioc_self
  have r3 : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioo 0 Real.pi) →
      IntegrableOn (fun p : ℝ × ℝ => p.1 ^ (-(7 / 8) : ℝ) * f p.2) (bs T) := by
    intro f hf
    unfold bs IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (r1 hT).mul_prod hf
  have hm : Integrable (fun p : ℝ × ℝ => 1 + (2 * Real.pi) ^ (7 / 8 : ℝ) * (p.1 ^ (-(7 / 8) : ℝ) * p.2 ^ (-(7 / 8) : ℝ)) +
      (2 * Real.pi) ^ (7 / 8 : ℝ) * (p.1 ^ (-(7 / 8) : ℝ) * (Real.pi - p.2) ^ (-(7 / 8) : ℝ))) (volume.restrict (bs T)) :=
    ((integrableOn_const (bs_vol T)).add ((r3 (r1 hp.le)).const_mul _)).add ((r3 r2).const_mul _)
  refine hm.mono' gg_meas.aestronglyMeasurable ((ae_restrict_mem (meas_bs T)).mono fun p hq => ?_)
  obtain ⟨q1, q2⟩ := corner_pos (bs_sub T hq)
  have h1 := pole_le hq.1.1 hq.2.1 hq.2.2.le
  have h2 := pole_le hq.1.1 (sub_pos.2 hq.2.2) (by linarith [hq.2.1])
  rw [Real.cos_pi_sub, sub_neg_eq_add] at h2
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold gg; positivity)]
  unfold gg
  linarith

end HalfStrip
