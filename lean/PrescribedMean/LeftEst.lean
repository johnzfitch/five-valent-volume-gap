/-
The left end, part 8: bounds of a function `F` near the corners and their consequences for `V F`: a majorant that is a product of an integrable
function of `s` and an integrable function of `t`, the exponents can be shifted from one to the other.
-/
import PrescribedMean.LeftRange
import FreeEnd.LeftEndEstimate
import FreeEnd.LowerCorner

namespace PrescribedMean.LeftEst

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange
open FreeEnd.Lower.Corner (cn cn_nonneg gen gap kS kS_nonneg pot_corner sinh_le)

/-- Bounds for `s ≤ S`, with the constant `E`. -/
structure Est (dn : ℕ) (S E : ℝ) (F : ℝ × ℝ → ℝ) : Prop where
  nn : 0 ≤ E
  z : ∀ s ∈ Icc 0 S, F (s, 0) = 0
  hol : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 Real.pi, ∀ t' ∈ Icc 0 Real.pi, (F (s, t) - F (s, t')) ^ 2 ≤ (1 + s) * E * |t - t'|
  c0 : ∀ p ∈ box 1 1, |F p| ≤ √E * (p.1 * p.2) ^ (3 / 8 : ℝ)
  c1 : Even dn → ∀ p ∈ box 1 1, |F (p.1, Real.pi - p.2)| ≤ √E * (p.1 * p.2) ^ (3 / 8 : ℝ)

/-- The factor in `s`. -/
noncomputable def af (θ s : ℝ) : ℝ := (Ioc (0 : ℝ) 1).indicator (fun x => x ^ (-θ)) s + Real.exp (-(1 / 2) * s)

/-- The factor in `t`. -/
noncomputable def bf (θ t : ℝ) : ℝ := t ^ (-θ) + (Real.pi - t) ^ (-θ)

theorem af_pos (θ s : ℝ) : 0 < af θ s := by
  refine add_pos_of_nonneg_of_pos (indicator_nonneg (fun _ hx => Real.rpow_nonneg hx.1.le _) _) (Real.exp_pos _)

theorem af_near {θ s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : s ^ (-θ) ≤ af θ s := by
  rw [af, indicator_of_mem hs]; linarith [Real.exp_pos (-(1 / 2) * s)]

theorem af_one {θ s : ℝ} (hθ : 0 ≤ θ) (hs : s ∈ Ioc (0 : ℝ) 1) : 1 ≤ af θ s :=
  (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2 (by linarith)).trans (af_near hs)

theorem af_far (θ s : ℝ) : Real.exp (-(1 / 2) * s) ≤ af θ s :=
  le_add_of_nonneg_left (indicator_nonneg (fun _ hx => Real.rpow_nonneg hx.1.le _) _)

theorem bf_low {θ t : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (ht : t ∈ Ioo 0 Real.pi) : 1 / 4 ≤ bf θ t := by
  have h2 : (1 : ℝ) / 4 ≤ t ^ (-θ) := by
    calc (1 : ℝ) / 4 = 4 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ 4 ^ (-θ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos ht.1 (by linarith [ht.2, Real.pi_lt_four]) (by linarith)
  have h3 : 0 ≤ (Real.pi - t) ^ (-θ) := Real.rpow_nonneg (by linarith [ht.2]) _
  rw [bf]; linarith

theorem bf_pos {θ t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : 0 < bf θ t :=
  add_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (by linarith [ht.2]) _)

theorem exp_int : IntegrableOn (fun s : ℝ => Real.exp (-(1 / 2) * s)) (Ioi 0) := integrableOn_exp_mul_Ioi (by norm_num) 0

theorem af_meas (θ : ℝ) : Measurable (af θ) := by
  unfold af; exact ((measurable_id.pow_const _).indicator measurableSet_Ioc).add (by fun_prop)

theorem bf_meas (θ : ℝ) : Measurable (bf θ) := by unfold bf; fun_prop

theorem rpow_int {θ : ℝ} (h : θ < 1) (T : ℝ) (hT : 0 ≤ T) : IntegrableOn (fun s : ℝ => s ^ (-θ)) (Ioc 0 T) := by
  have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (r := -θ) (by linarith)
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at this

theorem af_int {θ : ℝ} (h : θ < 1) : IntegrableOn (af θ) (Ioi 0) := by
  refine Integrable.add ?_ exp_int
  exact ((integrable_indicator_iff measurableSet_Ioc).2 (rpow_int h 1 zero_le_one)).integrableOn

theorem bf_int {θ : ℝ} (h : θ < 1) : IntegrableOn (bf θ) (Ioo 0 Real.pi) := by
  have h1 := rpow_int h Real.pi Real.pi_pos.le
  refine (h1.mono_set Ioo_subset_Ioc_self).add ?_
  have h2 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Real.pi) (r := -θ) (by linarith)
  have h3 := (h2.comp_sub_left Real.pi).symm
  rw [sub_zero, sub_self, intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at h3
  exact h3.mono_set Ioo_subset_Ioc_self

theorem sq_add_le (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]

theorem af_sq {θ : ℝ} (h : θ < 1 / 2) : MemLp (af θ) 2 (volume.restrict (Ioi 0)) := by
  refine (memLp_two_iff_integrable_sq (af_meas θ).aestronglyMeasurable).2 ?_
  refine Integrable.mono' ((af_int (θ := 2 * θ) (by linarith)).const_mul 2 |>.add (exp_int.const_mul 2)) ((af_meas θ).pow_const 2).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), af]
  refine (sq_add_le _ _).trans ?_
  have h1 : Real.exp (-(1 / 2) * s) ^ 2 ≤ Real.exp (-(1 / 2) * s) := by
    have := Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) < s from hs] : -(1 / 2) * s ≤ 0)
    nlinarith [Real.exp_pos (-(1 / 2) * s)]
  have h2 : ((Ioc (0 : ℝ) 1).indicator (fun x => x ^ (-θ)) s) ^ 2 = (Ioc (0 : ℝ) 1).indicator (fun x => x ^ (-(2 * θ))) s := by
    by_cases hs1 : s ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hs1, indicator_of_mem hs1, ← Real.rpow_natCast, ← Real.rpow_mul hs1.1.le]; congr 1; push_cast; ring
    · rw [indicator_of_notMem hs1, indicator_of_notMem hs1]; norm_num
  simp only [Pi.add_apply]
  rw [h2, af]
  linarith [Real.exp_pos (-(1 / 2) * s)]

theorem bf_sq {θ : ℝ} (h : θ < 1 / 2) : MemLp (bf θ) 2 (volume.restrict (Ioo 0 Real.pi)) := by
  refine (memLp_two_iff_integrable_sq (bf_meas θ).aestronglyMeasurable).2 ?_
  refine Integrable.mono' ((bf_int (θ := 2 * θ) (by linarith)).const_mul 2) ((bf_meas θ).pow_const 2).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), bf]
  refine (sq_add_le _ _).trans (le_of_eq ?_)
  have e : ∀ x : ℝ, 0 < x → (x ^ (-θ)) ^ 2 = x ^ (-(2 * θ)) := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
  rw [e t ht.1, e _ (by linarith [ht.2]), bf]

theorem prod_int {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioo 0 Real.pi)) : IntegrableOn (fun p : ℝ × ℝ => f p.1 * g p.2) strip := by
  have := Integrable.mul_prod (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioo 0 Real.pi)) hf hg
  rwa [← LeftMean.strip_prod] at this

theorem cn_shift {θ x y : ℝ} (h1 : 3 / 8 ≤ θ) (h2 : θ ≤ 7 / 8) (hx : 0 < x) (hy : 0 < y) :
    cn x y * (x * y) ^ (3 / 8 : ℝ) ≤ x ^ (-θ) * y ^ (-(5 / 4 - θ)) := by
  have h := gen (a := 11 / 8) (b := 11 / 8) (θ := (11 / 8 + θ) / 2) hx hy (by linarith) (by linarith)
  have e : ∀ z : ℝ, 0 < z → z ^ (11 / 8 : ℝ) = z * z ^ (3 / 8 : ℝ) := fun z hz => by
    rw [show (11 / 8 : ℝ) = 1 + 3 / 8 by norm_num, Real.rpow_add hz, Real.rpow_one]
  rw [e x hx, e y hy, show (11 / 8 : ℝ) - 2 * ((11 / 8 + θ) / 2) = -θ by ring, show (11 / 8 : ℝ) - 4 + 2 * ((11 / 8 + θ) / 2) = -(5 / 4 - θ) by ring] at h
  refine le_trans (le_of_eq ?_) h
  rw [Real.mul_rpow hx.le hy.le, cn]; ring

theorem cn_one {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 1 ≤ y) : cn x y ≤ 1 := by
  rw [cn, div_le_one (by positivity)]
  have h1 : 1 ≤ y ^ 2 := by nlinarith
  have h2 : y ≤ y ^ 2 := by nlinarith
  nlinarith [mul_le_mul hx1 h2 (by linarith) zero_le_one, sq_nonneg x, mul_nonneg (sq_nonneg x) (sq_nonneg y), sq_nonneg (x ^ 2)]

/-- For `n = 1/2` the potential is bounded away from the first corner. -/
theorem free_bd (m : ℝ) : ∃ K, 0 ≤ K ∧ ∀ p ∈ strip, p.1 ≤ 1 → 1 ≤ p.2 → |V m (1 / 2) p| ≤ K := by
  refine ⟨Real.sinh 1 * |1 - 4 * m ^ 2| * 25, by have := Real.sinh_nonneg_iff.2 zero_le_one; positivity, fun p hp h1 h2 => ?_⟩
  have g := gap hp.1 hp.2.1 hp.2.2.le
  have g1 : 1 / 5 ≤ Real.cosh p.1 - Real.cos p.2 := by nlinarith [sq_nonneg p.1]
  have e : V m (1 / 2) p = Real.sinh p.1 * Real.sin p.2 / 2 * ((1 - 4 * m ^ 2) / (Real.cosh p.1 - Real.cos p.2) ^ 2) := by
    simp only [V, potential]; ring
  have s0 : 0 ≤ Real.sinh p.1 := Real.sinh_nonneg_iff.2 (le_of_lt hp.1)
  have s1 : Real.sinh p.1 ≤ Real.sinh 1 := Real.sinh_le_sinh.2 h1
  have s2 := Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1.le hp.2.2.le
  have s3 := Real.sin_le_one p.2
  have g2 : 1 / (Real.cosh p.1 - Real.cos p.2) ^ 2 ≤ 25 := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  rw [e, abs_mul, abs_div, abs_div, abs_two, abs_of_nonneg (by positivity : 0 ≤ Real.sinh p.1 * Real.sin p.2),
    abs_of_nonneg (sq_nonneg (Real.cosh p.1 - Real.cos p.2)), div_eq_mul_one_div |1 - 4 * m ^ 2|]
  have a1 : Real.sinh p.1 * Real.sin p.2 / 2 ≤ Real.sinh 1 := by nlinarith
  calc _ ≤ Real.sinh 1 * (|1 - 4 * m ^ 2| * 25) := by gcongr
    _ = _ := by ring

/-- **The majorant of `V F`.** -/
theorem maj (m dn : ℕ) (hd : Even dn ∨ dn = 1) : ∃ K, 0 ≤ K ∧ ∀ S E F, 1 ≤ S → Est dn S E F → ∀ θ, 3 / 8 ≤ θ → θ ≤ 7 / 8 → ∀ p ∈ strip, p.1 ≤ S →
    |V m (dn / 2) p * F p| ≤ K * √E * (af θ p.1 * bf (5 / 4 - θ) p.2) := by
  obtain ⟨C, hC, h1⟩ := FreeEnd.LeftEnd.pot_decay m (dn / 2)
  obtain ⟨K₁, hK1, h2⟩ := free_bd m
  have hk := kS_nonneg m ((dn : ℝ) / 2) 1
  set k := kS m ((dn : ℝ) / 2) 1 with hkd
  refine ⟨8 * C + 24 * k + 12 * K₁, by positivity, fun S E F hS h θ t1 t2 p hp hpS => ?_⟩
  have hs0 : 0 < p.1 := hp.1
  have ht := hp.2
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have ha := af_pos θ p.1
  have hb := bf_low (θ := 5 / 4 - θ) (by linarith) (by linarith) ht
  have hE := Real.sqrt_nonneg E
  have hF : F p ^ 2 ≤ (1 + p.1) * E * 4 := by
    have := h.hol p.1 ⟨hs0.le, hpS⟩ p.2 ⟨ht.1.le, ht.2.le⟩ 0 ⟨le_rfl, by linarith⟩
    rw [h.z p.1 ⟨hs0.le, hpS⟩, sub_zero, sub_zero, abs_of_pos ht.1] at this
    refine this.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (mul_nonneg (by linarith) h.nn))
  have hK : ∀ x, 0 ≤ x → x ≤ 8 * C + 24 * k + 12 * K₁ → ∀ y, 0 ≤ y → y ≤ √E * (af θ p.1 * bf (5 / 4 - θ) p.2) →
      x * y ≤ (8 * C + 24 * k + 12 * K₁) * √E * (af θ p.1 * bf (5 / 4 - θ) p.2) := fun x hx h3 y hy h4 => by
    rw [mul_assoc]; exact mul_le_mul h3 h4 hy (by positivity)
  rcases le_or_gt p.1 1 with hs1 | hs1
  · have a1 := af_one (θ := θ) (by linarith) ⟨hs0, hs1⟩
    have hab : 1 / 4 ≤ af θ p.1 * bf (5 / 4 - θ) p.2 := by nlinarith
    have hF3 : |F p| ≤ 3 * √E := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt h.nn]; nlinarith [h.nn]
    have hF4 : |F p| ≤ 12 * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2)) := by nlinarith
    have hy0 : 0 ≤ √E * (af θ p.1 * bf (5 / 4 - θ) p.2) := by positivity
    have hpc := pot_corner m ((dn : ℝ) / 2) hp hs1
    rw [← hkd] at hpc
    have c1 := cn_nonneg hs0 ht.1
    have c2 := cn_nonneg hs0 (by linarith [ht.2] : 0 < Real.pi - p.2)
    have near : ∀ y, 0 < y → |F p| ≤ √E * (p.1 * y) ^ (3 / 8 : ℝ) → y ^ (-(5 / 4 - θ)) ≤ bf (5 / 4 - θ) p.2 →
        cn p.1 y * |F p| ≤ √E * (af θ p.1 * bf (5 / 4 - θ) p.2) := fun y hy h5 h6 => by
      calc _ ≤ cn p.1 y * (√E * (p.1 * y) ^ (3 / 8 : ℝ)) := mul_le_mul_of_nonneg_left h5 (cn_nonneg hs0 hy)
        _ = √E * (cn p.1 y * (p.1 * y) ^ (3 / 8 : ℝ)) := by ring
        _ ≤ √E * (p.1 ^ (-θ) * y ^ (-(5 / 4 - θ))) := mul_le_mul_of_nonneg_left (cn_shift t1 t2 hs0 hy) hE
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (af_near ⟨hs0, hs1⟩) h6 (Real.rpow_nonneg hy.le _) ha.le) hE
    rcases le_or_gt p.2 1 with u1 | u1
    · have b1 := near p.2 ht.1 (h.c0 p ⟨⟨hs0, hs1⟩, ht.1, u1⟩) (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith [ht.2]) _))
      have b2 : cn p.1 (Real.pi - p.2) * |F p| ≤ 12 * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2)) :=
        (mul_le_of_le_one_left (abs_nonneg _) (cn_one hs0 hs1 (by linarith))).trans hF4
      rw [abs_mul]
      calc _ ≤ k * (cn p.1 p.2 + cn p.1 (Real.pi - p.2)) * |F p| := by gcongr
        _ = k * (cn p.1 p.2 * |F p| + cn p.1 (Real.pi - p.2) * |F p|) := by ring
        _ ≤ k * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2) + 12 * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2))) := by gcongr
        _ = 13 * k * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2)) := by ring
        _ ≤ _ := hK _ (by positivity) (by nlinarith) _ hy0 le_rfl
    rcases hd with hd | hd
    · have b1 : cn p.1 p.2 * |F p| ≤ 12 * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2)) :=
        (mul_le_of_le_one_left (abs_nonneg _) (cn_one hs0 hs1 u1.le)).trans hF4
      have b2 : cn p.1 (Real.pi - p.2) * |F p| ≤ 12 * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2)) := by
        rcases le_or_gt 1 (Real.pi - p.2) with u2 | u2
        · exact (mul_le_of_le_one_left (abs_nonneg _) (cn_one hs0 hs1 u2)).trans hF4
        · have ht2 : 0 < Real.pi - p.2 := by linarith [ht.2]
          have h5 := h.c1 hd (p.1, Real.pi - p.2) ⟨⟨hs0, hs1⟩, ht2, u2.le⟩
          simp only [sub_sub_cancel] at h5
          linarith [near _ ht2 h5 (le_add_of_nonneg_left (Real.rpow_nonneg ht.1.le _))]
      rw [abs_mul]
      calc _ ≤ k * (cn p.1 p.2 + cn p.1 (Real.pi - p.2)) * |F p| := by gcongr
        _ = k * (cn p.1 p.2 * |F p| + cn p.1 (Real.pi - p.2) * |F p|) := by ring
        _ ≤ k * (12 * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2)) + 12 * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2))) := by
          exact mul_le_mul_of_nonneg_left (add_le_add b1 b2) hk
        _ = 24 * k * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2)) := by ring
        _ ≤ _ := hK _ (by positivity) (by linarith) _ hy0 le_rfl
    · have h3 := h2 p hp hs1 u1.le
      have e : ((dn : ℕ) : ℝ) / 2 = 1 / 2 := by rw [hd]; norm_num
      rw [abs_mul, e]
      calc _ ≤ K₁ * (12 * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2))) := by gcongr
        _ = 12 * K₁ * (√E * (af θ p.1 * bf (5 / 4 - θ) p.2)) := by ring
        _ ≤ _ := hK _ (by positivity) (by nlinarith) _ hy0 le_rfl
  · have h3 := h1 p.1 hs1.le p.2 ⟨ht.1.le, ht.2.le⟩
    have e1 : Real.exp (-p.1) = Real.exp (-(1 / 2) * p.1) * Real.exp (-(1 / 2) * p.1) := by rw [← Real.exp_add]; ring_nf
    have hx := Real.exp_pos (-(1 / 2) * p.1)
    have e2 : (1 + p.1) * Real.exp (-(1 / 2) * p.1) ^ 2 ≤ 1 := by
      rw [pow_two, ← e1, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp p.1]
    have h4 : Real.exp (-(1 / 2) * p.1) * |F p| ≤ 2 * √E := by
      rw [← abs_of_pos hx, ← abs_mul]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt h.nn]
      nlinarith [h.nn, sq_nonneg (Real.exp (-(1 / 2) * p.1))]
    have h5 := af_far θ p.1
    have h6 : Real.exp (-(1 / 2) * p.1) * (1 / 4) ≤ af θ p.1 * bf (5 / 4 - θ) p.2 := mul_le_mul h5 hb (by norm_num) ha.le
    rw [abs_mul]
    calc _ ≤ C * Real.exp (-p.1) * |F p| := by gcongr
      _ = C * Real.exp (-(1 / 2) * p.1) * (Real.exp (-(1 / 2) * p.1) * |F p|) := by rw [e1]; ring
      _ ≤ C * Real.exp (-(1 / 2) * p.1) * (2 * √E) := by gcongr
      _ = 8 * C * (√E * (Real.exp (-(1 / 2) * p.1) * (1 / 4))) := by ring
      _ ≤ _ := hK _ (by positivity) (by nlinarith) _ (by positivity) (by gcongr)

end PrescribedMean.LeftEst
