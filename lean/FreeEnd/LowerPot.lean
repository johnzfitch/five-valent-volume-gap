/-
The lower bound of `form_limit`, part 4: the length `L = log (1 / c²)`, the bound of the potential between the two ends, Gronwall's
inequality in both directions with a variable coefficient, and integrals over the strip by slices.
-/
import FreeEnd.LowerCalc

namespace FreeEnd.Lower.Pot

open MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Lower.Calc

/-! ### The length -/

theorem sq_eq {c : ℝ} (hc : 0 < c) : c ^ 2 = Real.exp (-len c) := by
  rw [len, one_div, Real.log_inv, neg_neg, Real.exp_log (by positivity)]

theorem one_lt_len {c : ℝ} (hc : 0 < c) (h : c < Real.exp (-1)) : 1 < len c := by
  have h1 := Real.log_lt_log hc h
  rw [Real.log_exp] at h1
  rw [len, one_div, Real.log_inv, Real.log_pow]
  push_cast; linarith

theorem sq_mul_exp {c : ℝ} (hc : 0 < c) (s : ℝ) : c ^ 2 * Real.exp s = Real.exp (s - len c) := by
  rw [sq_eq hc, ← Real.exp_add]; congr 1; ring

/-! ### The potential -/

theorem abs_W_le (lam c : ℝ) {p : ℝ × ℝ} (h0 : 0 ≤ p.1) (h : c ^ 2 * Real.exp p.1 ≤ Real.exp 4) :
    |W lam c p| ≤ (|lam| + Real.exp 4) * (c ^ 2 * Real.exp p.1) := by
  have hc : 0 ≤ c ^ 2 := sq_nonneg c
  have s0 : 0 ≤ Real.sinh p.1 := Real.sinh_nonneg_iff.2 h0
  have s1 : Real.cosh p.1 ≤ Real.exp p.1 := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.2 (by linarith : -p.1 ≤ p.1)]
  have s2 : Real.sinh p.1 ≤ Real.exp p.1 := (Real.sinh_lt_cosh _).le.trans s1
  have e : W lam c p = c ^ 2 * Real.sinh p.1 * (Real.sin p.2 / 2 * (lam + c ^ 2 * Real.cosh p.1 * Real.cos p.2)) := by unfold W; ring
  have h2 : |lam + c ^ 2 * Real.cosh p.1 * Real.cos p.2| ≤ |lam| + Real.exp 4 := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc (Real.cosh_pos _).le)]
    have := mul_le_mul_of_nonneg_left s1 hc
    nlinarith [Real.abs_cos_le_one p.2, mul_nonneg hc (Real.cosh_pos p.1).le, abs_nonneg (Real.cos p.2)]
  have h3 : |Real.sin p.2 / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith [Real.abs_sin_le_one p.2]
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg hc s0), mul_comm]
  refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left s2 hc) (mul_nonneg hc s0) (by positivity)
  rw [abs_mul]
  calc _ ≤ 1 * (|lam| + Real.exp 4) := mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem abs_V0_le (m n : ℝ) {p : ℝ × ℝ} (h : 1 ≤ p.1) :
    |potential m n 0 0 p| ≤ 9 * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|) * Real.exp (-p.1) := by
  have key : ∀ X S s Y a b : ℝ, 3 / 2 ≤ X → 0 ≤ S → S ≤ X → |s| ≤ 1 → |Y| ≤ 1 →
      |S * s / 2 * (a / (X - Y) ^ 2 + b / (X + Y) ^ 2)| ≤ 9 / 2 * (|a| + |b|) / X := by
    intro X S s Y a b hX hS hSX hs hY
    obtain ⟨y1, y2⟩ := abs_le.1 hY
    have hX0 : 0 < X := by linarith
    have e : ∀ a Z : ℝ, X / 3 ≤ Z → |a / Z ^ 2| ≤ |a| * (9 / X ^ 2) := fun a Z hZ => by
      rw [abs_div, abs_of_nonneg (sq_nonneg Z), div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [inv_eq_one_div, div_le_div_iff₀ (by have : 0 < Z := by linarith
                                              positivity) (by positivity)]
      nlinarith
    have e1 : |S * s / 2| ≤ X / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hS, abs_two]
      nlinarith [abs_nonneg s]
    calc _ = |S * s / 2| * |a / (X - Y) ^ 2 + b / (X + Y) ^ 2| := abs_mul _ _
      _ ≤ X / 2 * (|a| * (9 / X ^ 2) + |b| * (9 / X ^ 2)) :=
          mul_le_mul e1 ((abs_add_le _ _).trans (add_le_add (e a _ (by linarith)) (e b _ (by linarith)))) (abs_nonneg _) (by linarith)
      _ = _ := by field_simp
  have hc1 : 3 / 2 ≤ Real.cosh p.1 := by
    have h1 : Real.cosh 1 ≤ Real.cosh p.1 := Real.cosh_le_cosh.2 (by rw [abs_one]; exact h.trans (le_abs_self _))
    rw [Real.cosh_eq] at h1
    linarith [Real.exp_one_gt_d9, Real.exp_neg_one_gt_d9]
  have h1 := key (Real.cosh p.1) (Real.sinh p.1) (Real.sin p.2) (Real.cos p.2) (1 - 4 * m ^ 2) (4 * n ^ 2 - 1) hc1
    (Real.sinh_nonneg_iff.2 (by linarith)) (Real.sinh_lt_cosh _).le (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
  have e : potential m n 0 0 p = Real.sinh p.1 * Real.sin p.2 / 2 *
      ((1 - 4 * m ^ 2) / (Real.cosh p.1 - Real.cos p.2) ^ 2 + (4 * n ^ 2 - 1) / (Real.cosh p.1 + Real.cos p.2) ^ 2) := by
    simp only [potential]; congr 1; ring
  rw [e]
  refine h1.trans ?_
  have h3 : 1 / Real.cosh p.1 ≤ 2 * Real.exp (-p.1) := by
    rw [div_le_iff₀ (Real.cosh_pos _), Real.cosh_eq]
    have : Real.exp (-p.1) * Real.exp p.1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-p.1)]
  calc _ = 9 / 2 * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|) * (1 / Real.cosh p.1) := by ring
    _ ≤ 9 / 2 * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|) * (2 * Real.exp (-p.1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem potential_eq (m n lam c : ℝ) (p : ℝ × ℝ) : potential m n lam c p = potential m n 0 0 p + W lam c p := by
  simp only [potential, W]; ring

/-- The constant in the bound of the potential. -/
noncomputable def cP (m n lam : ℝ) : ℝ := 9 * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|) + (|lam| + Real.exp 4)

theorem cP_nonneg (m n lam : ℝ) : 0 ≤ cP m n lam := by unfold cP; positivity

theorem abs_pot_le (m n lam c : ℝ) {p : ℝ × ℝ} (h1 : 1 ≤ p.1) (h : c ^ 2 * Real.exp p.1 ≤ Real.exp 4) :
    |potential m n lam c p| ≤ cP m n lam * (Real.exp (-p.1) + c ^ 2 * Real.exp p.1) := by
  rw [potential_eq]
  have a1 := abs_V0_le m n h1
  have a2 := abs_W_le lam c (by linarith) h
  refine (abs_add_le _ _).trans ?_
  have e1 := Real.exp_pos (-p.1)
  have e2 : 0 ≤ c ^ 2 * Real.exp p.1 := by positivity
  have e3 : 0 ≤ 9 * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|) := by positivity
  have e4 : 0 ≤ |lam| + Real.exp 4 := by positivity
  unfold cP
  nlinarith [mul_nonneg e3 e2, mul_nonneg e4 e1.le]

theorem continuous_pot (m n lam c : ℝ) {s : ℝ} (hs : 0 < s) : Continuous fun t => potential m n lam c (s, t) := by
  have h1 : 1 < Real.cosh s := Real.one_lt_cosh.2 hs.ne'
  unfold potential
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h2 : (Real.cosh s - Real.cos t) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [Real.cos_le_one t])
  have h3 : (Real.cosh s + Real.cos t) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [Real.neg_one_le_cos t])
  have c1 : ContinuousAt (fun t => (1 - 4 * m ^ 2) / (Real.cosh s - Real.cos t) ^ 2) t := continuousAt_const.div (by fun_prop) h2
  have c2 : ContinuousAt (fun t => (4 * n ^ 2 - 1) / (Real.cosh s + Real.cos t) ^ 2) t := continuousAt_const.div (by fun_prop) h3
  exact (by fun_prop : ContinuousAt (fun t => Real.sinh s * Real.sin t / 2) t).mul
    ((ContinuousAt.add (by fun_prop) c1).add c2)

/-! ### Gronwall -/

/-- Gronwall's inequality forwards. -/
theorem gron {z z' g K k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hz : ∀ s, HasDerivAt z (z' s) s) (hK : ∀ s, HasDerivAt K (k s) s)
    (hKm : ∀ s ∈ Icc a b, K a ≤ K s) (hg0 : ∀ s, 0 ≤ g s) (hg : IntegrableOn g (Icc a b)) (h : ∀ s ∈ Ioo a b, z' s ≤ k s * z s + g s) :
    z b ≤ Real.exp (K b - K a) * (z a + ∫ s in a..b, g s) := by
  have hd : ∀ s, HasDerivAt (fun s => z s * Real.exp (K a - K s)) (z' s * Real.exp (K a - K s) + z s * (Real.exp (K a - K s) * (-k s))) s := fun s =>
    (hz s).mul (((hK s).const_sub (K a)).exp)
  have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (φ := g) hab (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) hg fun s hs => by
      have e1 : Real.exp (K a - K s) ≤ 1 := Real.exp_le_one_iff.2 (sub_nonpos.2 (hKm s (Ioo_subset_Icc_self hs)))
      have e2 := Real.exp_pos (K a - K s)
      have h2 := h s hs
      calc _ = Real.exp (K a - K s) * (z' s - k s * z s) := by ring
        _ ≤ Real.exp (K a - K s) * g s := mul_le_mul_of_nonneg_left (by linarith) e2.le
        _ ≤ _ := mul_le_of_le_one_left (hg0 s) e1
  simp only [sub_self, Real.exp_zero, mul_one] at h1
  have e : z b = Real.exp (K b - K a) * (z b * Real.exp (K a - K b)) := by
    rw [mul_left_comm, ← Real.exp_add]; simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- Gronwall's inequality in both directions, with a variable coefficient. -/
theorem gron_two {z z' g K k : ℝ → ℝ} {a b : ℝ} (hz0 : ∀ s, 0 ≤ z s) (hz : ∀ s, HasDerivAt z (z' s) s) (hK : ∀ s, HasDerivAt K (k s) s)
    (hk : ∀ s, 0 ≤ k s) (hg0 : ∀ s, 0 ≤ g s) (hg : IntegrableOn g (Icc a b)) (h : ∀ s ∈ Ioo a b, |z' s| ≤ k s * z s + g s)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : z s ≤ Real.exp (K b - K a) * (z t + ∫ x in a..b, g x) := by
  have hm : Monotone K := monotone_of_deriv_nonneg (fun x => (hK x).differentiableAt) fun x => by rw [(hK x).deriv]; exact hk x
  have hab : a ≤ b := hs.1.trans hs.2
  have sub : ∀ {c d : ℝ}, a ≤ c → c ≤ d → d ≤ b → ∫ x in c..d, g x ≤ ∫ x in a..b, g x := fun h1 h2 h3 =>
    intervalIntegral.integral_mono_interval h1 h2 h3 (.of_forall fun x => hg0 x) ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hg)
  have fin : ∀ {c d J : ℝ}, a ≤ c → d ≤ b → J ≤ ∫ x in a..b, g x →
      Real.exp (K d - K c) * (z t + J) ≤ Real.exp (K b - K a) * (z t + ∫ x in a..b, g x) := by
    intro c d J h1 h2 h3
    have h4 : 0 ≤ ∫ x in a..b, g x := intervalIntegral.integral_nonneg hab fun x _ => hg0 x
    have h5 := hz0 t
    calc _ ≤ Real.exp (K d - K c) * (z t + ∫ x in a..b, g x) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (sub_le_sub (hm h2) (hm h1))) (by positivity)
  rcases le_total t s with hts | hts
  · refine (gron hts hz hK (fun x hx => hm hx.1) hg0 (hg.mono_set (Icc_subset_Icc ht.1 hs.2)) fun x hx => ?_).trans (fin ht.1 hs.2 (sub ht.1 hts hs.2))
    exact (le_abs_self _).trans (h x ⟨ht.1.trans_lt hx.1, hx.2.trans_le hs.2⟩)
  · have h1 := gron (z := fun x => z (-x)) (z' := fun x => -z' (-x)) (g := fun x => g (-x)) (K := fun x => -K (-x)) (k := fun x => k (-x))
      (neg_le_neg hts) (fun x => by have := (hz (-x)).comp x (hasDerivAt_neg x); rw [mul_neg_one] at this; exact this)
      (fun x => by have := ((hK (-x)).comp x (hasDerivAt_neg x)).neg; rw [mul_neg_one, neg_neg] at this; exact this) (fun x hx => neg_le_neg (hm (by linarith [hx.1])))
      (fun x => hg0 _) ?_ (fun x hx => ?_)
    · simp only [neg_neg, intervalIntegral.integral_comp_neg] at h1
      refine h1.trans ?_
      rw [show -K s - -K t = K t - K s by ring]
      exact fin hs.1 ht.2 (sub hs.1 hts ht.2)
    · have h2 : IntervalIntegrable g volume s t := (intervalIntegrable_iff_integrableOn_Icc_of_le hts).2 (hg.mono_set (Icc_subset_Icc hs.1 ht.2))
      have h3 := (h2.comp_sub_left 0).symm
      simp only [zero_sub] at h3
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_neg hts)).1 h3
    · refine (neg_abs_le _ |> neg_le.1).trans ?_
      have h2 : -x ∈ Ioo a b := ⟨by linarith [hx.2, hs.1], by linarith [hx.1, ht.2]⟩
      simpa using h _ h2

/-! ### Slices -/

theorem slice {h : ℝ × ℝ → ℝ} (hi : IntegrableOn h strip) {S : Set ℝ} (hS : S ⊆ Ioi 0) :
    IntegrableOn (fun s => ∫ t in (0 : ℝ)..Real.pi, h (s, t)) S ∧
      ∫ p in S ×ˢ Ioo 0 Real.pi, h p = ∫ s in S, ∫ t in (0 : ℝ)..Real.pi, h (s, t) := by
  have h1 : IntegrableOn h (S ×ˢ Ioo 0 Real.pi) := hi.mono_set (prod_mono hS subset_rfl)
  have e : ∀ s, ∫ t in (0 : ℝ)..Real.pi, h (s, t) = ∫ t in Ioo 0 Real.pi, h (s, t) := fun s => by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [e]
  rw [Measure.volume_eq_prod] at h1 ⊢
  refine ⟨?_, setIntegral_prod _ h1⟩
  rw [IntegrableOn, ← Measure.prod_restrict] at h1
  exact h1.integral_prod_left

end FreeEnd.Lower.Pot
