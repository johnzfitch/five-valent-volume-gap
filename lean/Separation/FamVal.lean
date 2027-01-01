/-
The values of the multiplier `ww`: it is the difference of the moved potential and the old one divided by `φ'`.
-/
import Separation.FamPot

namespace Separation.Pot

open Set Filter Topology HalfStrip BoundedContinuousFunction Separation.Alg Separation.Shift

lemma chi'_low {s : ℝ} (h : s ≤ 1) : deriv chi s = 0 := by
  rcases h.lt_or_eq with h | rfl
  · exact chi'_out (Or.inl h)
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => by rw [chi_zero le_rfl]; exact chi_nonneg s)

lemma bI_apply {η : ℝ} (hu : IsUnit ((1 : A) + η • cX')) (p : ℝ × ℝ) : bI η p = (1 + η * deriv chi p.1)⁻¹ := inv_apply hu p

lemma gr_apply {η : ℝ} (hu : IsUnit ((1 : A) + η • cX')) (a : ℝ) (ha : 0 ≤ a) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    gr a ha η p = Real.exp (-(a * η)) * (Real.exp (a * ph η p.1) - Real.exp (-(a * ph η p.1))) - (1 + η * deriv chi p.1)⁻¹ * (Real.exp (a * p.1) - Real.exp (-(a * p.1))) := by
  have e1 : gr a ha η p = psi p.1 * Real.exp (a * p.1) * (Real.exp (η * (a * (chi p.1 - 1))) - (1 + η * deriv chi p.1)⁻¹) -
      Real.exp (-(a * |p.1|)) * (Real.exp (η * (-(a * (1 + chi p.1)))) - (1 + η * deriv chi p.1)⁻¹) := by
    unfold gr
    simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.mul_apply, exp_apply, bI_apply hu]
    rfl
  have e2 : psi p.1 * Real.exp (a * p.1) * (Real.exp (η * (a * (chi p.1 - 1))) - (1 + η * deriv chi p.1)⁻¹) =
      Real.exp (a * p.1) * (Real.exp (η * (a * (chi p.1 - 1))) - (1 + η * deriv chi p.1)⁻¹) := by
    rcases le_or_gt p.1 2 with h | h
    · rw [psi_one h, one_mul]
    · rw [chi_one h.le, chi'_out (Or.inr h)]; simp
  rw [e1, e2, abs_of_nonneg hp]
  have f1 : Real.exp (a * p.1) * Real.exp (η * (a * (chi p.1 - 1))) = Real.exp (-(a * η)) * Real.exp (a * ph η p.1) := by
    rw [← Real.exp_add, ← Real.exp_add, ph]; congr 1; ring
  have f2 : Real.exp (-(a * p.1)) * Real.exp (η * (-(a * (1 + chi p.1)))) = Real.exp (-(a * η)) * Real.exp (-(a * ph η p.1)) := by
    rw [← Real.exp_add, ← Real.exp_add, ph]; congr 1; ring
  linear_combination f1 - f2

/-- The rational term in `E = e^(-x)`. -/
lemma ratio {x C z : ℝ} (hx : 0 < x) (hz : |z| ≤ 2) (hC : |C| ≤ 1) :
    2 * (Real.exp (-x) * (1 - Real.exp (-x) * Real.exp (-x)) * ((1 + Real.exp (-x) * Real.exp (-x) - z * (Real.exp (-x) * C))⁻¹ * (1 + Real.exp (-x) * Real.exp (-x) - z * (Real.exp (-x) * C))⁻¹)) =
      Real.sinh x / (Real.cosh x - z / 2 * C) ^ 2 := by
  have h0 := Real.exp_pos (-x)
  have h1 : Real.exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h2 : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [Real.sinh_eq, Real.cosh_eq, h2]
  set E := Real.exp (-x)
  have h3 : z * (E * C) ≤ 2 * E := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos h0]
    exact mul_le_mul hz (mul_le_of_le_one_right h0.le hC) (by positivity) (by norm_num)
  have h4 : 0 < 1 + E * E - z * (E * C) := by nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]
  have h5 : (E⁻¹ + E) / 2 - z / 2 * C = (1 + E * E - z * (E * C)) / (2 * E) := by field_simp
  have h6 : (E⁻¹ - E) / 2 = (1 - E * E) / (2 * E) := by field_simp
  rw [h5, h6]
  field_simp

lemma rr_apply {z η : ℝ} (hu : IsUnit (dd z η)) (p : ℝ × ℝ) : rr z η p = 2 * (ee η p * (1 - ee η p * ee η p) *
    ((1 + ee η p * ee η p - z * (ee η p * Real.cos p.2))⁻¹ * (1 + ee η p * ee η p - z * (ee η p * Real.cos p.2))⁻¹)) := by
  have h := inv_apply hu p
  rw [dd_apply] at h
  rw [← h]; rfl

/-- The displacements for which all formulas hold. -/
structure Good (η : ℝ) : Prop where
  small : Small η
  one : IsUnit ((1 : A) + η • cX')
  d2 : IsUnit (dd 2 η)
  d2' : IsUnit (dd (-2) η)

lemma good_ev : ∀ᶠ η in 𝓝 0, Good η := by
  filter_upwards [small_ev, unit_ev an_one unit_one, unit_ev (an_dd 2) (unit_dd abs2), unit_ev (an_dd (-2)) (unit_dd abs2')] with η h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩

lemma ra_apply {z η : ℝ} (hz : |z| ≤ 2) (hg : Good η) (hu : IsUnit (dd z η)) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ra z η p = Real.sin p.2 * (Real.sinh (ph η p.1) / (Real.cosh (ph η p.1) - z / 2 * Real.cos p.2) ^ 2 -
      (1 + η * deriv chi p.1)⁻¹ * (Real.sinh p.1 / (Real.cosh p.1 - z / 2 * Real.cos p.2) ^ 2)) := by
  have e1 : ra z η p = Real.sin p.2 * (rr z η p - (1 + η * deriv chi p.1)⁻¹ * rr z 0 p) := by
    rw [← bI_apply hg.one]; rfl
  rw [e1]
  rcases le_or_gt p.1 1 with h | h
  · have h1 : rr z η p = rr z 0 p := by
      rw [rr_apply hu, rr_apply (unit_dd hz), ee_apply, ee_apply, chi_zero h]; simp
    rw [h1, chi'_low h, ph_low h]; simp
  · have hc := Real.abs_cos_le_one p.2
    have h1 : ∀ τ, ee τ p = Real.exp (-(ph τ p.1)) := fun τ => by
      rw [ee_apply, tht_one h.le, one_mul, abs_of_pos hp, ← Real.exp_add, ph]; congr 1; ring
    have h2 : 0 < ph η p.1 := by
      have := ph_mono hg.small hp
      rwa [ph_low (by norm_num)] at this
    have h3 : ph 0 p.1 = p.1 := by rw [ph, zero_mul, add_zero]
    rw [rr_apply hu, rr_apply (unit_dd hz), h1, h1, h3, ratio h2 hz hc, ratio hp hz hc]

/-- **The values of the multiplier.** -/
theorem ww_apply (m n lam : ℝ) {ρ η c c' : ℝ} (hg : Good η) (hc : c ^ 2 = ρ) (hc' : c' ^ 2 = ρ * Real.exp (-η)) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ww m n lam ρ η p = potential m n lam c' (ph η p.1, p.2) - (1 + η * deriv chi p.1)⁻¹ * potential m n lam c p := by
  have e : ww m n lam ρ η p = ρ * lam / 4 * (Real.sin p.2 * gr 1 zero_le_one η p) + ρ ^ 2 / 8 * (Real.sin p.2 * Real.cos p.2 * gr 2 zero_le_two η p) +
      (1 - 4 * m ^ 2) / 2 * ra 2 η p + (4 * n ^ 2 - 1) / 2 * ra (-2) η p := rfl
  have q1 : c ^ 4 = ρ ^ 2 := by rw [← hc]; ring
  have q2 : c' ^ 4 = ρ ^ 2 * Real.exp (-(2 * η)) := by
    rw [show c' ^ 4 = (c' ^ 2) ^ 2 by ring, hc', mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  have s2 : ∀ x : ℝ, Real.sinh x * Real.cosh x = (Real.exp (2 * x) - Real.exp (-(2 * x))) / 4 := fun x => by
    rw [Real.sinh_eq, Real.cosh_eq, two_mul, neg_add, Real.exp_add, Real.exp_add]; ring
  have s1 : ∀ x : ℝ, Real.exp (1 * x) - Real.exp (-(1 * x)) = 2 * Real.sinh x := fun x => by rw [one_mul, Real.sinh_eq]; ring
  rw [e, gr_apply hg.one _ _ hp.le, gr_apply hg.one _ _ hp.le, ra_apply abs2 hg hg.d2 hp, ra_apply abs2' hg hg.d2' hp]
  have r1 : ∀ x : ℝ, Real.cosh x - 2 / 2 * Real.cos p.2 = Real.cosh x - Real.cos p.2 := fun x => by ring
  have r2 : ∀ x : ℝ, Real.cosh x - -2 / 2 * Real.cos p.2 = Real.cosh x + Real.cos p.2 := fun x => by ring
  rw [r1, r1, r2, r2]
  have v : ∀ (κ x : ℝ), potential m n lam κ (x, p.2) = Real.sin p.2 * lam * κ ^ 2 / 2 * Real.sinh x + Real.sin p.2 * Real.cos p.2 * κ ^ 4 / 2 * (Real.sinh x * Real.cosh x) +
      (1 - 4 * m ^ 2) / 2 * (Real.sin p.2 * (Real.sinh x / (Real.cosh x - Real.cos p.2) ^ 2)) + (4 * n ^ 2 - 1) / 2 * (Real.sin p.2 * (Real.sinh x / (Real.cosh x + Real.cos p.2) ^ 2)) := fun κ x => by
    unfold potential; ring
  have hv := v c p.1
  rw [show potential m n lam c p = potential m n lam c (p.1, p.2) from rfl, hv, v, s2, s2, hc, hc', q1, q2]
  rw [s1, s1, show -(1 * η) = -η by ring]
  ring

end Separation.Pot
