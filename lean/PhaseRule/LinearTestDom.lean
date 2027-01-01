/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: the half-plane with the two strips
`0 < ±Im w < π`, where all solutions live, and the extension of a solution from the half-plane. Outside of this set the extension is zero.
-/
import PhaseRule.LinearTestSol

namespace PhaseRule.LinearTest

open Complex Filter Topology Set HalfStrip

/-- The right half-plane. -/
def Rp : Set ℂ := {w | 0 < w.re}
/-- The upper strip. -/
def Up : Set ℂ := {w | 0 < w.im ∧ w.im < Real.pi}
/-- The lower strip. -/
def Lo : Set ℂ := {w | -Real.pi < w.im ∧ w.im < 0}
/-- The half-plane with both strips. -/
def Om : Set ℂ := Rp ∪ (Up ∪ Lo)

theorem isOpen_Rp : IsOpen Rp := isOpen_lt continuous_const continuous_re
theorem isOpen_Up : IsOpen Up := (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
theorem isOpen_Lo : IsOpen Lo := (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
theorem isOpen_Om : IsOpen Om := isOpen_Rp.union (isOpen_Up.union isOpen_Lo)
theorem convex_Rp : Convex ℝ Rp := convex_halfSpace_re_gt 0
theorem convex_Up : Convex ℝ Up := (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt Real.pi)
theorem convex_Lo : Convex ℝ Lo := (convex_halfSpace_im_gt (-Real.pi)).inter (convex_halfSpace_im_lt 0)
theorem Rp_sub : Rp ⊆ Om := subset_union_left
theorem Up_sub : Up ⊆ Om := subset_union_left.trans subset_union_right
theorem Lo_sub : Lo ⊆ Om := subset_union_right.trans subset_union_right

theorem up_pt : (1 + Real.pi / 2 * I : ℂ) ∈ Rp ∩ Up := by
  have := Real.pi_pos
  constructor
  · simp [Rp]
  · simp only [Up, mem_ofPred_eq]; norm_num; linarith

theorem lo_pt : (1 - Real.pi / 2 * I : ℂ) ∈ Rp ∩ Lo := by
  have := Real.pi_pos
  constructor
  · simp [Rp]
  · simp only [Lo, mem_ofPred_eq]; norm_num; linarith

theorem preconnected_Om : IsPreconnected Om := by
  have h1 : IsPreconnected (Rp ∪ Up) := convex_Rp.isPreconnected.union _ up_pt.1 up_pt.2 convex_Up.isPreconnected
  have h2 : IsPreconnected (Rp ∪ Lo) := convex_Rp.isPreconnected.union _ lo_pt.1 lo_pt.2 convex_Lo.isPreconnected
  have h3 := IsPreconnected.union (1 : ℂ) (Or.inl (by simp [Rp])) (Or.inl (by simp [Rp])) h1 h2
  have : Om = Rp ∪ Up ∪ (Rp ∪ Lo) := by ext w; simp only [Om, mem_union]; tauto
  rwa [this]

theorem sinh_ne {w : ℂ} (hw : w ∈ Om) : sinh w ≠ 0 := by
  intro h
  rw [← re_add_im w, sinh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh, ← ofReal_sin, ← ofReal_cos] at h
  have h1 : Real.sinh w.re * Real.cos w.im = 0 := by simpa [-ofReal_sinh, -ofReal_cosh, -ofReal_sin, -ofReal_cos, -mul_eq_zero] using congrArg re h
  have h2 : Real.cosh w.re * Real.sin w.im = 0 := by simpa [-ofReal_sinh, -ofReal_cosh, -ofReal_sin, -ofReal_cos, -mul_eq_zero] using congrArg im h
  have h3 : Real.sin w.im = 0 := (mul_eq_zero.1 h2).resolve_left (Real.cosh_pos _).ne'
  have h4 : Real.cos w.im ≠ 0 := fun h => by have := Real.sin_sq_add_cos_sq w.im; rw [h, h3] at this; norm_num at this
  have h5 : w.re = 0 := Real.sinh_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h4)
  rcases hw with hw | hw | hw
  · exact absurd h5 (ne_of_gt hw)
  · exact absurd h3 (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2).ne'
  · exact absurd h3 (Real.sin_neg_of_neg_of_neg_pi_lt hw.2 hw.1).ne

theorem cosh_sub_ne {w : ℂ} (hw : w ∈ Om) : cosh w - 1 ≠ 0 := fun h => sinh_ne hw (by
  have h1 := cosh_sq w
  rw [sub_eq_zero.1 h] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h1))

theorem cosh_add_ne {w : ℂ} (hw : w ∈ Om) : cosh w + 1 ≠ 0 := fun h => sinh_ne hw (by
  have h1 := cosh_sq w
  rw [eq_neg_of_add_eq_zero_left h] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h1))

variable {m n lam ρ : ℝ} {E : ℂ}

theorem differentiableOn_coeff : DifferentiableOn ℂ (fun w => coeff m n lam ρ w + E) Om := by
  intro w hw
  have h1 := cosh_sub_ne hw
  have h2 := cosh_add_ne hw
  unfold coeff
  have h0 : DifferentiableAt ℂ (fun w : ℂ => cosh w) w := differentiable_cosh w
  exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))

theorem coeff_neg (w : ℂ) : coeff m n lam ρ (-w) = coeff m n lam ρ w := by simp only [coeff, cosh_neg]

theorem cosh_add_pi (w : ℂ) : cosh (w + Real.pi * I) = -cosh w := by
  rw [cosh_add, cosh_mul_I, sinh_mul_I, cos_pi, sin_pi]; ring

theorem coeff_period (w : ℂ) : coeff m n lam ρ (w + 2 * Real.pi * I) = coeff m n lam ρ w := by
  have : cosh (w + 2 * Real.pi * I) = cosh w := by
    rw [show w + 2 * Real.pi * I = w + Real.pi * I + Real.pi * I by ring, cosh_add_pi, cosh_add_pi, neg_neg]
  simp only [coeff, this]

/-- The second corner: the two pairs are interchanged and the shift changes its sign. -/
theorem coeff_pi (w : ℂ) : coeff m n lam ρ (w + Real.pi * I) = coeff n m (-lam) ρ w := by
  simp only [coeff, cosh_add_pi]
  rw [show -cosh w - 1 = -(cosh w + 1) by ring, show -cosh w + 1 = -(cosh w - 1) by ring, div_neg, div_neg]
  push_cast
  ring

/-- The potential of the strip is the imaginary part of the coefficient. -/
theorem potential_eq {c : ℝ} {p : ℝ × ℝ} (h : (p.1 + p.2 * I : ℂ) ∈ Om) :
    potential m n lam c p = 4 * (coeff m n lam (c ^ 2) (p.1 + p.2 * I)).im := by
  have h1 := cosh_sub_ne h
  have h2 := cosh_add_ne h
  have e0 := Real.cosh_sq p.1
  have e1 := Real.sin_sq_add_cos_sq p.2
  obtain ⟨X, hX⟩ : ∃ X, X = Real.cosh p.1 * Real.cos p.2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Real.sinh p.1 * Real.sin p.2 := ⟨_, rfl⟩
  have hz : cosh (p.1 + p.2 * I : ℂ) = (X : ℂ) + Y * I := by
    rw [cosh_add, cosh_mul_I, sinh_mul_I, hX, hY]; push_cast; ring
  have n1 : normSq (cosh (p.1 + p.2 * I : ℂ) - 1) = (Real.cosh p.1 - Real.cos p.2) ^ 2 := by
    rw [hz, normSq_apply]; simp only [sub_re, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, one_re, sub_im, add_im, mul_im, one_im]
    rw [hX, hY]
    linear_combination (Real.cosh p.1 ^ 2 - 1) * e1 - Real.sin p.2 ^ 2 * e0
  have n2 : normSq (cosh (p.1 + p.2 * I : ℂ) + 1) = (Real.cosh p.1 + Real.cos p.2) ^ 2 := by
    rw [hz, normSq_apply]; simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, one_re, add_im, mul_im, one_im]
    rw [hX, hY]
    linear_combination (Real.cosh p.1 ^ 2 - 1) * e1 - Real.sin p.2 ^ 2 * e0
  have d1 : ((1 - 4 * (m : ℂ) ^ 2) / (cosh (p.1 + p.2 * I : ℂ) - 1)).im = -((1 - 4 * m ^ 2) * Y / (Real.cosh p.1 - Real.cos p.2) ^ 2) := by
    rw [show (1 - 4 * (m : ℂ) ^ 2) = ((1 - 4 * m ^ 2 : ℝ) : ℂ) by push_cast; ring, div_eq_mul_inv, im_ofReal_mul, inv_im, n1, hz]
    simp; ring
  have d2 : ((4 * (n : ℂ) ^ 2 - 1) / (cosh (p.1 + p.2 * I : ℂ) + 1)).im = -((4 * n ^ 2 - 1) * Y / (Real.cosh p.1 + Real.cos p.2) ^ 2) := by
    rw [show (4 * (n : ℂ) ^ 2 - 1) = ((4 * n ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring, div_eq_mul_inv, im_ofReal_mul, inv_im, n2, hz]
    simp; ring
  have d3 : (lam * ((c ^ 2 : ℝ) : ℂ) * cosh (p.1 + p.2 * I : ℂ)).im = lam * c ^ 2 * Y := by
    rw [hz, ← ofReal_mul, im_ofReal_mul]; simp
  have d4 : (((c ^ 2 : ℝ) : ℂ) ^ 2 * cosh (p.1 + p.2 * I : ℂ) ^ 2 / 2).im = c ^ 4 * X * Y := by
    rw [hz, show ∀ z : ℂ, ((c ^ 2 : ℝ) : ℂ) ^ 2 * z ^ 2 / 2 = ((c ^ 4 / 2 : ℝ) : ℂ) * z ^ 2 from fun z => by push_cast; ring, im_ofReal_mul, sq]
    simp; ring
  have d5 : ∀ z : ℂ, (z / 8).im = z.im / 8 := fun z => by
    rw [show z / 8 = ((1 / 8 : ℝ) : ℂ) * z by push_cast; ring, im_ofReal_mul]; ring
  unfold coeff potential
  rw [d5, sub_im, sub_im, add_im, d1, d2, d3, d4, hX, hY]
  ring

/-- The extension of a solution from the half-plane by the two strips, zero outside. -/
theorem exists_extension {q f : ℂ → ℂ} (hq : DifferentiableOn ℂ q Om) (hf : Sol Rp q f) :
    ∃ F, Sol Om q F ∧ EqOn F f Rp ∧ ∀ w ∉ Om, F w = 0 := by
  classical
  obtain ⟨f₁, a1, a2, a3, a4⟩ := ode_exists isOpen_Up convex_Up (hq.mono Up_sub) up_pt.2 (f (1 + Real.pi / 2 * I)) (deriv f (1 + Real.pi / 2 * I))
  obtain ⟨f₂, b1, b2, b3, b4⟩ := ode_exists isOpen_Lo convex_Lo (hq.mono Lo_sub) lo_pt.2 (f (1 - Real.pi / 2 * I)) (deriv f (1 - Real.pi / 2 * I))
  have s1 : Sol Up q f₁ := ⟨a1, a2⟩
  have s2 : Sol Lo q f₂ := ⟨b1, b2⟩
  have e1 : EqOn f₁ f (Rp ∩ Up) := (s1.mono inter_subset_right).eqOn (hf.mono inter_subset_left) (isOpen_Rp.inter isOpen_Up)
    (convex_Rp.inter convex_Up).isPreconnected (hq.mono (inter_subset_left.trans Rp_sub)) up_pt a3 a4
  have e2 : EqOn f₂ f (Rp ∩ Lo) := (s2.mono inter_subset_right).eqOn (hf.mono inter_subset_left) (isOpen_Rp.inter isOpen_Lo)
    (convex_Rp.inter convex_Lo).isPreconnected (hq.mono (inter_subset_left.trans Rp_sub)) lo_pt b3 b4
  let F : ℂ → ℂ := fun w => if w ∈ Rp then f w else if w ∈ Up then f₁ w else if w ∈ Lo then f₂ w else 0
  have hR : EqOn F f Rp := fun w hw => ite_eq_left hw
  have hU : EqOn F f₁ Up := fun w hw => by
    by_cases h : w ∈ Rp
    · rw [hR h, e1 ⟨h, hw⟩]
    · simp only [F, ite_eq_right h, ite_eq_left hw]
  have hL : EqOn F f₂ Lo := fun w hw => by
    by_cases h : w ∈ Rp
    · rw [hR h, e2 ⟨h, hw⟩]
    · have h' : w ∉ Up := fun h' => absurd h'.1 (not_lt.2 hw.2.le)
      simp only [F, ite_eq_right h, ite_eq_right h', ite_eq_left hw]
  have t1 := hf.congr isOpen_Rp hR
  have t2 := s1.congr isOpen_Up hU
  have t3 := s2.congr isOpen_Lo hL
  refine ⟨F, ⟨fun w hw => ?_, fun w hw => ?_⟩, hR, fun w hw => ?_⟩
  · rcases hw with hw | hw | hw
    · exact (t1.hasDerivAt isOpen_Rp hw).differentiableAt.differentiableWithinAt
    · exact (t2.hasDerivAt isOpen_Up hw).differentiableAt.differentiableWithinAt
    · exact (t3.hasDerivAt isOpen_Lo hw).differentiableAt.differentiableWithinAt
  · rcases hw with hw | hw | hw
    exacts [t1.2 w hw, t2.2 w hw, t3.2 w hw]
  · simp only [Om, mem_union, not_or] at hw
    simp only [F, ite_eq_right hw.1, ite_eq_right hw.2.1, ite_eq_right hw.2.2]

end PhaseRule.LinearTest
