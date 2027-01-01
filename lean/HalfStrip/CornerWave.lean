/-
The corner with two zero traces, part 3: the weighted energy estimate for the wave equation `F_yy + H_m F = k` in the plane,
`H_m = -∂_x² - (m² - 1/4) / cosh² x`. The part of `F` on the bound states is estimated by two first order equations in `y`, the rest by the energy.
-/
import HalfStrip.CornerSlice
import HalfStrip.BoundStates

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- A function of `(y, x)` with its derivatives and the bounds that the energy estimate needs. -/
structure Wave (ν c M : ℝ) (F Fy Fyy Fx Fxx Fxy k : ℝ → ℝ → ℝ) : Prop where
  s : Slice c F
  sy : Slice c Fy
  syy : Slice c Fyy
  sx : Slice c Fx
  sxx : Slice c Fxx
  sxy : Slice c Fxy
  sk : Slice c k
  dy : ∀ y x, HasDerivAt (fun y => F y x) (Fy y x) y
  dyy : ∀ y x, HasDerivAt (fun y => Fy y x) (Fyy y x) y
  dx : ∀ y x, HasDerivAt (F y) (Fx y x) x
  dxx : ∀ y x, HasDerivAt (Fx y) (Fxx y x) x
  dxy : ∀ y x, HasDerivAt (fun y => Fx y x) (Fxy y x) y
  dyx : ∀ y x, HasDerivAt (Fy y) (Fxy y x) x
  smooth : ∀ y, ContDiff ℝ ∞ (F y)
  eq : ∀ y x, k y x = Fyy y x - Fxx y x - ν / Real.cosh x ^ 2 * F y x
  b : ∀ y x, |F y x| ≤ M
  bx : ∀ y x, |Fx y x| ≤ M
  by' : ∀ y x, |Fy y x| ≤ M
  bk : ∀ y x, |k y x| ≤ M

/-- `f` is `O(e^{-γ y})`. -/
def EB (γ : ℝ) (f : ℝ → ℝ) : Prop := ∃ M, ∀ y, f y ≤ M * Real.exp (-γ * y)

theorem EB.add {γ : ℝ} {f g : ℝ → ℝ} (hf : EB γ f) (hg : EB γ g) : EB γ fun y => f y + g y := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun y => by rw [add_mul]; exact add_le_add (hA y) (hB y)⟩

theorem EB.const_mul {γ a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : EB γ f) : EB γ fun y => a * f y := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨a * A, fun y => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hA y) ha⟩

theorem EB.mono {γ : ℝ} {f g : ℝ → ℝ} (hg : EB γ g) (h : ∀ y, f y ≤ g y) : EB γ f := by
  obtain ⟨A, hA⟩ := hg
  exact ⟨A, fun y => (h y).trans (hA y)⟩

/-- The weighted estimate and the integrability of `W D`. -/
theorem IsWeight.estimate' {γ₁ γ₂ K : ℝ} {W W' : ℝ → ℝ} (h : IsWeight γ₁ γ₂ K W W') {D R P : ℝ → ℝ} {c σ l : ℝ}
    (hD : ∀ y, HasDerivAt D (σ * D y + R y) y) (hR : Continuous R) (hP : Continuous P) (hD0 : ∀ y, 0 ≤ D y) (hP0 : ∀ y, 0 ≤ P y)
    (hDc : ∀ y, c ≤ y → D y = 0) (hPc : ∀ y, c ≤ y → P y = 0) (hDM : EB γ₁ D) (hPM : EB γ₁ P) (hRD : ∀ y, R y ^ 2 ≤ 4 * (D y * P y))
    (hl : 0 < l) (hs : (∀ y, 2 * l * W y ≤ W' y + σ * W y) ∨ ∀ y, W' y + σ * W y ≤ -(2 * l * W y)) :
    ∫ y, W y * D y ≤ (∫ y, W y * P y) / l ^ 2 := by
  obtain ⟨A, hA⟩ := hDM
  obtain ⟨B, hB⟩ := hPM
  have := h.estimate (M := max A B) hD hR hP hD0 hP0 hDc hPc (fun y => (hA y).trans (by gcongr; exact le_max_left _ _))
    (fun y => (hB y).trans (by gcongr; exact le_max_right _ _)) hRD hl hs
  rw [le_div_iff₀ (by positivity)]; linarith

theorem IsWeight.integrable' {γ₁ γ₂ K : ℝ} {W W' : ℝ → ℝ} (h : IsWeight γ₁ γ₂ K W W') {D : ℝ → ℝ} (hD : Continuous D) (hD0 : ∀ y, 0 ≤ D y) {c : ℝ}
    (h0 : ∀ y, c ≤ y → D y = 0) (hM : EB γ₁ D) : Integrable fun y => W y * D y := by
  obtain ⟨A, hA⟩ := hM
  exact h.integrable hD h0 fun y => by rw [abs_of_nonneg (hD0 y)]; exact hA y

theorem Slice.eb {c M γ : ℝ} {f : ℝ → ℝ → ℝ} (h : Slice c f) (hγ : 0 < γ) (hM : ∀ y x, |f y x| ≤ M) : EB γ fun y => ∫ x, f y x * f y x :=
  ⟨_, fun y => by simpa only [sq] using h.integral_sq_le hγ hM y⟩

variable {m : ℕ} {u : Fin m → ℝ → ℝ}

/-- The assertions of `exists_bound_states` that are used here. -/
structure Bound (m : ℕ) (u : Fin m → ℝ → ℝ) : Prop where
  smooth : ∀ j, ContDiff ℝ ∞ (u j)
  eq : ∀ j x, deriv (deriv (u j)) x + ((m : ℝ) ^ 2 - 1 / 4) / Real.cosh x ^ 2 * u j x = ((j : ℝ) + 1 / 2) ^ 2 * u j x
  orth : ∀ i j, ∫ x, u i x * u j x = if i = j then 1 else 0
  pos : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    0 ≤ (∫ x, deriv f x ^ 2) - ((m : ℝ) ^ 2 - 1 / 4) * (∫ x, f x ^ 2 / Real.cosh x ^ 2) + ∑ j : Fin m, ((j : ℝ) + 1 / 2) ^ 2 * (∫ x, f x * u j x) ^ 2

theorem exists_bound_data (m : ℕ) : ∃ u, Bound m u := by
  obtain ⟨u, h1, h2, -, h4, h5⟩ := exists_bound_states m
  exact ⟨u, h1, h2, h4, h5⟩

theorem continuous_pot (ν : ℝ) : Continuous fun x : ℝ => ν / Real.cosh x ^ 2 :=
  continuous_const.div (Real.continuous_cosh.pow 2) fun x => (pow_pos (Real.cosh_pos x) 2).ne'

theorem abs_pot_le (ν x : ℝ) : |ν / Real.cosh x ^ 2| ≤ |ν| := by
  rw [abs_div, abs_of_pos (pow_pos (Real.cosh_pos x) 2)]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ (Real.one_le_cosh x))

/-- One component: `a² ≤ ∫ f²`. -/
theorem comp_sq_le (hu : Bound m u) {f : ℝ → ℝ} (hf : Continuous f) (hf' : HasCompactSupport f) (j : Fin m) :
    (∫ x, f x * u j x) ^ 2 ≤ ∫ x, f x * f x := by
  have h1 := pform_nonneg (fun j => (hu.smooth j).continuous) hu.orth hf hf'
  have h2 : (∫ x, f x * u j x) ^ 2 ≤ ∑ j, (∫ x, f x * u j x) * ∫ x, f x * u j x := by
    rw [sq]
    exact Finset.single_le_sum (f := fun j => (∫ x, f x * u j x) * ∫ x, f x * u j x) (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [pform] at h1
  linarith

section

variable {c M : ℝ} {F Fy Fyy Fx Fxx Fxy k : ℝ → ℝ → ℝ}

/-- The components of the equation along the bound states. -/
theorem Wave.comp_eq (hu : Bound m u) (h : Wave ((m : ℝ) ^ 2 - 1 / 4) c M F Fy Fyy Fx Fxx Fxy k) (j : Fin m) (y : ℝ) :
    ∫ x, Fyy y x * u j x = ((j : ℝ) + 1 / 2) ^ 2 * (∫ x, F y x * u j x) + ∫ x, k y x * u j x := by
  have hs := hu.smooth j
  have hs1 : ContDiff ℝ ∞ (deriv (u j)) := (contDiff_infty_iff_deriv.1 hs).2
  have d1 : ∀ x, HasDerivAt (u j) (deriv (u j) x) x := fun x => (hs.differentiable (by simp) x).hasDerivAt
  have d2 : ∀ x, HasDerivAt (deriv (u j)) (deriv (deriv (u j)) x) x := fun x => (hs1.differentiable (by simp) x).hasDerivAt
  have hc2 : Continuous (deriv (deriv (u j))) := hs1.continuous_deriv (by simp)
  have i1 := (h.sxx.fn_mul hs.continuous).integrable y
  have i2 := (h.s.fn_mul hc2).integrable y
  have i3 : Integrable fun x => Fxx y x * u j x - F y x * deriv (deriv (u j)) x := i1.sub i2
  have i4 : Integrable fun x => Fx y x * u j x - F y x * deriv (u j) x :=
    ((h.sx.fn_mul hs.continuous).integrable y).sub ((h.s.fn_mul hs1.continuous).integrable y)
  have e1 := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => Fx y x * u j x - F y x * deriv (u j) x)
    (f' := fun x => Fxx y x * u j x - F y x * deriv (deriv (u j)) x)
    (fun x => (((h.dxx y x).mul (d1 x)).sub ((h.dx y x).mul (d2 x))).congr_deriv (by ring)) i3 i4
  have i5 := (h.sk.fn_mul hs.continuous).integrable y
  have i6 := (h.s.fn_mul hs.continuous).integrable y
  have i7 : Integrable fun x => ((j : ℝ) + 1 / 2) ^ 2 * (F y x * u j x) + k y x * u j x := (i6.const_mul _).add i5
  rw [← integral_const_mul, ← integral_add (i6.const_mul _) i5, ← sub_eq_zero, ← integral_sub ((h.syy.fn_mul hs.continuous).integrable y) i7, ← e1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [h.eq y x]
  linear_combination (F y x) * hu.eq j x

/-- The components along the bound states. -/
theorem Wave.comp_est (hu : Bound m u) (h : Wave ((m : ℝ) ^ 2 - 1 / 4) c M F Fy Fyy Fx Fxx Fxy k) {γ₁ γ₂ K : ℝ} {W W' : ℝ → ℝ}
    (hW : IsWeight γ₁ γ₂ K W W') (hγ : γ₂ < 1 / 2) (j : Fin m) :
    ∫ y, W y * (∫ x, F y x * u j x) ^ 2 ≤ 4 / (1 / 2 - γ₂) ^ 2 * ∫ y, W y * ∫ x, k y x * k y x := by
  have hs := (hu.smooth j).continuous
  set μ : ℝ := (j : ℝ) + 1 / 2 with hμ
  have hμ0 : 1 / 2 ≤ μ := by rw [hμ]; linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))]
  have s0 := h.s.fn_mul hs
  have s1 := h.sy.fn_mul hs
  have s2 := h.syy.fn_mul hs
  have s3 := h.sk.fn_mul hs
  set a : ℝ → ℝ := fun y => ∫ x, F y x * u j x with ha
  set a1 : ℝ → ℝ := fun y => ∫ x, Fy y x * u j x with ha1
  set kj : ℝ → ℝ := fun y => ∫ x, k y x * u j x with hkj
  have da : ∀ y, HasDerivAt a (a1 y) y := s0.hasDerivAt s1 fun y x => (h.dy y x).mul_const _
  have da1 : ∀ y, HasDerivAt a1 (μ ^ 2 * a y + kj y) y := fun y => by
    rw [← h.comp_eq hu j y]; exact s1.hasDerivAt s2 (fun y x => (h.dyy y x).mul_const _) y
  have ca := s0.continuous_integral
  have ca1 := s1.continuous_integral
  have ckj := s3.continuous_integral
  have hγ₁ := hW.pos₁
  have ebF := h.s.eb hγ₁ h.b
  have ebFy := h.sy.eb hγ₁ h.by'
  have ebk := h.sk.eb hγ₁ h.bk
  set b : ℝ → ℝ := fun y => a1 y + μ * a y with hb
  have db : ∀ y, HasDerivAt b (μ * b y + kj y) y := fun y =>
    ((da1 y).add ((da y).const_mul μ)).congr_deriv (by simp only [hb]; ring)
  have cb : Continuous b := ca1.add (continuous_const.mul ca)
  have zb : ∀ y, c ≤ y → b y = 0 := fun y hy => by
    simp only [hb, ha, ha1]; rw [s0.integral_zero hy, s1.integral_zero hy]; ring
  have ebb : EB γ₁ fun y => b y ^ 2 := ((ebFy.const_mul (a := 2) (by norm_num)).add (ebF.const_mul (a := 2 * μ ^ 2) (by positivity))).mono fun y => by
    have e1 := comp_sq_le hu (h.sy.cont_right y) (h.sy.compact y) j
    have e2 := comp_sq_le hu (h.s.cont_right y) (h.s.compact y) j
    have e3 : b y ^ 2 ≤ 2 * a1 y ^ 2 + 2 * μ ^ 2 * a y ^ 2 := by simp only [hb]; nlinarith [sq_nonneg (a1 y - μ * a y)]
    refine e3.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left e1 (by norm_num)
    · exact mul_le_mul_of_nonneg_left e2 (by positivity)
  have ckk := (h.sk.mul h.sk).continuous_integral
  have key1 : ∫ y, W y * b y ^ 2 ≤ (∫ y, W y * ∫ x, k y x * k y x) / (1 / 2) ^ 2 := by
    refine hW.estimate' (D := fun y => b y ^ 2) (R := fun y => 2 * (b y * kj y)) (c := c) (σ := 2 * μ)
      (fun y => ((db y).pow 2).congr_deriv (by push_cast; ring)) (by fun_prop) ckk (fun y => sq_nonneg _)
      (fun y => integral_nonneg fun x => mul_self_nonneg _) (fun y hy => by simp only [zb y hy]; norm_num)
      (fun y hy => (h.sk.mul h.sk).integral_zero hy) ebb ebk (fun y => ?_) (by norm_num) (.inl fun y => ?_)
    · have := mul_le_mul_of_nonneg_left (comp_sq_le hu (h.sk.cont_right y) (h.sk.compact y) j) (sq_nonneg (b y))
      calc (2 * (b y * kj y)) ^ 2 = 4 * (b y ^ 2 * kj y ^ 2) := by ring
        _ ≤ _ := by linarith
    · have := hW.lower y; have := hW.pos y; have : 0 ≤ 2 * γ₁ * W y := by positivity
      nlinarith
  have key2 : ∫ y, W y * a y ^ 2 ≤ (∫ y, W y * b y ^ 2) / (1 / 2 - γ₂) ^ 2 := by
    refine hW.estimate' (D := fun y => a y ^ 2) (P := fun y => b y ^ 2) (R := fun y => 2 * (a y * b y)) (c := c) (σ := -(2 * μ))
      (fun y => ((da y).pow 2).congr_deriv (by simp only [hb]; push_cast; ring)) (by fun_prop) (by fun_prop) (fun y => sq_nonneg _)
      (fun y => sq_nonneg _) (fun y hy => by simp only [ha]; rw [s0.integral_zero hy]; norm_num) (fun y hy => by simp only [zb y hy]; norm_num)
      (ebF.mono fun y => comp_sq_le hu (h.s.cont_right y) (h.s.compact y) j) ebb (fun y => le_of_eq (by ring)) (by linarith) (.inr fun y => ?_)
    have := hW.upper y; have := hW.pos y
    nlinarith
  calc _ ≤ _ := key2
    _ ≤ ((∫ y, W y * ∫ x, k y x * k y x) / (1 / 2) ^ 2) / (1 / 2 - γ₂) ^ 2 := by gcongr
    _ = _ := by ring

end

end HalfStrip.Corner
