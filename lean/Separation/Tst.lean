/-
The forward half of "Completeness of Separation": a test function `φ` on the strip in the coordinates `X = cosh s`, `Y = cos t`, and the limit operator of `Q` in the
coordinates `s`, `t`: it is `φ_ss - φ_tt - 4 Re (P / 8) φ + const`.
-/
import Separation.ConsLim
import PhaseRule.LinearTestDom
import Mathlib.Analysis.SpecialFunctions.Arcosh

namespace Separation.Tst

open MeasureTheory Set Filter Topology HalfStrip Separation.Cons PhaseRule PhaseRule.LinearTest

/-- The partial derivatives. -/
noncomputable def d1 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ u p (1, 0)
noncomputable def d2 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ u p (0, 1)

lemma d1_smooth {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) : ContDiff ℝ (⊤ : ℕ∞) (d1 u) := (hu.fderiv_right (by simp)).clm_apply contDiff_const
lemma d2_smooth {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) : ContDiff ℝ (⊤ : ℕ∞) (d2 u) := (hu.fderiv_right (by simp)).clm_apply contDiff_const

lemma has_d1 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x y : ℝ) : HasDerivAt (fun x => u (x, y)) (d1 u (x, y)) x := by
  have h1 := ((hu.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  exact h1
lemma has_d2 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x y : ℝ) : HasDerivAt (fun y => u (x, y)) (d2 u (x, y)) y := by
  have h1 := ((hu.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  exact h1

/-- The constant. -/
noncomputable def c0 (m n lam c : ℝ) : ℝ := c ^ 4 / 4 + lam * c ^ 2 / 2 - m ^ 2 - n ^ 2 + 3 / 4

/-- The real part of the coefficient, times four. -/
noncomputable def rc (m n lam c : ℝ) (p : ℝ × ℝ) : ℝ := 4 * (coeff m n lam (c ^ 2) (p.1 + p.2 * Complex.I)).re

/-- The limit of `Q` in the coordinates of the strip. -/
noncomputable def aOp (m n lam c : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := d1 (d1 φ) p - d2 (d2 φ) p - rc m n lam c p * φ p + c0 m n lam c * φ p

/-- The coefficient in the coordinates `X`, `Y`. -/
lemma rc_eq {m n lam c : ℝ} {p : ℝ × ℝ} (h1 : Real.cosh p.1 - Real.cos p.2 ≠ 0) (h2 : Real.cosh p.1 + Real.cos p.2 ≠ 0) :
    rc m n lam c p = (lam * c ^ 2 * (Real.cosh p.1 * Real.cos p.2) + c ^ 4 * (Real.cosh p.1 ^ 2 * Real.cos p.2 ^ 2 - (Real.cosh p.1 ^ 2 - 1) * (1 - Real.cos p.2 ^ 2)) / 2 -
      (1 - 4 * m ^ 2) * (Real.cosh p.1 * Real.cos p.2 - 1) / (Real.cosh p.1 - Real.cos p.2) ^ 2 -
      (4 * n ^ 2 - 1) * (Real.cosh p.1 * Real.cos p.2 + 1) / (Real.cosh p.1 + Real.cos p.2) ^ 2) / 2 := by
  obtain ⟨s, t⟩ := p
  dsimp only at h1 h2 ⊢
  have hS := Real.sinh_sq s
  have hT := Real.sin_sq t
  have e : Complex.cosh ((s : ℂ) + t * Complex.I) = ⟨Real.cosh s * Real.cos t, Real.sinh s * Real.sin t⟩ := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    apply Complex.ext <;> simp [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have k1 : Complex.normSq (Complex.cosh ((s : ℂ) + t * Complex.I) - 1) = (Real.cosh s - Real.cos t) ^ 2 := by
    rw [e, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linear_combination Real.sin t ^ 2 * hS + (Real.cosh s ^ 2 - 1) * hT
  have k2 : Complex.normSq (Complex.cosh ((s : ℂ) + t * Complex.I) + 1) = (Real.cosh s + Real.cos t) ^ 2 := by
    rw [e, Complex.normSq_apply]; simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    linear_combination Real.sin t ^ 2 * hS + (Real.cosh s ^ 2 - 1) * hT
  have r1 : ((Complex.cosh ((s : ℂ) + t * Complex.I) - 1)⁻¹).re = (Real.cosh s * Real.cos t - 1) / (Real.cosh s - Real.cos t) ^ 2 := by
    rw [Complex.inv_re, k1, e]; simp
  have r2 : ((Complex.cosh ((s : ℂ) + t * Complex.I) + 1)⁻¹).re = (Real.cosh s * Real.cos t + 1) / (Real.cosh s + Real.cos t) ^ 2 := by
    rw [Complex.inv_re, k2, e]; simp
  have r3 : (Complex.cosh ((s : ℂ) + t * Complex.I) ^ 2).re = Real.cosh s ^ 2 * Real.cos t ^ 2 - (Real.cosh s ^ 2 - 1) * (1 - Real.cos t ^ 2) := by
    rw [e, sq, Complex.mul_re]
    linear_combination -Real.sin t ^ 2 * hS - (Real.cosh s ^ 2 - 1) * hT
  have r4 : (Complex.cosh ((s : ℂ) + t * Complex.I)).re = Real.cosh s * Real.cos t := by rw [e]
  have e2 : coeff m n lam (c ^ 2) ((s : ℂ) + t * Complex.I) = ((lam * c ^ 2 : ℝ) : ℂ) * Complex.cosh ((s : ℂ) + t * Complex.I) / ((8 : ℝ) : ℂ) +
      ((c ^ 4 / 2 : ℝ) : ℂ) * Complex.cosh ((s : ℂ) + t * Complex.I) ^ 2 / ((8 : ℝ) : ℂ) - ((1 - 4 * m ^ 2 : ℝ) : ℂ) * (Complex.cosh ((s : ℂ) + t * Complex.I) - 1)⁻¹ / ((8 : ℝ) : ℂ) -
      ((4 * n ^ 2 - 1 : ℝ) : ℂ) * (Complex.cosh ((s : ℂ) + t * Complex.I) + 1)⁻¹ / ((8 : ℝ) : ℂ) := by
    unfold coeff; push_cast; ring
  unfold rc
  dsimp only
  rw [e2]
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofReal_re, Complex.re_ofReal_mul, r1, r2, r3, r4]
  ring

/-- The identity of the potentials. -/
lemma pot_eq {m n lam c X Y : ℝ} (hc : c ≠ 0) (h1 : X - Y ≠ 0) (h2 : X + Y ≠ 0) (h3 : X ^ 2 - 1 ≠ 0) (h4 : 1 - Y ^ 2 ≠ 0) :
    pot m n lam c X Y - 1 + X ^ 2 / (4 * (X ^ 2 - 1)) - Y ^ 2 / (4 * (1 - Y ^ 2)) = c0 m n lam c -
      (lam * c ^ 2 * (X * Y) + c ^ 4 * (X ^ 2 * Y ^ 2 - (X ^ 2 - 1) * (1 - Y ^ 2)) / 2 - (1 - 4 * m ^ 2) * (X * Y - 1) / (X - Y) ^ 2 -
        (4 * n ^ 2 - 1) * (X * Y + 1) / (X + Y) ^ 2) / 2 := by
  unfold pot kap c0
  field_simp
  ring

/-- The second derivative of `√a · ψ(b)`. -/
lemma chain {a a' b b' b'' ψ p1 p11 : ℝ → ℝ} {s : ℝ} (ha : ∀ᶠ x in 𝓝 s, 0 < a x ∧ HasDerivAt a (a' x) x ∧ HasDerivAt b (b' x) x) (ha' : HasDerivAt a' (a s) s ∨ HasDerivAt a' (-a s) s)
    (hb' : HasDerivAt b' (b'' s) s) (h1 : ∀ x, HasDerivAt ψ (p1 x) x) (h11 : ∀ x, HasDerivAt p1 (p11 x) x) :
    ∃ e : ℝ, HasDerivAt a' e s ∧ (e = a s ∨ e = -a s) ∧ deriv (deriv fun x => √(a x) * ψ (b x)) s =
      √(a s) * (b' s ^ 2 * p11 (b s) + (b'' s + a' s * b' s / a s) * p1 (b s) + (e / (2 * a s) - a' s ^ 2 / (4 * a s ^ 2)) * ψ (b s)) := by
  obtain ⟨e, he, he'⟩ : ∃ e, HasDerivAt a' e s ∧ (e = a s ∨ e = -a s) := by
    rcases ha' with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  refine ⟨e, he, he', ?_⟩
  have g1 : ∀ᶠ x in 𝓝 s, deriv (fun x => √(a x) * ψ (b x)) x = a' x / (2 * √(a x)) * ψ (b x) + √(a x) * (p1 (b x) * b' x) := by
    filter_upwards [ha] with x ⟨h, h', h''⟩
    exact ((h'.sqrt h.ne').fun_mul ((h1 (b x)).comp x h'')).deriv
  obtain ⟨h, h', h''⟩ := ha.self_of_nhds
  have hr := Real.sqrt_pos.2 h
  rw [EventuallyEq.deriv_eq g1]
  have g2 := ((he.fun_div ((h'.sqrt h.ne').const_mul 2) (by positivity)).fun_mul ((h1 (b s)).comp s h'')).fun_add
    ((h'.sqrt h.ne').fun_mul (((h11 (b s)).comp s h'').fun_mul hb'))
  refine g2.deriv.trans ?_
  have hsq : √(a s) ^ 2 = a s := Real.sq_sqrt h.le
  generalize √(a s) = r at *
  have hr0 := hr.ne'
  rw [← hsq]
  simp only [Function.comp_apply]
  field_simp
  ring

end Separation.Tst
