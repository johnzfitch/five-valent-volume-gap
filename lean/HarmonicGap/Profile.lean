/-
"Harmonic Numbers in the Five-Spin Gap" (`uniform_gap/growth/strip/harmonic.tex`), Sections 3 to 5: the profile at the right end as a Laguerre
integral, and the difference of two masses, which is a harmonic number.
-/
import Mathlib
import HarmonicGap.ProfileSum

namespace HarmonicGap

open MeasureTheory Set

/-! ### FROZEN definitions -/

/-- The Laguerre polynomial `L_k(x) = ∑_j C(k, j) (-x)^j / j!`. -/
noncomputable def laguerre (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-x) ^ j / (j.factorial : ℝ)

/-- The right side of (11), with `X = U(1+v)/4`, `Y = U(1-v)/4`; the average over `-1 ≤ x ≤ 1` leaves the cosine of `e^(2ix√(XY))`. -/
noncomputable def profile (k : ℕ) (U v : ℝ) : ℝ :=
  √((1 + v) / Real.pi) * (1 / 2 * ∫ x in (-1 : ℝ)..1, Real.exp (-(U * (1 + v) / 4 * (1 - x ^ 2))) *
    laguerre k (2 * (U * (1 + v) / 4 * (1 - x ^ 2))) * Real.cos (2 * x * √(U * (1 + v) / 4 * (U * (1 - v) / 4))))

/-- `f` solves (5): `(4 ∂_U ∂_v - U v + 2k + 1) f = 0`, `f(U, -1) = 0`, `f(0, v) = √((1 + v)/π)`, in the integrated form of Section 2, for a
continuous function on `U ≥ 0`, `-1 ≤ v ≤ 1`. -/
def IsProfile (k : ℕ) (f : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0 ×ˢ Icc (-1) 1) ∧ ∀ U, 0 ≤ U → ∀ v ∈ Icc (-1 : ℝ) 1,
    f (U, v) = √((1 + v) / Real.pi) + 1 / 4 * ∫ p in Ioc 0 U ×ˢ Ioc (-1) v, (p.1 * p.2 - (2 * k + 1)) * f p

/-- `A_k(U)`, display (6). -/
noncomputable def mass (k : ℕ) (U : ℝ) : ℝ := ∫ t in (0 : ℝ)..Real.pi, profile k U (-Real.cos t) ^ 2

/-- `I_k`, display (6). -/
noncomputable def massDiff (k : ℕ) : ℝ := ∫ U in Ioi (0 : ℝ), (mass 0 U - mass k U) / U

/-! ### FROZEN statements -/

/-- **Display (11)**: the Laguerre integral solves the equation of the right end. -/
theorem profile_isProfile (k : ℕ) : IsProfile k fun p => profile k p.1 p.2 :=
  ⟨Equation.continuousOn_prof k, fun _ hU _ hv => Equation.prof_equation k hU hv⟩

/-- The solution of (5) with these data is unique. -/
theorem IsProfile.unique {k : ℕ} {f g : ℝ × ℝ → ℝ} (hf : IsProfile k f) (hg : IsProfile k g) :
    EqOn f g (Ici 0 ×ˢ Icc (-1) 1) := by
  intro p hp
  have hi {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Ici 0 ×ˢ Icc (-1) 1)) (U : ℝ) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
      IntegrableOn (fun p : ℝ × ℝ => (p.1 * p.2 - (2 * k + 1)) * f p) (Ioc 0 U ×ˢ Ioc (-1) v) := by
    refine IntegrableOn.mono_set (t := Icc 0 U ×ˢ Icc (-1) v) ?_ (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 * p.2 - (2 * k + 1)).continuousOn.mul
      (hf.mono (prod_mono Icc_subset_Ici_self (Icc_subset_Icc_right hv.2)))
  refine sub_eq_zero.1 (Equation.eq_zero k (d := fun p => f p - g p) (hf.1.sub hg.1) (fun U hU v hv => ?_) hp)
  rw [hf.2 U hU v hv, hg.2 U hU v hv, add_sub_add_left_eq_sub, ← mul_sub, ← integral_sub (hi hf.1 U hv) (hi hg.1 U hv)]
  simp only [mul_sub]

/-- The decay `|P_k| ≤ C (1 + U)^(-1/2)`. -/
theorem profile_decay (k : ℕ) : ∃ C : ℝ, ∀ U, 0 ≤ U → ∀ v ∈ Icc (-1 : ℝ) 1, |profile k U v| ≤ C / √(1 + U) :=
  let ⟨C, _, h⟩ := Decay.prof_decay k
  ⟨C, h⟩

/-- The integral `I_k` converges absolutely. -/
theorem massDiff_integrable (k : ℕ) : IntegrableOn (fun U => (mass 0 U - mass k U) / U) (Ioi 0) := Decay.integrable k

/-- **Sections 4 and 5**: `I_k = 1 + 1/2 + … + 1/k`. -/
theorem massDiff_eq (k : ℕ) : massDiff k = ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) := Sum.integral_eq k

end HarmonicGap
