/-
"All the Waves of One End" (`uniform_gap/growth/patterns/waves/transform.tex`): Theorem 1.1, the second part of Theorem 1.2, and Theorem 8.1. The first part of Theorem 1.2 is
`PrescribedMean.no_zeroModes`, `left_interior`, `right_interior`. The paper works over `ℂ`; the operators and the waves are real, so the statements over `ℝ` are equivalent.
-/
import ZeroWaves.WaveDefs
import WaveTransform.DefectMain
import WaveTransform.TransformMain
import WaveTransform.RemainFinal

namespace WaveTransform

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves
open scoped ENNReal

/-! ### FROZEN definitions -/

/-- The pairs `(F, G)` in `L²`. -/
abbrev Pair (E : End) : Type := WithLp 2 (Cyl E.rad × Cyl E.rad)

/-- `Ω h = k` for the self-adjoint operator `Ω (F, G) = (H* G, H F)`. -/
def IsOmega (E : End) (h k : Pair E) : Prop := (h.fst, k.snd) ∈ E.graph ∧ ∀ x ∈ E.graph, inner ℝ x.2 h.snd = inner ℝ x.1 k.fst

/-- The measure `dσ / (2πr)`, `R = 2r`. -/
noncomputable def specMeasure (R : ℕ) : Measure ℝ := ENNReal.ofReal (1 / (Real.pi * R)) • volume

/-- `𝒦 = ⨁_r L²(ℝ, dσ / (2πr))`. -/
abbrev Spec (E : End) : Type := lp (fun R : {R : ℕ // E.Freq R} => Lp ℝ 2 (specMeasure R)) 2

/-- The pair `(F, G)` is supported on a compact interior radial band. -/
def IsBand (E : End) (h : Pair E) : Prop := ∃ a ∈ E.rad, ∃ b, ∀ᵐ p ∂volume.restrict (cyl E.rad), p.1 ∉ Icc a b → h.fst p = 0 ∧ h.snd p = 0

/-- `L` is the function `h(y) g₀(t)`, `g₀ = 1 / √π`, for `y ∈ K`, and zero elsewhere. -/
def IsLift {I : Set ℝ} (K : Set ℝ) (h : Rad K) (L : Cyl I) : Prop :=
  L =ᵐ[volume.restrict (cyl I)] K.indicator (fun y => h y / √Real.pi) ∘ Prod.fst

/-- `J_Y h`: the function `h(y - Y) g₀(t)` for `y > Y`, and zero elsewhere. -/
def IsShiftedLift {I : Set ℝ} (Y : ℝ) (h : Rad (Ioi 0)) (L : Cyl I) : Prop :=
  L =ᵐ[volume.restrict (cyl I)] (Ioi Y).indicator (fun y => h (y - Y) / √Real.pi) ∘ Prod.fst

/-- The first harmonic `A e^{-dy} sin (d t)` of the potential at `y = ∞`: the exponent `d`. -/
def expo : End → ℕ
  | .left m dn => if dn = 2 * m then 2 else 1
  | .right lam => if lam = 0 then 2 else 1

/-- The first harmonic of the potential: the factor `A`. -/
noncomputable def factor : End → ℝ
  | .left m dn => if dn = 2 * m then 4 * (1 - 4 * (m : ℝ) ^ 2) else 4 * (((dn : ℝ) / 2) ^ 2 - (m : ℝ) ^ 2)
  | .right lam => if lam = 0 then -1 / 16 else -(lam : ℝ) / 4

/-! ### FROZEN statements -/

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ}

/-- **Theorem 1.1**: the standing waves resolve the nonzero spectrum. -/
theorem standing_waves_resolve (hE : E.Adm) (hU : IsWaveFamily E U θ) : ∃ T : Pair E →L[ℝ] Spec E,
    (∀ h, IsBand E h → ∀ R, T h R =ᵐ[volume] fun σ => ∫ p in cyl E.rad, (h.fst p * (U R σ).1 p + h.snd p * (U R σ).2 p)) ∧
      T ∘L ContinuousLinearMap.adjoint T = ContinuousLinearMap.id ℝ (Spec E) ∧
      (∀ h, T h = 0 ↔ h.fst = 0 ∧ h.snd ∈ zeroModes E.graph) ∧
      (∀ h k : Pair E, (∀ z, T z = 0 → inner ℝ h z = 0) →
        (IsOmega E h k ↔ (∀ z, T z = 0 → inner ℝ k z = 0) ∧ ∀ R, T k R =ᵐ[volume] fun σ => σ * T h R σ)) ∧
      ∀ (c : Spec E) (s : Finset {R : ℕ // E.Freq R}) (S : ℝ), (∀ R ∉ s, c R = 0) → (∀ R, ∀ᵐ σ, |c R σ| ≤ S ∧ (S < |σ| → c R σ = 0)) →
        ((ContinuousLinearMap.adjoint T c).fst =ᵐ[volume.restrict (cyl E.rad)] fun p => ∑ R ∈ s, ∫ σ, (U R σ).1 p * c R σ ∂specMeasure R) ∧
          (ContinuousLinearMap.adjoint T c).snd =ᵐ[volume.restrict (cyl E.rad)] fun p => ∑ R ∈ s, ∫ σ, (U R σ).2 p * c R σ ∂specMeasure R := by
  refine ⟨Op.T hE hU, fun h ⟨a, _, b, hb⟩ R => ?_, Op.T_iso hE hU, Op.ker_modes hE hU, Op.diag hE hU, Op.adj_formula hE hU⟩
  refine Op.band hE hU R.2 (Y := b + 1) ?_
  filter_upwards [hb] with p hp hY using hp fun h' => by linarith [h'.2]

/-- **Theorem 1.2**, second part: on a compact interval inside the radial domain the product of the map `Z ↦ mean of Z` with its adjoint is the identity minus a compact positive
operator `B` of norm below one. The form of `B` is the squared mass of the prescribed mean outside the zero modes. -/
theorem interior_defect (hE : E.Adm) (hI : E.Integral) {a b : ℝ} (ha : a ∈ E.rad) (hab : a < b) : ∃ B : Rad (Icc a b) →L[ℝ] Rad (Icc a b),
    B.IsPositive ∧ IsCompactOperator B ∧ ‖B‖ < 1 ∧
      ∀ (h : Rad (Icc a b)) (L : Cyl E.rad), IsLift (Icc a b) h L → inner ℝ h (B h) = Metric.infDist L (zeroModes E.graph : Set (Cyl E.rad)) ^ 2 :=
  Defect.defect hE hI ha hab

/-- **Theorem 8.1**: the same on the whole remaining cylinder, with the limit of the operator and of its norm as `Y → ∞`; `M` is the deficit of the closed frequency `d`. -/
theorem remaining_cylinder (hE : E.Adm) (hI : E.Integral) : ∃ B K : ℝ → Rad (Ioi 0) →L[ℝ] Rad (Ioi 0),
    (∀ Y ∈ E.rad, (B Y).IsPositive ∧ IsCompactOperator (B Y) ∧ ‖B Y‖ < 1 ∧ means E.graph (Ioi Y) = univ ∧
      ∀ (h : Rad (Ioi 0)) (L : Cyl E.rad), IsShiftedLift Y h L → inner ℝ h (B Y h) = Metric.infDist L (zeroModes E.graph : Set (Cyl E.rad)) ^ 2) ∧
      (∀ Y (h : Rad (Ioi 0)), K Y h =ᵐ[volume.restrict (Ioi 0)] fun x =>
        ∫ x' in Ioi 0, Real.exp (-(expo E * (x + x'))) * (Y + min x x' - E.deficit (expo E)) * h x') ∧
      Tendsto (fun Y => ‖Real.exp (2 * expo E * Y) • B Y - (factor E ^ 2 / (8 * expo E ^ 2)) • K Y‖) atTop (𝓝 0) ∧
      Tendsto (fun Y => Real.exp (2 * expo E * Y) * ‖B Y‖ * (16 * expo E ^ 3 / factor E ^ 2) - (Y + 1 / (4 * expo E) - E.deficit (expo E))) atTop (𝓝 0) := by
  cases E with
  | left m dn => exact RFinal.left hE hI
  | right lam => exact RFinal.right hI

end WaveTransform
