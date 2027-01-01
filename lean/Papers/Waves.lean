/-
"Waves at the Ends" (`uniform_gap/waves/waves.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
-/
import PrescribedMean.Main
import WaveTransform.Main
import ZeroWaves.Main
import ZeroWaves.Rational

namespace Papers.Waves

section

open ZeroWaves
open MeasureTheory Set Filter Topology PrescribedMean

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ}

/-- **Theorem 1.1** (Overlaps at two energies): first part: the standing waves exist. -/
theorem theorem_1_1_exists_waves (hE : E.Adm) :
    ∃ U θ, IsWaveFamily E U θ :=
  ZeroWaves.exists_waves hE

/-- **Theorem 1.1**: second part: the overlaps at two energies, and at equal energies the mass through `Y`, which is `Y + 2r θ'(σ) + o(1)`. -/
theorem theorem_1_1_overlaps (hE : E.Adm) (hU : IsWaveFamily E U θ) {R L : ℕ} (hR : E.Freq R) (hL : E.Freq L) (σ τ : ℝ) :
    (∀ Y, IntegrableOn (fun p => (U R σ).1 p * (U L τ).1 p + (U R σ).2 p * (U L τ).2 p) (cyl (E.rad ∩ Iio Y))) ∧
      Tendsto (fun Y => (∫ p in cyl (E.rad ∩ Iio Y), ((U R σ).1 p * (U L τ).1 p + (U R σ).2 p * (U L τ).2 p)) -
          ∫ p in cyl (Ioo 0 Y), ((freeWave R σ (θ R σ)).1 p * (freeWave L τ (θ L τ)).1 p + (freeWave R σ (θ R σ)).2 p * (freeWave L τ (θ L τ)).2 p)) atTop
        (𝓝 (if R = L then if σ = τ then R * deriv (θ R) σ else R * Real.sin (θ R σ - θ R τ) / (σ - τ) else 0)) :=
  ZeroWaves.overlaps hE hU hR hL σ τ

/-- **Theorem 1.2** (The wave at zero): at zero energy the wave is pure source at a free frequency and pure adjoint at every other frequency; in the
second case its mass is the least among all solutions that differ from it by a square-integrable function, and the excess is `‖Z‖²`. The deficits are
those of the theorem. -/
theorem theorem_1_2 (hE : E.Adm) (hU : IsWaveFamily E U θ) {R : ℕ} (hR : E.Freq R) :
    (E.Free R → ∀ p ∈ cyl E.rad, (U R 0).2 p = 0) ∧ (¬ E.Free R → ∀ p ∈ cyl E.rad, (U R 0).1 p = 0) ∧
      Tendsto (fun Y => Y - ∫ p in cyl (E.rad ∩ Iio Y), ((U R 0).1 p ^ 2 + (U R 0).2 p ^ 2)) atTop (𝓝 (E.deficit (R / 2))) ∧
      ∀ Z ∈ zeroModes E.graph, ¬ E.Free R →
        Tendsto (fun Y => (∫ p in cyl (E.rad ∩ Iio Y), ((U R 0).2 p + (Z : ℝ × ℝ → ℝ) p) ^ 2) - Y) atTop (𝓝 (‖Z‖ ^ 2 - E.deficit (R / 2))) :=
  ZeroWaves.wave_at_zero hE hU hR

end

section

open WaveTransform
open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves
open scoped ENNReal

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ}

/-- **Theorem 1.3** (The standing waves resolve the nonzero spectrum): with the partial isometry, its kernel, the multiplication by `σ` and the
adjoint. -/
theorem theorem_1_3 (hE : E.Adm) (hU : IsWaveFamily E U θ) :
    ∃ T : Pair E →L[ℝ] Spec E,
    (∀ h, IsBand E h → ∀ R, T h R =ᵐ[volume] fun σ => ∫ p in cyl E.rad, (h.fst p * (U R σ).1 p + h.snd p * (U R σ).2 p)) ∧
      T ∘L ContinuousLinearMap.adjoint T = ContinuousLinearMap.id ℝ (Spec E) ∧
      (∀ h, T h = 0 ↔ h.fst = 0 ∧ h.snd ∈ zeroModes E.graph) ∧
      (∀ h k : Pair E, (∀ z, T z = 0 → inner ℝ h z = 0) →
        (IsOmega E h k ↔ (∀ z, T z = 0 → inner ℝ k z = 0) ∧ ∀ R, T k R =ᵐ[volume] fun σ => σ * T h R σ)) ∧
      ∀ (c : Spec E) (s : Finset {R : ℕ // E.Freq R}) (S : ℝ), (∀ R ∉ s, c R = 0) → (∀ R, ∀ᵐ σ, |c R σ| ≤ S ∧ (S < |σ| → c R σ = 0)) →
        ((ContinuousLinearMap.adjoint T c).fst =ᵐ[volume.restrict (cyl E.rad)] fun p => ∑ R ∈ s, ∫ σ, (U R σ).1 p * c R σ ∂specMeasure R) ∧
          (ContinuousLinearMap.adjoint T c).snd =ᵐ[volume.restrict (cyl E.rad)] fun p => ∑ R ∈ s, ∫ σ, (U R σ).2 p * c R σ ∂specMeasure R :=
  WaveTransform.standing_waves_resolve hE hU

end

section

open PrescribedMean
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- **Theorem 1.4** (The mean of a zero mode can be prescribed): For half-odd common spin there are no zero modes, at either end. -/
theorem theorem_1_4_no_zeroModes {m dn : ℕ} {lam : ℤ} (hn : Odd dn) (hl : Odd lam) :
    zeroModes (leftGraph m dn) = ⊥ ∧ zeroModes (rightGraph lam) = ⊥ :=
  PrescribedMean.no_zeroModes hn hl

/-- **Theorem 1.4**: For integral common spin every function on a compact interval inside the left end is the mean of a zero mode, with a bound. -/
theorem theorem_1_4_left_interior {m n : ℕ} (hmn : m ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    means (leftGraph m (2 * n)) (Icc a b) = univ ∧ cost (leftGraph m (2 * n)) (Icc a b) < ⊤ :=
  PrescribedMean.left_interior hmn ha hab

/-- **Theorem 1.4**: The same at the right end. -/
theorem theorem_1_4_right_interior (k : ℤ) {a b : ℝ} (hab : a < b) :
    means (rightGraph (2 * k)) (Icc a b) = univ ∧ cost (rightGraph (2 * k)) (Icc a b) < ⊤ :=
  PrescribedMean.right_interior k hab

end

section

open WaveTransform
open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves
open scoped ENNReal

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ}

/-- **Theorem 1.4**: second part: on a compact interval inside the radial domain the product of the map `Z ↦ mean of Z` with its adjoint is the
identity minus a compact positive operator `B` of norm below one. The form of `B` is the squared mass of the prescribed mean outside the zero modes.
-/
theorem theorem_1_4_interior_defect (hE : E.Adm) (hI : E.Integral) {a b : ℝ} (ha : a ∈ E.rad) (hab : a < b) :
    ∃ B : Rad (Icc a b) →L[ℝ] Rad (Icc a b),
    B.IsPositive ∧ IsCompactOperator B ∧ ‖B‖ < 1 ∧
      ∀ (h : Rad (Icc a b)) (L : Cyl E.rad), IsLift (Icc a b) h L → inner ℝ h (B h) = Metric.infDist L (zeroModes E.graph : Set (Cyl E.rad)) ^ 2 :=
  WaveTransform.interior_defect hE hI ha hab

end

section

open ZeroWaves
open Polynomial

/-- **Theorem 6.1** (The angular products are rational): Every free frequency has a source solution, and its values on the strip are unique. -/
theorem theorem_6_1_exists_source {m dn R : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) :
    ∃ P, IsSource m dn R P ∧ ∀ Q, IsSource m dn R Q → ∀ s t, 0 < s → 0 < t → t < Real.pi → Q s t = P s t :=
  ZeroWaves.exists_source hm hn hi hR

/-- **Theorem 6.1**: The source solutions solve `H P = 2 P_{st} + V₀ P = 0` on the open strip. For integral `n` the paper takes `m ≤ n`. -/
theorem theorem_6_1_equation {m dn R : ℕ} (hi : Even dn → 2 * m ≤ dn) {P : ℝ → ℝ → ℝ} (hP : IsSource m dn R P) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (ht' : t < Real.pi) :
    HalfStrip.stripL m (dn / 2) 0 0 (fun p => P p.1 p.2) (s, t) = 0 :=
  ZeroWaves.IsSource.equation hi hP hs ht ht'

/-- **Theorem 6.1**: the angular products are rational functions of `q = e^{-s}`, in reduced form `N / ((1 + q²)^d (1 + q)^e)`, where `N` is monic of
degree `2d + e + r + l` with constant term `1_{r = l}` and a double zero at `q = 1`; and `R(q) + R(1/q)` is the Laurent polynomial
`q^{r+l} + q^{-r-l} - q^{r-l} - q^{l-r}`. -/
theorem theorem_6_1_angular_rational {m dn R L : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn)
    (hL : L ∈ freeFreq m dn) {P Q : ℝ → ℝ → ℝ} (hP : IsSource m dn R P) (hQ : IsSource m dn L Q) :
    ∃ N : ℚ[X], N.Monic ∧ N.natDegree = 2 * expD m dn + expE m dn + (R + L) / 2 ∧ N.coeff 0 = (if R = L then 1 else 0) ∧
      N.rootMultiplicity 1 = 2 ∧ IsCoprime N (den m dn) ∧
      (∀ s : ℝ, 0 < s → ∫ t in (0 : ℝ)..Real.pi, P s t * Q s t = aeval (Real.exp (-s)) N / aeval (Real.exp (-s)) (den m dn)) ∧
      ∀ q : ℝ, q ≠ 0 → q ≠ -1 → aeval q N / aeval q (den m dn) + aeval q⁻¹ N / aeval q⁻¹ (den m dn) =
        q ^ ((R + L) / 2) + q⁻¹ ^ ((R + L) / 2) - q ^ (((R : ℤ) - L) / 2) - q ^ (((L : ℤ) - R) / 2) :=
  ZeroWaves.angular_rational hm hn hi hR hL hP hQ

end

section

open WaveTransform
open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves
open scoped ENNReal

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ}

/-- **Theorem 14.1** (The whole remaining cylinder): Theorem 1.4 on the whole remaining cylinder, with the limit of the operator and of its norm as
`Y → ∞`; `M` is the deficit of the closed frequency `d`. -/
theorem theorem_14_1 (hE : E.Adm) (hI : E.Integral) :
    ∃ B K : ℝ → Rad (Ioi 0) →L[ℝ] Rad (Ioi 0),
    (∀ Y ∈ E.rad, (B Y).IsPositive ∧ IsCompactOperator (B Y) ∧ ‖B Y‖ < 1 ∧ means E.graph (Ioi Y) = univ ∧
      ∀ (h : Rad (Ioi 0)) (L : Cyl E.rad), IsShiftedLift Y h L → inner ℝ h (B Y h) = Metric.infDist L (zeroModes E.graph : Set (Cyl E.rad)) ^ 2) ∧
      (∀ Y (h : Rad (Ioi 0)), K Y h =ᵐ[volume.restrict (Ioi 0)] fun x =>
        ∫ x' in Ioi 0, Real.exp (-(expo E * (x + x'))) * (Y + min x x' - E.deficit (expo E)) * h x') ∧
      Tendsto (fun Y => ‖Real.exp (2 * expo E * Y) • B Y - (factor E ^ 2 / (8 * expo E ^ 2)) • K Y‖) atTop (𝓝 0) ∧
      Tendsto (fun Y => Real.exp (2 * expo E * Y) * ‖B Y‖ * (16 * expo E ^ 3 / factor E ^ 2) - (Y + 1 / (4 * expo E) - E.deficit (expo E))) atTop (𝓝 0) :=
  WaveTransform.remaining_cylinder hE hI

end

end Papers.Waves
