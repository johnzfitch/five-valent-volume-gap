/-
"Which Wave at Zero?" (`masses.tex`), Theorem 6.1: the angular products of the source solutions at a free left end are rational functions
of `q = e^{-s}` with a known denominator.
-/
import ZeroWaves.RationalFinal

namespace ZeroWaves

open Polynomial

/-! ### FROZEN statements -/

/-- Every free frequency has a source solution, and its values on the strip are unique. -/
theorem exists_source {m dn R : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) :
    ∃ P, IsSource m dn R P ∧ ∀ Q, IsSource m dn R Q → ∀ s t, 0 < s → 0 < t → t < Real.pi → Q s t = P s t := by
  exact source_exists hm hi hR

/-- The source solutions solve `H P = 2 P_{st} + V₀ P = 0` on the open strip. For integral `n` the paper takes `m ≤ n`. -/
theorem IsSource.equation {m dn R : ℕ} (hi : Even dn → 2 * m ≤ dn) {P : ℝ → ℝ → ℝ} (hP : IsSource m dn R P) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (ht' : t < Real.pi) : HalfStrip.stripL m (dn / 2) 0 0 (fun p => P p.1 p.2) (s, t) = 0 :=
  hP.equation_of_le hi hs ht ht'

/-- **Theorem 6.1**: the angular products are rational functions of `q = e^{-s}`, in reduced form `N / ((1 + q²)^d (1 + q)^e)`, where `N` is
monic of degree `2d + e + r + l` with constant term `1_{r = l}` and a double zero at `q = 1`; and `R(q) + R(1/q)` is the Laurent polynomial
`q^{r+l} + q^{-r-l} - q^{r-l} - q^{l-r}`. -/
theorem angular_rational {m dn R L : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn)
    (hL : L ∈ freeFreq m dn) {P Q : ℝ → ℝ → ℝ} (hP : IsSource m dn R P) (hQ : IsSource m dn L Q) :
    ∃ N : ℚ[X], N.Monic ∧ N.natDegree = 2 * expD m dn + expE m dn + (R + L) / 2 ∧ N.coeff 0 = (if R = L then 1 else 0) ∧
      N.rootMultiplicity 1 = 2 ∧ IsCoprime N (den m dn) ∧
      (∀ s : ℝ, 0 < s → ∫ t in (0 : ℝ)..Real.pi, P s t * Q s t = aeval (Real.exp (-s)) N / aeval (Real.exp (-s)) (den m dn)) ∧
      ∀ q : ℝ, q ≠ 0 → q ≠ -1 → aeval q N / aeval q (den m dn) + aeval q⁻¹ N / aeval q⁻¹ (den m dn) =
        q ^ ((R + L) / 2) + q⁻¹ ^ ((R + L) / 2) - q ^ (((R : ℤ) - L) / 2) - q ^ (((L : ℤ) - R) / 2) := by
  exact rational_main hm hn hi hR hL hP hQ

end ZeroWaves
