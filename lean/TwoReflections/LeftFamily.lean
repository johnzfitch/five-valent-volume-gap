/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: families of solutions that are polynomials in `x`.

A member of `Fam` solves the two equations and is annihilated by the lowering operator, for every `x`, and has a parity in `x`. `base_fam`: such a family
exists at the patterns where the grid begins at one site.
-/
import TwoReflections.LeftBase
import TwoReflections.LeftRaiseLow

namespace TwoReflections.Left

open Polynomial

/-- Twice the number `ℓ + t` of the first row. -/
def first (S : ℕ) (m dn : ℤ) : ℤ := max (max S (2 * |m| + |dn|)) (max (4 * |m| - S) (2 * |dn| - S))

/-- A family of solutions for `J = r = S / 2`. -/
structure Fam (S : ℕ) (m dn : ℤ) (G : ℂ → Fun) : Prop where
  supp : ∀ x i k, ¬OnGrid S m dn i k → G x i k = 0
  eqM : ∀ x i k, OnGrid S m dn i k → opM (off S) (S / 2) m (dn / 2) (G x) i k = S * x * G x i k
  eqC : ∀ x i k, OnGrid S m dn i k → opC (off S) (S / 2) m (dn / 2) (G x) i k = ((S / 2) ^ 2 + x ^ 2) * G x i k
  low : ∀ x i k, OnGrid S m dn i k → lower' (off S) (S / 2) m (dn / 2) (G x) i k = 0
  poly : ∀ i k, ∃ P : ℂ[X], ∀ x, G x i k = P.eval x
  par : ∀ x i k, G (-x) i k = (-1) ^ ((2 * (i + k) + S % 2 - first S m dn) / 2) * G x i k

/-- The value at `(ℓ + 1, t)` by `East`. -/
noncomputable def eastV (J m n x l t w s c : ℂ) : ℂ :=
  ((J - (l - t)) * ((l - m) * (J + 1 - (l - t)) * (l + t - J)) * w + (2 * l + 1) * ((t - n) * (J + 1 + (l - t)) * (l + t - J)) * s -
    (2 * l + 1) * (J - (l - t)) * (l + t + J + 1) * x * c) / ((l + t + J + 1) * ((l + 1 + m) * (J + 1 + (l - t)) * (l + t + J + 2)))

/-- The value at `(ℓ, t + 1)` by `North`. -/
noncomputable def northV (J m n x l t w s c : ℂ) : ℂ :=
  ((J + (l - t)) * ((t - n) * (J + 1 + (l - t)) * (l + t - J)) * s + (2 * t + 1) * ((l - m) * (J + 1 - (l - t)) * (l + t - J)) * w -
    (2 * t + 1) * (J + (l - t)) * (l + t + J + 1) * x * c) / ((l + t + J + 1) * ((t + 1 + n) * (J + 1 - (l - t)) * (l + t + J + 2)))

open Classical in
/-- The rows of the solution. Row `N` has `i + k = q + N`. -/
noncomputable def gen (S : ℕ) (m dn a q : ℤ) (x : ℂ) : ℕ → ℤ → ℂ
  | 0, _ => 0
  | 1, i => if i = a then 1 else 0
  | N + 2, i => if OnGrid S m dn i (q + N + 2 - i) then
      if 2 * i - (2 * (q + N + 2 - i) + S % 2) = S then
        eastV (S / 2) m (dn / 2) x (i - 1) (off S + ((q + N + 2 - i : ℤ) : ℂ)) (gen S m dn a q x N (i - 2)) (gen S m dn a q x N (i - 1))
          (gen S m dn a q x (N + 1) (i - 1))
      else northV (S / 2) m (dn / 2) x i (off S + ((q + N + 2 - i : ℤ) : ℂ) - 1) (gen S m dn a q x N (i - 1)) (gen S m dn a q x N i) (gen S m dn a q x (N + 1) i)
    else 0

/-- The solution that begins with the value one at `(a, k₀)`, `k₀ = a - J - β`. -/
noncomputable def baseFun (S : ℕ) (a dn : ℤ) (x : ℂ) : Fun := fun i k =>
  gen S (-a) dn a (2 * a - (S + S % 2) / 2 - 1) x (i + k - (2 * a - (S + S % 2) / 2 - 1)).toNat i

lemma gen_poly (S : ℕ) (m dn a q : ℤ) (N : ℕ) : ∀ i, ∃ P : ℂ[X], ∀ x, gen S m dn a q x N i = P.eval x := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro i
    match N, ih with
    | 0, _ => exact ⟨0, fun x => by simp [gen]⟩
    | 1, _ => exact ⟨if i = a then 1 else 0, fun x => by rw [gen]; split_ifs <;> simp⟩
    | N + 2, ih =>
      obtain ⟨P1, h1⟩ := ih N (by omega) (i - 2)
      obtain ⟨P2, h2⟩ := ih N (by omega) (i - 1)
      obtain ⟨P3, h3⟩ := ih (N + 1) (by omega) (i - 1)
      obtain ⟨P4, h4⟩ := ih N (by omega) i
      obtain ⟨P5, h5⟩ := ih (N + 1) (by omega) i
      have form : ∀ (A B D E : ℂ) (P Q R : ℂ[X]), ∃ T : ℂ[X], ∀ x, (A * P.eval x + B * Q.eval x - D * x * R.eval x) / E = T.eval x := fun A B D E P Q R =>
        ⟨C E⁻¹ * (C A * P + C B * Q - C D * X * R), fun x => by simp [div_eq_mul_inv]; ring⟩
      by_cases c1 : OnGrid S m dn i (q + N + 2 - i)
      · by_cases c2 : 2 * i - (2 * (q + N + 2 - i) + S % 2) = S
        · obtain ⟨T, hT⟩ := form _ _ _ _ P1 P2 P3
          refine ⟨T, fun x => ?_⟩
          rw [gen, ite_eq_left c1, ite_eq_left c2, h1, h2, h3, eastV]
          exact hT x
        · obtain ⟨T, hT⟩ := form _ _ _ _ P4 P2 P5
          refine ⟨T, fun x => ?_⟩
          rw [gen, ite_eq_left c1, ite_eq_right c2, h2, h4, h5, northV]
          exact hT x
      · exact ⟨0, fun x => by rw [gen, ite_eq_right c1, eval_zero]⟩

lemma gen_par (S : ℕ) (m dn a q : ℤ) (x : ℂ) (N : ℕ) : ∀ i, gen S m dn a q (-x) N i = (-1) ^ (N + 1) * gen S m dn a q x N i := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro i
    match N, ih with
    | 0, _ => simp [gen]
    | 1, _ => simp [gen]
    | N + 2, ih =>
      rw [gen, gen]
      split_ifs
      · rw [ih N (by omega), ih N (by omega), ih (N + 1) (by omega), eastV, eastV]; ring
      · rw [ih N (by omega), ih N (by omega), ih (N + 1) (by omega), northV, northV]; ring
      · ring

end TwoReflections.Left
