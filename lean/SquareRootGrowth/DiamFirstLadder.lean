/-
"Square-root growth for four outer spins of bounded diameter", Section 2: the model equation on the first cone in the
gauge where its coefficients are rational, and the ladder from the bottom label `m + 1` to the bottom label `m`.

A row `v_k` is a polynomial `V k` whose coefficient at `X ^ i` is the entry at the index `i`, `1 ≤ i ≤ k`. Two solutions
`V` (level `m + 1`) and `U` (level `m`) are conjugate when the variation of `U` along the row is the variation of `V`
from row to row (`Lad`); then also conversely. For Legendre functions these are the raising and lowering relations.
-/
import SquareRootGrowth.DiamFirstPoly

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

/-- The homogeneous model equation with bottom label `m` at the output rows `p ≥ P`. -/
def Sol (m P : ℕ) (V : ℕ → ℝ[X]) : Prop := ∀ p, P ≤ p →
  C (2 * ((p : ℝ) - m + 1)) * V (p + 1) + C (2 * ((p : ℝ) + m)) * (X * V (p - 1)) = C (2 * (p : ℝ) + 1) * ((1 + X) * V p)

/-- `U` is conjugate to `V` at the rows `p ≥ P`. -/
def Lad (P : ℕ) (V U : ℕ → ℝ[X]) : Prop := ∀ p, P ≤ p →
  C (2 * (p : ℝ) + 1) * ((1 - X) * U p) = V (p + 1) - X * V (p - 1)

lemma Sol.mono {m P P' : ℕ} {V : ℕ → ℝ[X]} (h : Sol m P V) (hP : P ≤ P') : Sol m P' V := fun p hp => h p (hP.trans hp)

lemma Sol.sub_mul {m P : ℕ} {V W : ℕ → ℝ[X]} (h : Sol m P V) (h' : Sol m P W) (r : ℝ[X]) :
    Sol m P fun k => V k - r * W k := fun p hp => by
  have h1 := h p hp; have h2 := h' p hp
  linear_combination h1 - r * h2

lemma C_ne {r : ℝ} (h : r ≠ 0) : (C r : ℝ[X]) ≠ 0 := by rwa [Ne, C_eq_zero]

/-- If the sums of two consecutive rows agree, then those of all later rows do. -/
lemma Sol.sum_const {m P : ℕ} {V : ℕ → ℝ[X]} (h : Sol m P V) (hm : m ≤ P) (h0 : (V P).eval 1 = (V (P - 1)).eval 1) :
    ∀ p, P ≤ p → (V p).eval 1 = (V (p - 1)).eval 1 := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base => exact h0
  | succ p hp ih =>
    have h1 := congrArg (eval 1) (h p hp)
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one] at h1
    rw [← ih] at h1
    have h2 : (0 : ℝ) < (p : ℝ) - m + 1 := by
      have : (m : ℝ) ≤ p := by exact_mod_cast hm.trans hp
      linarith
    rw [Nat.add_sub_cancel]
    refine mul_left_cancel₀ h2.ne' ?_
    linarith

/-- The converse relation. -/
lemma Lad.conv {m P : ℕ} {V U : ℕ → ℝ[X]} (hV : Sol (m + 1) P V) (hU : Lad P V U) : ∀ p, P + 1 ≤ p →
    C (2 * (p : ℝ) + 1) * ((1 - X) * V p) =
      C (4 * (((p : ℝ) - m) * (p - m + 1))) * U (p + 1) - C (4 * (((p : ℝ) + m + 1) * (p + m))) * (X * U (p - 1)) := by
  intro p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have e1 := hV q (by omega); have e2 := hV (q + 1) (by omega); have e3 := hV (q + 2) (by omega)
  have u1 := hU q (by omega); have u2 := hU (q + 2) (by omega)
  simp only [Nat.add_sub_cancel, show q + 2 - 1 = q + 1 by omega, show q + 1 + 1 = q + 2 by omega] at e1 e2 e3 u1 u2 ⊢
  have hne : (C ((2 * (q : ℝ) + 1) * (2 * q + 5)) * (1 - X) : ℝ[X]) ≠ 0 :=
    mul_ne_zero (C_ne (by positivity)) one_sub_X_ne
  refine mul_left_cancel₀ hne ?_
  push_cast at e1 e2 e3 u1 u2 ⊢
  simp only [map_add, map_mul, map_sub, map_ofNat, map_one] at e1 e2 e3 u1 u2 ⊢
  generalize (C (q : ℝ) : ℝ[X]) = c at *
  generalize (C (m : ℝ) : ℝ[X]) = n at *
  linear_combination -(2 * (c + 1 - n) * (2 * c + 1)) * e3 - (2 * c + 1) * (2 * c + 5) * (1 + X) * e2
    - 2 * (c + n + 2) * (2 * c + 5) * X * e1 - 4 * (c + 1 - n) * (c + 2 - n) * (2 * c + 1) * u2
    + 4 * (c + n + 2) * (c + 1 + n) * (2 * c + 5) * X * u1

/-- The conjugate array solves the equation one level below. -/
lemma Lad.sol {m P : ℕ} {V U : ℕ → ℝ[X]} (hV : Sol (m + 1) P V) (hU : Lad P V U) : Sol m (P + 1) U := by
  intro p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have e1 := hV q (by omega); have e2 := hV (q + 1) (by omega); have e3 := hV (q + 2) (by omega)
  have u1 := hU q (by omega); have u2 := hU (q + 1) (by omega); have u3 := hU (q + 2) (by omega)
  simp only [Nat.add_sub_cancel, show q + 2 - 1 = q + 1 by omega, show q + 1 + 1 = q + 2 by omega] at e1 e2 e3 u1 u2 u3 ⊢
  have hne : (C ((2 * (q : ℝ) + 1) * (2 * q + 5)) * (1 - X) : ℝ[X]) ≠ 0 :=
    mul_ne_zero (C_ne (by positivity)) one_sub_X_ne
  refine mul_left_cancel₀ hne ?_
  push_cast at e1 e2 e3 u1 u2 u3 ⊢
  simp only [map_add, map_mul, map_sub, map_ofNat, map_one] at e1 e2 e3 u1 u2 u3 ⊢
  generalize (C (q : ℝ) : ℝ[X]) = c at *
  generalize (C (m : ℝ) : ℝ[X]) = n at *
  linear_combination 2 * (c + 2 - n) * (2 * c + 1) * u3 + 2 * (c + 1 + n) * (2 * c + 5) * X * u1
    - (2 * c + 1) * (2 * c + 5) * (1 + X) * u2 + (2 * c + 1) * e3 - (2 * c + 5) * X * e1

/-- **The ladder**: a solution whose rows have constant sums from the row `P - 1` on has a conjugate array. -/
theorem exists_lad {m P : ℕ} (hP : m + 1 ≤ P) {V : ℕ → ℝ[X]} (hr : ∀ k, IsRow k (V k)) (hV : Sol (m + 1) P V)
    (h0 : (V P).eval 1 = (V (P - 1)).eval 1) : ∃ U : ℕ → ℝ[X], (∀ k, IsRow k (U k)) ∧ Lad P V U := by
  have hc := hV.sum_const hP h0
  have key : ∀ p, ∃ U, IsRow p U ∧ (P ≤ p → C (2 * (p : ℝ) + 1) * ((1 - X) * U) = V (p + 1) - X * V (p - 1)) := by
    intro p
    by_cases hp : P ≤ p
    · have h1 : IsRow (p + 1) (V (p + 1) - X * V (p - 1)) :=
        (hr _).sub ((hr (p - 1)).X_mul.mono (by omega))
      have h2 : (V (p + 1) - X * V (p - 1)).eval 1 = 0 := by
        have g1 := hc p hp; have g2 := hc (p + 1) (by omega)
        rw [Nat.add_sub_cancel] at g2
        simp [g2, g1]
      obtain ⟨U, hU, e⟩ := h1.anti h2
      have hne : (2 * (p : ℝ) + 1) ≠ 0 := by positivity
      refine ⟨C (2 * (p : ℝ) + 1)⁻¹ * U, hU.C_mul _, fun _ => ?_⟩
      rw [← e, show C (2 * (p : ℝ) + 1) * ((1 - X) * (C (2 * (p : ℝ) + 1)⁻¹ * U)) =
        C (2 * (p : ℝ) + 1) * C (2 * (p : ℝ) + 1)⁻¹ * ((1 - X) * U) by ring, ← C_mul, mul_inv_cancel₀ hne, C_1, one_mul]
    · exact ⟨0, isRow_zero _, fun h => absurd h hp⟩
  choose U h1 h2 using key
  exact ⟨U, h1, h2⟩

end SquareRootGrowth.Diam.First
