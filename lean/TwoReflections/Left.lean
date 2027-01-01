/-
"Two Reflections at Fixed Common Spin", Lemma 3.1 (the low end): the statements of the pieces, for the proof plan of
`REFLECTIONS.md`. The proofs are in the files `Left*.lean`.

The common spin is `S / 2`. The charges `m` and `n = dn / 2` are signed; the sites are `(i, β + k)` with `β = 0` or `1 / 2`. The functions are those of
the rational gauge of `LeftGrid.lean`.
-/
import TwoReflections.LeftExists

namespace TwoReflections.Left

open Complex

/-! ### The pieces -/

/-- **The shift stays on the grid.** (`shift_opM`, `shift_opC` and the zeros of the coefficients at the walls.) -/
theorem left_shift {S R : ℕ} {m dn : ℤ} {x : ℂ} {g : Fun} (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn R x g) :
    IsLeft S (m + 1) (dn + 2) R x (cut S (m + 1) (dn + 2) (shift (off S) (S / 2) g)) := by
  exact left_shift_aux hpar h

/-- **Raising stays on the grid.** (`raise_opM`, `raise_opC`.) -/
theorem left_raise {S R : ℕ} {m dn : ℤ} {x : ℂ} {g : Fun} (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn R x g) :
    IsLeft (S + 2) m dn R x (cut (S + 2) m dn (raise (off S) m (dn / 2) g)) := by
  exact left_raise_aux hpar h

/-- **Existence and uniqueness** up to a factor. -/
theorem left_exists {S R : ℕ} {m dn : ℤ} (hpar : (dn - S) % 2 = 0) (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) {p : ℝ} (hp : 0 < p) :
    ∃ g, IsLeft S m dn R (p * I) g ∧ g ≠ 0 ∧ ∀ g', IsLeft S m dn R (p * I) g' → ∃ c : ℂ, g' = c • g := by
  exact left_exists_aux hpar hR0 hRS hR hp

/-- **The left problem, solved** (Lemma 3.1 in the rational gauge `m = -a`): a joint eigenfunction whose incoming wave has the amplitude one; the
outgoing wave has the amplitude `(-1)^(S + 1) R_L`, and changes its sign from diagonal to diagonal. The error is uniform in `0 < p ≤ 1`. -/
theorem left_solution {S R a dn : ℕ} (hpar : dn % 2 = S % 2) (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) : ∃ C : ℝ, ∀ p ∈ Set.Ioc (0 : ℝ) 1,
    ∃ g, IsLeft S (-a) dn R (p * I) g ∧ ∀ i k, OnGrid S (-a) dn i k →
      ‖((rowN S i k ^ ((S : ℝ) / 2 + 2 - a + dn / 2) : ℝ) : ℂ) * g i k - profile S R (diag S i k) *
          ((rowN S i k : ℂ) ^ (-(p * I)) + (-1) ^ (S + 1) * reflLeft S a dn R p * (-1) ^ (S - diag S i k) * (rowN S i k : ℂ) ^ (p * I))‖ ≤
        C * rowN S i k ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, h⟩ := left_solution_P (a := a) hpar hR0 hRS hR 1
  exact ⟨C, fun p hp => (h p hp.1 hp.2).imp fun g hg => ⟨hg.1, hg.2.2⟩⟩

end TwoReflections.Left
