/-
The singular values as a function of the four outer spins. By `pairing_independent` (Section 6 of `patterns.tex`) they do not depend on the
pairing; and they do not change if all four spins are raised by the same number.
-/
import FixedDifferences.Main

namespace FixedDifferences

open HalfStrip Set

/-! ### FROZEN definitions -/

/-- `σ_i(c)` for the doubled outer spins `o`, in any pairing. By `spinSigma_eq` the set has one element. -/
noncomputable def spinSigma (o : Fin 4 → ℕ) (c : ℝ) (i : ℕ) : ℝ :=
  sInf {x | ∃ (m dn : ℕ) (lam : ℤ) (π : Equiv.Perm (Fin 4)), HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)) ∧
    x = sigma m (dn / 2) lam (Even dn) c i}

/-- The four spins agree up to their order and a common shift. -/
def SameShape (o o' : Fin 4 → ℕ) : Prop := ∃ (t : ℤ) (π : Equiv.Perm (Fin 4)), ∀ r, (o (π r) : ℤ) = o' r + t

/-- The common spin is half-odd exactly if the sum of the doubled outer spins is odd. -/
def HalfOdd (o : Fin 4 → ℕ) : Prop := (∑ r, o r) % 2 = 1

/-- The largest minus the smallest doubled outer spin. -/
def diameter (o : Fin 4 → ℕ) : ℕ := Finset.univ.sup' Finset.univ_nonempty o - Finset.univ.inf' Finset.univ_nonempty o

/-! ### Lemmas -/

/-- A pattern determines the parity of `λ`. -/
theorem parity_of_pattern {m dn : ℕ} {lam : ℤ} {o₂ o₃ o₄ o₅ : ℕ} (h : HasPattern m dn lam o₂ o₃ o₄ o₅) : (lam - dn) % 2 = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases abs_choice ((o₂ : ℤ) - o₃) with h | h <;> rcases abs_choice ((o₄ : ℤ) - o₅) with h' | h' <;> omega

theorem spinSigma_eq {m dn : ℕ} {lam : ℤ} {o : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4))
    (h : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3))) {c : ℝ} (hc : 0 < c) (i : ℕ) :
    spinSigma o c i = sigma m (dn / 2) lam (Even dn) c i := by
  have : {x | ∃ (m dn : ℕ) (lam : ℤ) (π : Equiv.Perm (Fin 4)), HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)) ∧
      x = sigma m (dn / 2) lam (Even dn) c i} = {sigma m (dn / 2) lam (Even dn) c i} := by
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨m', dn', lam', π', h', rfl⟩
      exact (pairing_independent (parity_of_pattern h) (fun r => o (π r)) (π'.trans π.symm) h
        (by simpa using h') hc i).symm
    · rintro rfl
      exact ⟨m, dn, lam, π, h, rfl⟩
  rw [spinSigma, this, csInf_singleton]

/-- Two of four numbers have the same parity, so each four spins have a pattern. -/
theorem exists_pattern (o : Fin 4 → ℕ) :
    ∃ (m dn : ℕ) (lam : ℤ) (π : Equiv.Perm (Fin 4)), HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)) := by
  have key : ∀ a b c d : ℕ, (a : ℤ) % 2 = b % 2 → ∃ (m dn : ℕ) (lam : ℤ), HasPattern m dn lam a b c d := fun a b c d h =>
    ⟨((a : ℤ) - b).natAbs / 2, ((c : ℤ) - d).natAbs, (a : ℤ) + b - (c + d), by rw [Int.abs_eq_natAbs]; omega, by rw [Int.abs_eq_natAbs], rfl⟩
  by_cases h1 : (o 0 : ℤ) % 2 = o 1 % 2
  · obtain ⟨m, dn, lam, h⟩ := key _ _ (o 2) (o 3) h1
    exact ⟨m, dn, lam, 1, h⟩
  · by_cases h2 : (o 0 : ℤ) % 2 = o 2 % 2
    · obtain ⟨m, dn, lam, h⟩ := key _ _ (o 1) (o 3) h2
      exact ⟨m, dn, lam, Equiv.swap 1 2, by simpa [Equiv.swap_apply_def] using h⟩
    · obtain ⟨m, dn, lam, h⟩ := key _ _ (o 0) (o 3) (show (o 2 : ℤ) % 2 = o 1 % 2 by omega)
      exact ⟨m, dn, lam, Equiv.swap 0 2, by simpa [Equiv.swap_apply_def] using h⟩

theorem spinSigma_congr {o o' : Fin 4 → ℕ} (h : SameShape o o') {c : ℝ} (hc : 0 < c) (i : ℕ) : spinSigma o c i = spinSigma o' c i := by
  obtain ⟨t, π, h⟩ := h
  obtain ⟨m, dn, lam, π', h'⟩ := exists_pattern o'
  rw [spinSigma_eq π' h' hc, spinSigma_eq (π'.trans π) ?_ hc]
  simp only [HasPattern, Equiv.trans_apply, h] at h' ⊢
  refine ⟨by rw [← h'.1]; congr 1; ring, by rw [← h'.2.1]; congr 1; ring, by rw [← h'.2.2]; ring⟩

end FixedDifferences
