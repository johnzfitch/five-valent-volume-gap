/-
"Hearing the Four Outer Spins" (`uniform_gap/growth/patterns/phase/inverse.tex`), Section 6: one phase determines the frequency and the three
differences of the pair sums; the differences and the sign of their product determine the spins.
-/
import FixedDifferences.Spins
import HearingSpins.PhaseEq
import HearingSpins.Shapes

namespace HearingSpins

open HalfStrip FixedDifferences PhaseRule Set Filter Topology

/-! ### FROZEN definitions -/

/-- The three absolute differences of the pair sums, doubled. -/
def diffs (m dn : ℕ) (lam : ℤ) : Multiset ℕ := {2 * m + dn, (2 * m - dn : ℤ).natAbs, lam.natAbs}

/-- The spins agree up to their order and a reflection `p ↦ C - p`. -/
def ReflectedShape (o o' : Fin 4 → ℕ) : Prop := ∃ (C : ℤ) (π : Equiv.Perm (Fin 4)), ∀ r, (o (π r) : ℤ) = C - o' r

/-- `8 τ = λ ((2m)² - (2n)²)` with `τ = k (m + n) (m - n)`. -/
def tau8 (m dn : ℕ) (lam : ℤ) : ℤ := lam * ((2 * m : ℤ) ^ 2 - (dn : ℤ) ^ 2)

/-! ### FROZEN statements -/

/-- The phase of one record determines its frequency and the three differences. -/
theorem phase_determines {m dn m' dn' : ℕ} {lam lam' : ℤ} (hpar : (lam - dn) % 2 = 0) (hpar' : (lam' - dn') % 2 = 0) {R R' : ℕ} (hR0 : 0 < R)
    (hR : R % 2 = dn % 2) (hR0' : 0 < R') (hR' : R' % 2 = dn' % 2) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ y ∈ Ioo 0 ε, R * phase (triple m dn lam) (R / 2) (y / R) = R' * phase (triple m' dn' lam') (R' / 2) (y / R')) :
    R = R' ∧ diffs m dn lam = diffs m' dn' lam' := by
  obtain ⟨rfl, h1⟩ := frequency_eq hR0 hR0' hε h
  refine ⟨rfl, ?_⟩
  exact SixCoefficients.diffs_of_coeffs hR0 (coeffs_eq hpar hpar' hR0 hR hR' hε h1)

/-- The differences determine the spins up to order, shift and reflection. -/
theorem shape_of_diffs {m dn m' dn' : ℕ} {lam lam' : ℤ} {o o' : Fin 4 → ℕ} (h : HasPattern m dn lam (o 0) (o 1) (o 2) (o 3))
    (h' : HasPattern m' dn' lam' (o' 0) (o' 1) (o' 2) (o' 3)) (hd : diffs m dn lam = diffs m' dn' lam') : SameShape o o' ∨ ReflectedShape o o' := by
  obtain ⟨x, l, u, b, π, e⟩ := Shapes.exists_sorted o
  obtain ⟨x', l', u', b', π', e'⟩ := Shapes.exists_sorted o'
  obtain ⟨h1, h2, h3⟩ := Shapes.gaps_of_diffs h e h' e' hd
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (Shapes.sameShape_of_sorted e (by rw [h1]; exact e'))
  · exact Or.inr (Shapes.reflected_of_sorted e (by rw [h1]; exact e'))

/-- The differences and the product `τ` determine the spins up to order and shift. -/
theorem shape_of_tau {m dn m' dn' : ℕ} {lam lam' : ℤ} {o o' : Fin 4 → ℕ} (h : HasPattern m dn lam (o 0) (o 1) (o 2) (o 3))
    (h' : HasPattern m' dn' lam' (o' 0) (o' 1) (o' 2) (o' 3)) (hd : diffs m dn lam = diffs m' dn' lam')
    (ht : tau8 m dn lam = tau8 m' dn' lam') : SameShape o o' := by
  obtain ⟨x, l, u, b, π, e⟩ := Shapes.exists_sorted o
  obtain ⟨x', l', u', b', π', e'⟩ := Shapes.exists_sorted o'
  obtain ⟨h1, h2, h3⟩ := Shapes.gaps_of_diffs h e h' e' hd
  have t1 := Shapes.prod_of_sorted h e
  have t2 := Shapes.prod_of_sorted h' e'
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Shapes.sameShape_of_sorted e (by rw [h1]; exact e')
  · have h4 : ((l : ℤ) + b + 2 * u) * (l + b) * (b - l) = 0 := by
      unfold tau8 at ht
      rw [t1, t2, ← h1] at ht
      linarith
    have h5 : l = b := by
      rcases mul_eq_zero.1 h4 with h5 | h5
      · rcases mul_eq_zero.1 h5 with h6 | h6 <;> omega
      · omega
    subst h5
    exact Shapes.sameShape_of_sorted e (by rw [h1]; exact e')

/-- Display (3): for sorted spins with the gaps `ℓ, h, b` one has `τ = (ℓ + b + 2h) (ℓ + b) (b - ℓ)`; here with doubled spins. -/
theorem tau_sorted {m dn : ℕ} {lam : ℤ} {x l h b : ℕ} (π : Equiv.Perm (Fin 4)) (hp : HasPattern m dn lam (![x, x + l, x + l + h, x + l + h + b] (π 0))
    (![x, x + l, x + l + h, x + l + h + b] (π 1)) (![x, x + l, x + l + h, x + l + h + b] (π 2)) (![x, x + l, x + l + h, x + l + h + b] (π 3))) :
    tau8 m dn lam = (l + b + 2 * h) * (l + b) * (b - l) := by
  exact (Shapes.sorted_pattern π hp).2

end HearingSpins
